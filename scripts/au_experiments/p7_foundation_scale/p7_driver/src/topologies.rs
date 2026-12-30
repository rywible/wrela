//! Deterministic evaluation of all 7 required AU-P7 graph topologies via real Tier 0A validation
//! and Tier 2A reverse-index oracle comparison.

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use wrela_admit::evidence::{
    AdmissionRootId, AdmissionRootRecord, ClaimId, ClaimKind, ClaimRecord, CostAxisBound, EdgeKind,
    EvidenceError, EvidenceId, EvidenceObject, EvidenceRecord, GoalBinding, GoalSlot, GraphLimits,
    HARD_LIMITS, LimitKind, PremiseSlot, ProoflibDepRef, SubjectKind, ToolEvidenceRef, ToolKind,
    TrustedBasis, encode_object, validate_admission_root, validate_evidence_node,
};
use wrela_admit::sha256::{DeployId, Digest, sha256};
use wrela_policy::evidence_index::{InvalidationTrigger, ReverseEvidenceIndex};

use crate::builder::{
    MOD_CLOCK_MONITOR, MOD_DATAFLOW_WITNESS, MOD_VIRTIO_BLK, MOD_WASM, MOD_WASM_SIMD,
    MOD_WASM_SIMD_TARGET, MOD_WASM_TARGET, RepoIdentities, basis_with_rotated_module,
    build_app_root, build_shared_fixtures, canon_subjects, d, d_u64, ensure_cone, full_quorum,
    subj,
};
use crate::json_out::JVal;
use crate::store::{RevokingStore, SlabEvidenceStore, summarize_latencies_us};

fn build_chain_dag(
    n: usize,
    ck: wrela_admit::kernel_id::CoreKernelId,
    limits: &GraphLimits,
) -> (SlabEvidenceStore, EvidenceId) {
    let mut store = SlabEvidenceStore::with_capacity(n * 512, n * 2);
    let mut prev: Option<(EvidenceId, ClaimId, wrela_admit::evidence::SubjectRef)> = None;
    for i in 0..n {
        let sub = subj(
            "contract",
            SubjectKind::Contract,
            d_u64("chain.sub", i as u64),
        );
        let cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::Refinement,
            subjects: vec![sub.clone()],
            quantified_domain_digest: d("dom:chain"),
            observation_model_digest: d("obs:chain"),
            assumption_digests: vec![],
            conclusion_digest: d_u64("chain.conc", i as u64),
        };
        let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), limits));
        let prems = prev
            .as_ref()
            .map(|(peid, pcid, psub)| {
                vec![PremiseSlot {
                    slot_name: "p0".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: *peid,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: psub.clone(),
                    expected_claim_id: Some(*pcid),
                }]
            })
            .unwrap_or_default();
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: 1,
            lean_export_digest: d_u64("chain.lean", i as u64),
            proof_dependency_digests: vec![],
            premises: prems,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(d_u64("chain.tx", i as u64)),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
        };
        let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), limits));
        prev = Some((eid, cid, sub));
    }
    (store, prev.unwrap().0)
}

/// Build an exponential-path DAG diamond with `layers` diamond segments (`3 * layers + 1` nodes,
/// `2^layers` distinct root-to-leaf paths, `4 * layers` edges, max depth `2 * layers`).
fn build_diamond_dag(
    layers: usize,
    ck: wrela_admit::kernel_id::CoreKernelId,
    limits: &GraphLimits,
) -> (SlabEvidenceStore, EvidenceId) {
    let total_nodes = 3 * layers + 1;
    let mut store = SlabEvidenceStore::with_capacity(total_nodes * 540, total_nodes * 2);

    let mk_node = |store: &mut SlabEvidenceStore,
                   idx: u64,
                   prems: Vec<PremiseSlot>|
     -> (EvidenceId, ClaimId, wrela_admit::evidence::SubjectRef) {
        let sub = subj("contract", SubjectKind::Contract, d_u64("dia.sub", idx));
        let cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::Refinement,
            subjects: vec![sub.clone()],
            quantified_domain_digest: d("dom:dia"),
            observation_model_digest: d("obs:dia"),
            assumption_digests: vec![],
            conclusion_digest: d_u64("dia.conc", idx),
        };
        let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), limits));
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: 1,
            lean_export_digest: d_u64("dia.lean", idx),
            proof_dependency_digests: vec![],
            premises: prems,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(d_u64("dia.tx", idx)),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
        };
        let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), limits));
        (eid, cid, sub)
    };

    let mut cur = mk_node(&mut store, 0, vec![]);
    let mut next_idx = 1u64;
    for _ in 0..layers {
        let p_cur = PremiseSlot {
            slot_name: "p0".into(),
            edge_kind: EdgeKind::Refinement,
            evidence_id: cur.0,
            expected_claim_kind: ClaimKind::Refinement,
            expected_subject: cur.2.clone(),
            expected_claim_id: Some(cur.1),
        };
        let left = mk_node(&mut store, next_idx, vec![p_cur.clone()]);
        next_idx += 1;
        let right = mk_node(&mut store, next_idx, vec![p_cur]);
        next_idx += 1;
        let merge = mk_node(
            &mut store,
            next_idx,
            vec![
                PremiseSlot {
                    slot_name: "p0_left".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: left.0,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: left.2,
                    expected_claim_id: Some(left.1),
                },
                PremiseSlot {
                    slot_name: "p1_right".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: right.0,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: right.2,
                    expected_claim_id: Some(right.1),
                },
            ],
        );
        next_idx += 1;
        cur = merge;
    }
    (store, cur.0)
}

fn measure_cold_warm_ev(
    store: &SlabEvidenceStore,
    entry: EvidenceId,
    limits: &GraphLimits,
    basis: &TrustedBasis,
) -> (wrela_admit::evidence::ValidatedClosure, Vec<u64>, Vec<u64>) {
    let mut cold_us = Vec::with_capacity(5);
    let mut last = None;
    for _ in 0..5 {
        let t0 = Instant::now();
        let c = validate_evidence_node(store, entry, limits, basis).expect("valid closure");
        cold_us.push(t0.elapsed().as_micros() as u64);
        last = Some(c);
    }
    let mut warm_us = Vec::with_capacity(10);
    for _ in 0..10 {
        let t0 = Instant::now();
        let c = validate_evidence_node(store, entry, limits, basis).expect("valid closure");
        warm_us.push(t0.elapsed().as_micros() as u64);
        last = Some(c);
    }
    (last.unwrap(), cold_us, warm_us)
}

fn verify_topological_order(
    store: &SlabEvidenceStore,
    order: &[EvidenceId],
    limits: &GraphLimits,
) -> bool {
    let pos: BTreeMap<EvidenceId, usize> =
        order.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    if pos.len() != order.len() {
        return false;
    }
    for (&eid, &p_idx) in &pos {
        let raw = match wrela_admit::evidence::EvidenceStore::load_object(store, eid.0) {
            Ok(Some(b)) => b,
            _ => return false,
        };
        let Ok(EvidenceObject::Evidence(ev)) = wrela_admit::evidence::decode_object(&raw, limits)
        else {
            return false;
        };
        for prem in &ev.premises {
            if pos.get(&prem.evidence_id).is_none_or(|&c| c >= p_idx) {
                return false;
            }
        }
        for pl in &ev.prooflib_deps {
            if pos.get(&pl.evidence_id).is_none_or(|&c| c >= p_idx) {
                return false;
            }
        }
        for tl in &ev.tool_evidence {
            if pos.get(&tl.evidence_id).is_none_or(|&c| c >= p_idx) {
                return false;
            }
        }
    }
    true
}

fn oracle_invalidated_roots(
    store: &impl wrela_admit::evidence::EvidenceStore,
    roots: &[AdmissionRootId],
    limits: &GraphLimits,
    basis: &TrustedBasis,
) -> BTreeSet<AdmissionRootId> {
    roots
        .iter()
        .copied()
        .filter(|&rid| validate_admission_root(store, rid, limits, basis).is_err())
        .collect()
}

pub fn run_all_topologies(ident: &RepoIdentities) -> JVal {
    let limits = GraphLimits::default();
    let basis = ident.build_trusted_basis();
    let ck = basis.core_kernel_id;

    // 1. Deep chains at 16, 256, 4096 nodes
    let mut chain_rows = Vec::new();
    for &n in &[16usize, 256, 4096] {
        let (store, entry) = build_chain_dag(n, ck, &limits);
        let (closure, mut cold_us, mut warm_us) =
            measure_cold_warm_ev(&store, entry, &limits, &basis);
        let topo_ok =
            verify_topological_order(&store, &closure.topological_evidence_order, &limits);
        let cold_s = summarize_latencies_us(&mut cold_us);
        let warm_s = summarize_latencies_us(&mut warm_us);
        chain_rows.push(JVal::obj(vec![
            ("nodes", JVal::u(n)),
            ("storage_bytes", JVal::u(store.storage_bytes())),
            (
                "evidence_nodes_visited",
                JVal::u(closure.metrics.evidence_nodes_visited),
            ),
            ("edge_checks", JVal::u(closure.metrics.edge_checks)),
            (
                "max_depth_observed",
                JVal::u(closure.metrics.max_depth_observed),
            ),
            (
                "peak_stack_depth",
                JVal::u(closure.metrics.peak_stack_depth),
            ),
            (
                "total_decoded_bytes",
                JVal::u(closure.metrics.total_decoded_bytes),
            ),
            (
                "peak_working_set_bytes",
                JVal::u(closure.metrics.peak_working_set_bytes),
            ),
            (
                "single_visit_exact",
                JVal::Bool(closure.metrics.evidence_nodes_visited == n),
            ),
            ("topological_order_valid", JVal::Bool(topo_ok)),
            ("cold_runs", JVal::u(cold_s.count)),
            ("cold_median_us", JVal::U64(cold_s.median_us)),
            ("warm_runs", JVal::u(warm_s.count)),
            ("warm_median_us", JVal::U64(warm_s.median_us)),
            ("warm_p99_us", JVal::U64(warm_s.p99_us)),
        ]));
    }

    // 2. Exponential-path DAG diamonds at 16 (5 layers -> 2^5), 256 (85 layers -> 2^85), 4096 (1365 layers -> 2^1365)
    let mut diamond_rows = Vec::new();
    for &(layers, target_n) in &[(5usize, 16usize), (85, 256), (1365, 4096)] {
        let (store, entry) = build_diamond_dag(layers, ck, &limits);
        let (closure, mut cold_us, mut warm_us) =
            measure_cold_warm_ev(&store, entry, &limits, &basis);
        let topo_ok =
            verify_topological_order(&store, &closure.topological_evidence_order, &limits);
        let cold_s = summarize_latencies_us(&mut cold_us);
        let warm_s = summarize_latencies_us(&mut warm_us);
        diamond_rows.push(JVal::obj(vec![
            ("nodes", JVal::u(target_n)),
            ("diamond_layers", JVal::u(layers)),
            ("distinct_paths_exponent_base2", JVal::u(layers)),
            ("storage_bytes", JVal::u(store.storage_bytes())),
            (
                "evidence_nodes_visited",
                JVal::u(closure.metrics.evidence_nodes_visited),
            ),
            ("edge_checks", JVal::u(closure.metrics.edge_checks)),
            ("expected_edge_checks", JVal::u(4 * layers)),
            (
                "max_depth_observed",
                JVal::u(closure.metrics.max_depth_observed),
            ),
            (
                "peak_stack_depth",
                JVal::u(closure.metrics.peak_stack_depth),
            ),
            (
                "total_decoded_bytes",
                JVal::u(closure.metrics.total_decoded_bytes),
            ),
            (
                "peak_working_set_bytes",
                JVal::u(closure.metrics.peak_working_set_bytes),
            ),
            (
                "single_visit_exact",
                JVal::Bool(closure.metrics.evidence_nodes_visited == target_n),
            ),
            ("topological_order_valid", JVal::Bool(topo_ok)),
            ("cold_runs", JVal::u(cold_s.count)),
            ("cold_median_us", JVal::U64(cold_s.median_us)),
            ("warm_runs", JVal::u(warm_s.count)),
            ("warm_median_us", JVal::U64(warm_s.median_us)),
            ("warm_p99_us", JVal::U64(warm_s.p99_us)),
        ]));
    }

    // 3. Shared prooflib libraries (2-level transitive chain: BaseSimd <- MidSimd <- 8 consumer roots + 8 disjoint)
    let prooflib_res = {
        let mut store = SlabEvidenceStore::default();
        let mut b = ident.build_trusted_basis();
        let (simd_mods, simd_cid) = ensure_cone(
            &mut b,
            vec![
                MOD_WASM.into(),
                MOD_WASM_SIMD.into(),
                MOD_WASM_SIMD_TARGET.into(),
            ],
        );
        let mk_pl = |store: &mut SlabEvidenceStore,
                     name: &str,
                     sub_deps: Vec<ProoflibDepRef>,
                     mods: Vec<String>,
                     cid: wrela_admit::kernel_id::TargetConeId|
         -> (Digest, EvidenceId) {
            let dig = d(&format!("topo3.pl:{name}"));
            let cl = ClaimRecord {
                proposition_version: 1,
                kind: ClaimKind::Composition,
                subjects: vec![subj("prooflib", SubjectKind::ProoflibModule, dig)],
                quantified_domain_digest: d("dom:topo3"),
                observation_model_digest: d("obs:topo3"),
                assumption_digests: vec![],
                conclusion_digest: d(&format!("conc:topo3:{name}")),
            };
            let cl_id = ClaimId(store.put_object(&EvidenceObject::Claim(cl), &limits));
            let ev = EvidenceRecord {
                claim_id: cl_id,
                rule_version: 1,
                lean_export_digest: d(&format!("lean:topo3:{name}")),
                proof_dependency_digests: vec![],
                premises: vec![],
                prooflib_deps: sub_deps,
                tool_evidence: vec![],
                attestation: full_quorum(d(&format!("tx:topo3:{name}"))),
                core_kernel_id: ck,
                target_cone_modules: mods,
                target_cone_id: cid,
            };
            (
                dig,
                EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), &limits)),
            )
        };
        let (base_dig, base_ev) = mk_pl(
            &mut store,
            "Prooflib.BaseSimd",
            vec![],
            simd_mods.clone(),
            simd_cid,
        );
        let (mid_dig, mid_ev) = mk_pl(
            &mut store,
            "Prooflib.MidSimd",
            vec![ProoflibDepRef {
                module_name: "Prooflib.BaseSimd".into(),
                module_digest: base_dig,
                evidence_id: base_ev,
            }],
            vec![],
            wrela_admit::kernel_id::TargetConeId::empty(),
        );

        let mut consumers = BTreeSet::new();
        let mut disjoint = BTreeSet::new();
        for i in 0..8u64 {
            let (rid, _, _, _) = build_app_root(
                &mut store,
                &mut b,
                &limits,
                100 + i,
                "pl_consumer",
                vec![],
                vec![(
                    ProoflibDepRef {
                        module_name: "Prooflib.MidSimd".into(),
                        module_digest: mid_dig,
                        evidence_id: mid_ev,
                    },
                    simd_mods.clone(),
                )],
                vec![],
                None,
                None,
                4,
                None,
            );
            consumers.insert(rid);
        }
        for i in 0..8u64 {
            let (rid, _, _, _) = build_app_root(
                &mut store,
                &mut b,
                &limits,
                200 + i,
                "pl_disjoint",
                if i % 2 == 0 {
                    vec![]
                } else {
                    vec![MOD_DATAFLOW_WITNESS.into()]
                },
                vec![],
                vec![],
                None,
                None,
                4,
                None,
            );
            disjoint.insert(rid);
        }
        let all_roots: Vec<AdmissionRootId> =
            consumers.iter().chain(disjoint.iter()).copied().collect();
        let baseline_ok = all_roots
            .iter()
            .all(|&r| validate_admission_root(&store, r, &limits, &b).is_ok());

        let idx = ReverseEvidenceIndex::build(&store, &all_roots, &limits).unwrap();
        let rot_b = basis_with_rotated_module(&b, MOD_WASM_SIMD, "topo3");
        let oracle_inv = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_b);
        let idx_cone_inv = idx
            .invalidated_by(&InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_WASM_SIMD.into(),
            })
            .invalidated_roots;
        let idx_pl_inv = idx
            .invalidated_by(&InvalidationTrigger::ProoflibChanged {
                module_name: "Prooflib.BaseSimd".into(),
                new_digest: Some(d("topo3.pl:BaseSimd:v2")),
            })
            .invalidated_roots;

        // Negative: indirect SIMD prooflib omitted from root's target_cone_modules -> UndeclaredTargetModule
        let (smuggled_root, _, _, _) = build_app_root(
            &mut store,
            &mut b,
            &limits,
            299,
            "smuggled",
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: "Prooflib.MidSimd".into(),
                    module_digest: mid_dig,
                    evidence_id: mid_ev,
                },
                vec![], // intentionally omit simd_mods from root!
            )],
            vec![],
            None,
            None,
            0,
            None,
        );
        let smuggled_rejected = matches!(
            validate_admission_root(&store, smuggled_root, &limits, &b),
            Err(EvidenceError::UndeclaredTargetModule(_, ref m)) if m == MOD_WASM_SIMD || m == MOD_WASM || m == MOD_WASM_SIMD_TARGET
        );

        let fn_cone = oracle_inv.difference(&idx_cone_inv).count();
        let fp_cone = idx_cone_inv.difference(&oracle_inv).count();
        let fn_pl = oracle_inv.difference(&idx_pl_inv).count();
        let fp_pl = idx_pl_inv.difference(&oracle_inv).count();

        JVal::obj(vec![
            ("baseline_all_valid", JVal::Bool(baseline_ok)),
            ("consumer_roots", JVal::u(consumers.len())),
            ("disjoint_roots", JVal::u(disjoint.len())),
            ("oracle_invalidated", JVal::u(oracle_inv.len())),
            ("exact_consumer_match", JVal::Bool(oracle_inv == consumers)),
            ("cone_false_negatives", JVal::u(fn_cone)),
            ("cone_false_positives", JVal::u(fp_cone)),
            ("transitive_prooflib_false_negatives", JVal::u(fn_pl)),
            ("transitive_prooflib_false_positives", JVal::u(fp_pl)),
            (
                "undeclared_indirect_target_rejected",
                JVal::Bool(smuggled_rejected),
            ),
        ])
    };

    // 4. Alternative derivations (same RealizationId & ContractId, different Evidence / AdmissionRoot)
    //    + budget-only recheck reusing Refinement & CostBound EvidenceIds!
    let alt_deriv_res = {
        let mut store = SlabEvidenceStore::default();
        let mut b = ident.build_trusted_basis();
        let shared = build_shared_fixtures(&mut store, &mut b, &limits);

        // Derivation A: direct proof (no prooflib, no tool)
        let (root_a, cid_a, rid_a, _) = build_app_root(
            &mut store,
            &mut b,
            &limits,
            301,
            "alt_direct",
            vec![],
            vec![],
            vec![],
            None,
            None,
            2,
            None,
        );
        // Fetch plan/target/source from root_a so Derivation B binds the EXACT same RealizationId & ContractId
        let raw_a = wrela_admit::evidence::EvidenceStore::load_object(&store, root_a.0)
            .unwrap()
            .unwrap();
        let EvidenceObject::AdmissionRoot(rec_a) =
            wrela_admit::evidence::decode_object(&raw_a, &limits).unwrap()
        else {
            unreachable!();
        };

        // Derivation B: prooflib + tool assisted proof for IDENTICAL RealizationId & ContractId!
        let (root_b, cid_b, rid_b, _) = build_app_root(
            &mut store,
            &mut b,
            &limits,
            302,
            "alt_prooflib",
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_clock_name.clone(),
                    module_digest: shared.pl_clock_digest,
                    evidence_id: shared.pl_clock_ev,
                },
                shared.pl_clock_mods.clone(),
            )],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: shared.tool_c_digest,
                evidence_id: shared.tool_c_ev,
            }],
            None,
            Some((
                cid_a,
                rid_a,
                rec_a.target_descriptor_digest,
                rec_a.structural_plan_digest,
                rec_a.source_digest,
            )),
            3,
            None,
        );

        let cl_a = validate_admission_root(&store, root_a, &limits, &b).unwrap();
        let cl_b = validate_admission_root(&store, root_b, &limits, &b).unwrap();
        let same_real = cl_a.realization_id == cl_b.realization_id && rid_a == rid_b;
        let same_contract = cl_a.contract_id == cl_b.contract_id && cid_a == cid_b;
        let distinct_roots = root_a != root_b;

        // Rotating ClockMonitor invalidates ONLY root_b; root_a (same RealizationId) stays valid!
        let rot_clock = basis_with_rotated_module(&b, MOD_CLOCK_MONITOR, "topo4");
        let a_valid_after_rot =
            validate_admission_root(&store, root_a, &limits, &rot_clock).is_ok();
        let b_invalid_after_rot =
            validate_admission_root(&store, root_b, &limits, &rot_clock).is_err();

        // Budget-only recheck (Contract B: budget 100 -> 90, reusing identical Source, Refinement, CostBound EvidenceIds)
        let new_deploy = DeployId(d("topo4.tighter_deploy_90"));
        let src_eid = rec_a
            .goal_slots
            .iter()
            .find(|g| g.slot == GoalSlot::SourceCorrespondence)
            .unwrap()
            .evidence_id;
        let ref_eid = rec_a
            .goal_slots
            .iter()
            .find(|g| g.slot == GoalSlot::Refinement)
            .unwrap()
            .evidence_id;
        let cost_eid = rec_a
            .goal_slots
            .iter()
            .find(|g| g.slot == GoalSlot::CostBound)
            .unwrap()
            .evidence_id;
        let cost_raw = wrela_admit::evidence::EvidenceStore::load_object(&store, cost_eid.0)
            .unwrap()
            .unwrap();
        let EvidenceObject::Evidence(cost_ev) =
            wrela_admit::evidence::decode_object(&cost_raw, &limits).unwrap()
        else {
            unreachable!();
        };
        let bud90_cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::BudgetComparison,
            subjects: canon_subjects(vec![
                subj("deploy", SubjectKind::DeployArtifact, new_deploy.0),
                subj("realization", SubjectKind::Realization, rid_a.0),
            ]),
            quantified_domain_digest: d("q:bud90"),
            observation_model_digest: d("o:bud90"),
            assumption_digests: vec![],
            conclusion_digest: d("conc:bud90_ge_80"),
        };
        let bud90_cid = ClaimId(store.put_object(&EvidenceObject::Claim(bud90_cl), &limits));
        let bud90_ev = EvidenceRecord {
            claim_id: bud90_cid,
            rule_version: 1,
            lean_export_digest: d("lean:bud90"),
            proof_dependency_digests: vec![],
            premises: vec![PremiseSlot {
                slot_name: "p0_cost".into(),
                edge_kind: EdgeKind::CostBound,
                evidence_id: cost_eid,
                expected_claim_kind: ClaimKind::CostBound,
                expected_subject: subj("realization", SubjectKind::Realization, rid_a.0),
                expected_claim_id: Some(cost_ev.claim_id),
            }],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(d("tx:bud90")),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
        };
        let bud90_eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(bud90_ev), &limits));
        let root_bud90_rec = AdmissionRootRecord {
            deploy_id: new_deploy,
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
                    evidence_id: bud90_eid,
                },
            ],
            cost_axes: vec![CostAxisBound {
                axis: "steps".into(),
                lin_num: 1,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 90,
            }],
            ..rec_a
        };
        let root_bud90 = AdmissionRootId(
            store.put_object(&EvidenceObject::AdmissionRoot(root_bud90_rec), &limits),
        );
        let cl_bud90 = validate_admission_root(&store, root_bud90, &limits, &b).unwrap();
        let reused_ref_and_cost = cl_bud90.topological_evidence_order.contains(&ref_eid)
            && cl_bud90.topological_evidence_order.contains(&cost_eid)
            && cl_bud90.realization_id == Some(rid_a)
            && root_bud90 != root_a;

        JVal::obj(vec![
            ("same_realization_id", JVal::Bool(same_real)),
            ("same_contract_id", JVal::Bool(same_contract)),
            ("distinct_admission_roots", JVal::Bool(distinct_roots)),
            (
                "direct_root_valid_after_prooflib_cone_change",
                JVal::Bool(a_valid_after_rot),
            ),
            (
                "prooflib_root_invalid_after_cone_change",
                JVal::Bool(b_invalid_after_rot),
            ),
            (
                "budget_only_recheck_reuses_refinement_and_cost",
                JVal::Bool(reused_ref_and_cost),
            ),
        ])
    };

    // 5. Multi-generation tool receipts (gen0 K1 <- gen1 CompilerC <- gen2 Elaborator)
    let tool_gen_res = {
        let mut store = SlabEvidenceStore::default();
        let mut b = ident.build_trusted_basis();
        let shared = build_shared_fixtures(&mut store, &mut b, &limits);

        let (r_gen0, _, _, _) = build_app_root(
            &mut store,
            &mut b,
            &limits,
            401,
            "tool_gen0",
            vec![],
            vec![],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::CheckerK1,
                tool_artifact_digest: shared.tool_k1_digest,
                evidence_id: shared.tool_k1_ev,
            }],
            None,
            None,
            2,
            None,
        );
        let (r_gen1, _, _, _) = build_app_root(
            &mut store,
            &mut b,
            &limits,
            402,
            "tool_gen1",
            vec![],
            vec![],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: shared.tool_c_digest,
                evidence_id: shared.tool_c_ev,
            }],
            None,
            None,
            2,
            None,
        );
        let (r_gen2, _, _, _) = build_app_root(
            &mut store,
            &mut b,
            &limits,
            403,
            "tool_gen2",
            vec![],
            vec![],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::Elaborator,
                tool_artifact_digest: shared.tool_elab_digest,
                evidence_id: shared.tool_elab_ev,
            }],
            None,
            None,
            2,
            None,
        );
        let roots = vec![r_gen0, r_gen1, r_gen2];
        let baseline_ok = roots
            .iter()
            .all(|&r| validate_admission_root(&store, r, &limits, &b).is_ok());

        let idx = ReverseEvidenceIndex::build(&store, &roots, &limits).unwrap();
        let idx_inv = idx
            .invalidated_by(&InvalidationTrigger::ToolArtifactChanged {
                tool_artifact_digest: shared.tool_c_digest,
            })
            .invalidated_roots;
        let revoked_store = RevokingStore {
            inner: &store,
            revoked: BTreeSet::from([shared.tool_c_ev.0]),
        };
        let oracle_inv = oracle_invalidated_roots(&revoked_store, &roots, &limits, &b);
        let expected_set = BTreeSet::from([r_gen1, r_gen2]);

        // Negative: conflicting tool_artifact_digest -> evidence_id binding across two nodes -> InvalidRecord
        let dup_tool_ev = EvidenceRecord {
            claim_id: {
                let cl = ClaimRecord {
                    proposition_version: 1,
                    kind: ClaimKind::ToolSoundness,
                    subjects: vec![subj(
                        "tool",
                        SubjectKind::ToolArtifact,
                        shared.tool_c_digest,
                    )],
                    quantified_domain_digest: d("dom:tool:alt"),
                    observation_model_digest: d("obs:tool:alt"),
                    assumption_digests: vec![],
                    conclusion_digest: d("conc:tool:alt"),
                };
                ClaimId(store.put_object(&EvidenceObject::Claim(cl), &limits))
            },
            rule_version: 1,
            lean_export_digest: d("lean:tool:alt_conflict"),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(d("tx:tool:alt_conflict")),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
        };
        let dup_tool_eid =
            EvidenceId(store.put_object(&EvidenceObject::Evidence(dup_tool_ev), &limits));
        let conflict_cl_sub = subj("contract", SubjectKind::Contract, d("conflict:sub"));
        let conflict_cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::Refinement,
            subjects: vec![conflict_cl_sub.clone()],
            quantified_domain_digest: d("q:conf"),
            observation_model_digest: d("o:conf"),
            assumption_digests: vec![],
            conclusion_digest: d("c:conf"),
        };
        let conflict_cid = ClaimId(store.put_object(&EvidenceObject::Claim(conflict_cl), &limits));
        let child_ev = EvidenceRecord {
            claim_id: conflict_cid,
            rule_version: 1,
            lean_export_digest: d("lean:conf:child"),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: vec![ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: shared.tool_c_digest,
                evidence_id: dup_tool_eid,
            }],
            attestation: full_quorum(d("tx:conf:child")),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
        };
        let child_eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(child_ev), &limits));
        let parent_ev = EvidenceRecord {
            claim_id: conflict_cid,
            rule_version: 1,
            lean_export_digest: d("lean:conf:parent"),
            proof_dependency_digests: vec![],
            premises: vec![PremiseSlot {
                slot_name: "p0".into(),
                edge_kind: EdgeKind::Refinement,
                evidence_id: child_eid,
                expected_claim_kind: ClaimKind::Refinement,
                expected_subject: conflict_cl_sub,
                expected_claim_id: Some(conflict_cid),
            }],
            prooflib_deps: vec![],
            tool_evidence: vec![ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: shared.tool_c_digest,
                evidence_id: shared.tool_c_ev,
            }],
            attestation: full_quorum(d("tx:conf:parent")),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
        };
        let parent_eid =
            EvidenceId(store.put_object(&EvidenceObject::Evidence(parent_ev), &limits));
        let conflict_rejected = matches!(
            validate_evidence_node(&store, parent_eid, &limits, &b),
            Err(EvidenceError::InvalidRecord(ref m)) if m.contains("conflicting tool_evidence")
        );

        JVal::obj(vec![
            ("baseline_all_valid", JVal::Bool(baseline_ok)),
            ("generations_tested", JVal::u(3)),
            (
                "gen1_and_gen2_invalidated_gen0_preserved",
                JVal::Bool(oracle_inv == expected_set),
            ),
            (
                "false_negatives",
                JVal::u(oracle_inv.difference(&idx_inv).count()),
            ),
            (
                "false_positives",
                JVal::u(idx_inv.difference(&oracle_inv).count()),
            ),
            (
                "conflicting_tool_binding_rejected",
                JVal::Bool(conflict_rejected),
            ),
        ])
    };

    // 6. Wide fan-out graphs (exact default max_fanout=256 and HARD_LIMITS max_fanout=1024 + over-limit rejection)
    let wide_fanout_res = {
        let test_fanout = |cap: usize, lim: &GraphLimits| -> (bool, usize, usize, bool) {
            let mut store = SlabEvidenceStore::default();
            let mut premises = Vec::with_capacity(cap + 1);
            for i in 0..=cap {
                let sub = subj(
                    "contract",
                    SubjectKind::Contract,
                    d_u64("fan.sub", i as u64),
                );
                let cl = ClaimRecord {
                    proposition_version: 1,
                    kind: ClaimKind::Refinement,
                    subjects: vec![sub.clone()],
                    quantified_domain_digest: d("dom:fan"),
                    observation_model_digest: d("obs:fan"),
                    assumption_digests: vec![],
                    conclusion_digest: d_u64("fan.conc", i as u64),
                };
                let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), lim));
                let ev = EvidenceRecord {
                    claim_id: cid,
                    rule_version: 1,
                    lean_export_digest: d_u64("fan.leaf", i as u64),
                    proof_dependency_digests: vec![],
                    premises: vec![],
                    prooflib_deps: vec![],
                    tool_evidence: vec![],
                    attestation: full_quorum(d_u64("fan.tx", i as u64)),
                    core_kernel_id: ck,
                    target_cone_modules: vec![],
                    target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
                };
                let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), lim));
                premises.push(PremiseSlot {
                    slot_name: format!("p_{i:04}"),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: eid,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: sub,
                    expected_claim_id: Some(cid),
                });
            }
            let top_cl = ClaimRecord {
                proposition_version: 1,
                kind: ClaimKind::Refinement,
                subjects: vec![subj("contract", SubjectKind::Contract, d("fan.top"))],
                quantified_domain_digest: d("dom:fan"),
                observation_model_digest: d("obs:fan"),
                assumption_digests: vec![],
                conclusion_digest: d("fan.top.conc"),
            };
            let top_cid = ClaimId(store.put_object(&EvidenceObject::Claim(top_cl), lim));
            let ok_ev = EvidenceRecord {
                claim_id: top_cid,
                rule_version: 1,
                lean_export_digest: d("fan.top.ok"),
                proof_dependency_digests: vec![],
                premises: premises[..cap].to_vec(),
                prooflib_deps: vec![],
                tool_evidence: vec![],
                attestation: full_quorum(d("fan.top.tx")),
                core_kernel_id: ck,
                target_cone_modules: vec![],
                target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
            };
            let ok_eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ok_ev), lim));
            let cl = validate_evidence_node(&store, ok_eid, lim, &basis).unwrap();

            // +1 past cap must fail with LimitExceeded(Fanout, cap, cap + 1, _)
            let over_ev = EvidenceRecord {
                claim_id: top_cid,
                rule_version: 1,
                lean_export_digest: d("fan.top.over"),
                proof_dependency_digests: vec![],
                premises,
                prooflib_deps: vec![],
                tool_evidence: vec![],
                attestation: full_quorum(d("fan.top.over.tx")),
                core_kernel_id: ck,
                target_cone_modules: vec![],
                target_cone_id: wrela_admit::kernel_id::TargetConeId::empty(),
            };
            let over_rejected = matches!(
                encode_object(&EvidenceObject::Evidence(over_ev), lim),
                Err(EvidenceError::LimitExceeded(LimitKind::Fanout, c, a, _)) if c == cap && a == cap + 1
            );
            (
                cl.metrics.evidence_nodes_visited == cap + 1,
                cl.metrics.evidence_nodes_visited,
                cl.metrics.edge_checks,
                over_rejected,
            )
        };
        let (d_ok, d_vis, d_edges, d_over_rej) = test_fanout(limits.max_fanout, &limits);
        let (h_ok, h_vis, h_edges, h_over_rej) = test_fanout(HARD_LIMITS.max_fanout, &HARD_LIMITS);
        JVal::obj(vec![
            ("default_cap", JVal::u(limits.max_fanout)),
            ("default_exact_ok", JVal::Bool(d_ok)),
            ("default_nodes_visited", JVal::u(d_vis)),
            ("default_edge_checks", JVal::u(d_edges)),
            ("default_plus_one_rejected", JVal::Bool(d_over_rej)),
            ("hard_cap", JVal::u(HARD_LIMITS.max_fanout)),
            ("hard_exact_ok", JVal::Bool(h_ok)),
            ("hard_nodes_visited", JVal::u(h_vis)),
            ("hard_edge_checks", JVal::u(h_edges)),
            ("hard_plus_one_rejected", JVal::Bool(h_over_rej)),
        ])
    };

    // 7. Supplier & scoped-model changes (dependent vs disjoint roots)
    let supplier_res = {
        let mut store = SlabEvidenceStore::default();
        let mut b = ident.build_trusted_basis();
        let shared = build_shared_fixtures(&mut store, &mut b, &limits);

        let mut journal_roots = BTreeSet::new();
        let mut mem_roots = BTreeSet::new();
        let mut dataflow_roots = BTreeSet::new();
        for i in 0..6u64 {
            let (rj, _, _, _) = build_app_root(
                &mut store,
                &mut b,
                &limits,
                500 + i,
                "sup_journal",
                vec![],
                vec![],
                vec![],
                Some((
                    shared.supplier_journal_ev,
                    shared.supplier_journal_claim,
                    shared.supplier_journal_sub.clone(),
                    shared.supplier_journal_mods.clone(),
                )),
                None,
                3,
                None,
            );
            journal_roots.insert(rj);
            let (rm, _, _, _) = build_app_root(
                &mut store,
                &mut b,
                &limits,
                600 + i,
                "sup_mem",
                vec![MOD_WASM.into(), MOD_WASM_TARGET.into()],
                vec![],
                vec![],
                Some((
                    shared.supplier_mem_ev,
                    shared.supplier_mem_claim,
                    shared.supplier_mem_sub.clone(),
                    vec![],
                )),
                None,
                3,
                None,
            );
            mem_roots.insert(rm);
            let (rd, _, _, _) = build_app_root(
                &mut store,
                &mut b,
                &limits,
                700 + i,
                "sup_dataflow",
                vec![MOD_DATAFLOW_WITNESS.into()],
                vec![],
                vec![],
                None,
                None,
                3,
                None,
            );
            dataflow_roots.insert(rd);
        }
        let all_roots: Vec<AdmissionRootId> = journal_roots
            .iter()
            .chain(mem_roots.iter())
            .chain(dataflow_roots.iter())
            .copied()
            .collect();
        let baseline_ok = all_roots
            .iter()
            .all(|&r| validate_admission_root(&store, r, &limits, &b).is_ok());

        let idx = ReverseEvidenceIndex::build(&store, &all_roots, &limits).unwrap();
        let rot_virtio = basis_with_rotated_module(&b, MOD_VIRTIO_BLK, "topo7");
        let oracle_inv = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_virtio);
        let idx_mod_inv = idx
            .invalidated_by(&InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_VIRTIO_BLK.into(),
            })
            .invalidated_roots;
        let idx_ev_inv = idx
            .invalidated_by(&InvalidationTrigger::EvidenceNodeChanged {
                evidence_id: shared.supplier_journal_ev,
            })
            .invalidated_roots;

        let dis_intact = mem_roots
            .iter()
            .chain(dataflow_roots.iter())
            .all(|r| !oracle_inv.contains(r));

        JVal::obj(vec![
            ("baseline_all_valid", JVal::Bool(baseline_ok)),
            ("dependent_journal_roots", JVal::u(journal_roots.len())),
            (
                "disjoint_mem_and_dataflow_roots",
                JVal::u(mem_roots.len() + dataflow_roots.len()),
            ),
            (
                "oracle_exact_dependent_match",
                JVal::Bool(oracle_inv == journal_roots),
            ),
            ("disjoint_roots_untouched", JVal::Bool(dis_intact)),
            (
                "module_trigger_fn",
                JVal::u(oracle_inv.difference(&idx_mod_inv).count()),
            ),
            (
                "module_trigger_fp",
                JVal::u(idx_mod_inv.difference(&oracle_inv).count()),
            ),
            (
                "evidence_trigger_fn",
                JVal::u(oracle_inv.difference(&idx_ev_inv).count()),
            ),
            (
                "evidence_trigger_fp",
                JVal::u(idx_ev_inv.difference(&oracle_inv).count()),
            ),
        ])
    };

    JVal::obj(vec![
        ("chains", JVal::Arr(chain_rows)),
        ("diamonds", JVal::Arr(diamond_rows)),
        ("shared_prooflib", prooflib_res),
        ("alternative_derivations", alt_deriv_res),
        ("tool_generations", tool_gen_res),
        ("wide_fanout", wide_fanout_res),
        ("supplier_and_scoped_model", supplier_res),
    ])
}

/// Helper used by `experiments.rs` and `scale.rs` to check if a single record exceeds `max_record_bytes`.
pub fn make_oversized_record_bytes(cap: usize) -> (Digest, Vec<u8>) {
    let mut raw = vec![0x5Au8; cap + 1];
    raw[..6].copy_from_slice(wrela_admit::evidence::EVIDENCE_TLV_MAGIC);
    let id = sha256(&raw);
    (id, raw)
}
