//! Live Mandatory Experiments 1–5 for AU-P7:
//!   1. Scoped changes (Tier 0B target cone, prooflib, supplier, tool) vs Tier 0A forward oracle
//!   2. Global `core_kernel_id` identity bump (100% root invalidation)
//!   3. Tier 2A index loss & malicious corruption vs authoritative Tier 0A verdicts + cold rebuild
//!   4. Oversized closure rejection BEFORE uncontrolled work (+1 past every GraphLimits axis)
//!   5. `AU-T1` non-register `DataflowWitness` live exercise & scoped isolation

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

use wrela_admit::evidence::{
    AdmissionRootId, ClaimId, ClaimKind, ClaimRecord, CostAxisBound, EVIDENCE_TLV_MAGIC,
    EVIDENCE_TLV_VERSION, EdgeKind, EvidenceError, EvidenceId, EvidenceObject, EvidenceRecord,
    EvidenceStore, GraphLimits, HARD_LIMITS, LimitKind, PremiseSlot, ProoflibDepRef, RecordKind,
    SubjectKind, ToolEvidenceRef, ToolKind, TrustedBasis, validate_admission_root,
    validate_evidence_node,
};
use wrela_admit::kernel_id::{TargetConeId, compute_target_cone_identity};
use wrela_admit::sha256::{Digest, sha256};
use wrela_policy::evidence_index::{
    InvalidationTrigger, ReverseEvidenceIndex, validate_roots_authoritatively,
};

use crate::builder::{
    DATAFLOW_AFFINE_FILTER_WINDOW_BYTES, MOD_CLOCK_MONITOR, MOD_DATAFLOW_WITNESS, MOD_VIRTIO_BLK,
    MOD_WASM, MOD_WASM_SIMD, MOD_WASM_SIMD_TARGET, MOD_WASM_TARGET, RepoIdentities,
    basis_with_bumped_core_kernel, basis_with_rotated_module, build_app_root,
    build_shared_fixtures, d, d_u64, full_quorum, subj,
};
use crate::json_out::JVal;
use crate::store::{CountingStore, RevokingStore, SlabEvidenceStore};
use crate::topologies::make_oversized_record_bytes;

fn oracle_invalidated_roots<S: EvidenceStore>(
    store: &S,
    roots: &[AdmissionRootId],
    limits: &GraphLimits,
    basis: &TrustedBasis,
) -> (BTreeSet<AdmissionRootId>, BTreeMap<String, usize>) {
    let mut inv = BTreeSet::new();
    let mut err_counts: BTreeMap<String, usize> = BTreeMap::new();
    for &rid in roots {
        if let Err(e) = validate_admission_root(store, rid, limits, basis) {
            inv.insert(rid);
            let tag = match e {
                EvidenceError::CoreKernelMismatch(..) => "CoreKernelMismatch",
                EvidenceError::TargetConeMismatch(..) => "TargetConeMismatch",
                EvidenceError::MissingObject(..) => "MissingObject",
                EvidenceError::UndeclaredTargetModule(..) => "UndeclaredTargetModule",
                _ => "OtherError",
            };
            *err_counts.entry(tag.to_string()).or_default() += 1;
        }
    }
    (inv, err_counts)
}

/// Run Mandatory Experiments 1, 2, 3, and 4 on real compiled Tier 0A validator + Tier 2A reverse index.
pub fn run_mandatory_experiments(ident: &RepoIdentities) -> JVal {
    let limits = GraphLimits::default();
    let mut store = SlabEvidenceStore::with_capacity(512 * 1024, 2048);
    let mut basis = ident.build_trusted_basis();
    let shared = build_shared_fixtures(&mut store, &mut basis, &limits);

    let mut rv64_roots = BTreeSet::new();
    let mut wasm_int_roots = BTreeSet::new();
    let mut simd_direct_roots = BTreeSet::new();
    let mut simd_prooflib_roots = BTreeSet::new();
    let mut clock_prooflib_roots = BTreeSet::new();
    let mut supplier_journal_roots = BTreeSet::new();
    let mut tool_c_roots = BTreeSet::new();
    let mut dataflow_roots = BTreeSet::new();

    for i in 0..10u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1000 + i,
            "rv64",
            vec![],
            vec![],
            vec![],
            None,
            None,
            4,
            None,
        );
        rv64_roots.insert(r);
    }
    for i in 0..10u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1100 + i,
            "wasm_int",
            vec![MOD_WASM.into(), MOD_WASM_TARGET.into()],
            vec![],
            vec![],
            None,
            None,
            4,
            None,
        );
        wasm_int_roots.insert(r);
    }
    for i in 0..8u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1200 + i,
            "simd_direct",
            vec![
                MOD_WASM.into(),
                MOD_WASM_SIMD.into(),
                MOD_WASM_SIMD_TARGET.into(),
            ],
            vec![],
            vec![],
            None,
            None,
            4,
            None,
        );
        simd_direct_roots.insert(r);
    }
    for i in 0..8u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1300 + i,
            "simd_prooflib",
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_simd_name.clone(),
                    module_digest: shared.pl_simd_digest,
                    evidence_id: shared.pl_simd_ev,
                },
                shared.pl_simd_mods.clone(),
            )],
            vec![],
            None,
            None,
            4,
            None,
        );
        simd_prooflib_roots.insert(r);
    }
    for i in 0..8u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1400 + i,
            "clock_prooflib",
            vec![],
            vec![(
                ProoflibDepRef {
                    module_name: shared.pl_clock_name.clone(),
                    module_digest: shared.pl_clock_digest,
                    evidence_id: shared.pl_clock_ev,
                },
                shared.pl_clock_mods.clone(),
            )],
            vec![],
            None,
            None,
            4,
            None,
        );
        clock_prooflib_roots.insert(r);
    }
    for i in 0..8u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1500 + i,
            "supplier_journal",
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
            4,
            None,
        );
        supplier_journal_roots.insert(r);
    }
    for i in 0..8u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1600 + i,
            "tool_c",
            vec![],
            vec![],
            vec![ToolEvidenceRef {
                tool_kind: ToolKind::CompilerC,
                tool_artifact_digest: shared.tool_c_digest,
                evidence_id: shared.tool_c_ev,
            }],
            None,
            None,
            4,
            None,
        );
        tool_c_roots.insert(r);
    }
    for i in 0..8u64 {
        let (r, _, _, _) = build_app_root(
            &mut store,
            &mut basis,
            &limits,
            1700 + i,
            "dataflow",
            vec![MOD_DATAFLOW_WITNESS.into()],
            vec![],
            vec![],
            None,
            None,
            4,
            None,
        );
        dataflow_roots.insert(r);
    }

    let all_roots: Vec<AdmissionRootId> = rv64_roots
        .iter()
        .chain(wasm_int_roots.iter())
        .chain(simd_direct_roots.iter())
        .chain(simd_prooflib_roots.iter())
        .chain(clock_prooflib_roots.iter())
        .chain(supplier_journal_roots.iter())
        .chain(tool_c_roots.iter())
        .chain(dataflow_roots.iter())
        .copied()
        .collect();
    let total_roots = all_roots.len();

    let (base_inv, _) = oracle_invalidated_roots(&store, &all_roots, &limits, &basis);
    let idx_t0 = Instant::now();
    let idx = ReverseEvidenceIndex::build(&store, &all_roots, &limits).unwrap();
    let idx_build_us = idx_t0.elapsed().as_micros() as u64;

    // --- Experiment 1: Scoped changes (4 distinct classes) vs exhaustive Tier 0A forward oracle ---
    let mut scoped_cases = Vec::new();
    let run_scoped = |id: &str,
                      trigger: &InvalidationTrigger,
                      oracle_set: &BTreeSet<AdmissionRootId>,
                      expected_set: &BTreeSet<AdmissionRootId>,
                      err_counts: &BTreeMap<String, usize>|
     -> JVal {
        let qt0 = Instant::now();
        let rep = idx.invalidated_by(trigger);
        let query_us = qt0.elapsed().as_micros() as u64;
        let fns = oracle_set.difference(&rep.invalidated_roots).count();
        let fps = rep.invalidated_roots.difference(oracle_set).count();
        let disjoint_expected = total_roots - expected_set.len();
        let disjoint_untouched = rep.unaffected_roots.len() == disjoint_expected
            && rep.unaffected_roots.is_disjoint(oracle_set);
        let errs_json = JVal::Obj(
            err_counts
                .iter()
                .map(|(k, &v)| (k.clone(), JVal::u(v)))
                .collect(),
        );
        JVal::obj(vec![
            ("id", JVal::s(id)),
            ("total_roots", JVal::u(total_roots)),
            ("expected_impacted", JVal::u(expected_set.len())),
            ("oracle_invalidated", JVal::u(oracle_set.len())),
            ("index_invalidated", JVal::u(rep.invalidated_roots.len())),
            ("unaffected_roots", JVal::u(rep.unaffected_roots.len())),
            (
                "exact_expected_match",
                JVal::Bool(oracle_set == expected_set),
            ),
            ("false_negatives", JVal::u(fns)),
            ("false_positives", JVal::u(fps)),
            ("disjoint_roots_untouched", JVal::Bool(disjoint_untouched)),
            ("index_query_us", JVal::U64(query_us)),
            ("tier0a_error_breakdown", errs_json),
        ])
    };

    // 1a. Scoped Tier 0B target cone change (`WrelaTargets.Isa.WasmSimd`)
    {
        let rot_b = basis_with_rotated_module(&basis, MOD_WASM_SIMD, "exp1_simd");
        let (oracle_inv, errs) = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_b);
        let expected: BTreeSet<AdmissionRootId> = simd_direct_roots
            .union(&simd_prooflib_roots)
            .copied()
            .collect();
        scoped_cases.push(run_scoped(
            "scoped_target_cone_wasm_simd",
            &InvalidationTrigger::TargetModuleChanged {
                module_name: MOD_WASM_SIMD.into(),
            },
            &oracle_inv,
            &expected,
            &errs,
        ));
    }

    // 1b. Scoped shared prooflib change (`Prooflib.ClockLaw` via `ClockMonitor` cone + direct revocation)
    {
        let rot_b = basis_with_rotated_module(&basis, MOD_CLOCK_MONITOR, "exp1_clock");
        let (oracle_inv, errs) = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_b);
        scoped_cases.push(run_scoped(
            "scoped_prooflib_clock_law",
            &InvalidationTrigger::ProoflibChanged {
                module_name: shared.pl_clock_name.clone(),
                new_digest: Some(d("prooflib_clock_v2")),
            },
            &oracle_inv,
            &clock_prooflib_roots,
            &errs,
        ));
    }

    // 1c. Scoped supplier change (`Supplier.JournalFlush` via `VirtioBlk` cone)
    {
        let rot_b = basis_with_rotated_module(&basis, MOD_VIRTIO_BLK, "exp1_supplier");
        let (oracle_inv, errs) = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_b);
        scoped_cases.push(run_scoped(
            "scoped_supplier_journal_flush",
            &InvalidationTrigger::EvidenceNodeChanged {
                evidence_id: shared.supplier_journal_ev,
            },
            &oracle_inv,
            &supplier_journal_roots,
            &errs,
        ));
    }

    // 1d. Scoped tool artifact change (`CompilerC` revocation)
    {
        let rev_store = RevokingStore {
            inner: &store,
            revoked: BTreeSet::from([shared.tool_c_ev.0]),
        };
        let (oracle_inv, errs) = oracle_invalidated_roots(&rev_store, &all_roots, &limits, &basis);
        scoped_cases.push(run_scoped(
            "scoped_tool_compiler_c",
            &InvalidationTrigger::ToolArtifactChanged {
                tool_artifact_digest: shared.tool_c_digest,
            },
            &oracle_inv,
            &tool_c_roots,
            &errs,
        ));
    }

    // --- Experiment 2: Global `core_kernel_id` identity bump (100% root invalidation) ---
    let (bumped_basis, new_ck) = basis_with_bumped_core_kernel(&basis, "exp2_global");
    let gt0 = Instant::now();
    let global_rep = idx.invalidated_by(&InvalidationTrigger::CoreKernelChanged {
        new_core_kernel_id: new_ck,
    });
    let global_idx_us = gt0.elapsed().as_micros() as u64;
    let ot0 = Instant::now();
    let (global_oracle_inv, global_errs) =
        oracle_invalidated_roots(&store, &all_roots, &limits, &bumped_basis);
    let global_oracle_us = ot0.elapsed().as_micros() as u64;
    let exp2 = JVal::obj(vec![
        ("total_roots", JVal::u(total_roots)),
        ("oracle_invalidated", JVal::u(global_oracle_inv.len())),
        (
            "index_invalidated",
            JVal::u(global_rep.invalidated_roots.len()),
        ),
        (
            "unaffected_roots",
            JVal::u(global_rep.unaffected_roots.len()),
        ),
        (
            "all_roots_invalidated_100pct",
            JVal::Bool(
                global_oracle_inv.len() == total_roots
                    && global_rep.invalidated_roots.len() == total_roots
                    && global_rep.unaffected_roots.is_empty(),
            ),
        ),
        (
            "all_core_kernel_mismatch",
            JVal::Bool(global_errs.get("CoreKernelMismatch").copied().unwrap_or(0) == total_roots),
        ),
        (
            "false_negatives",
            JVal::u(
                global_oracle_inv
                    .difference(&global_rep.invalidated_roots)
                    .count(),
            ),
        ),
        (
            "false_positives",
            JVal::u(
                global_rep
                    .invalidated_roots
                    .difference(&global_oracle_inv)
                    .count(),
            ),
        ),
        ("index_query_us", JVal::U64(global_idx_us)),
        ("oracle_wall_us", JVal::U64(global_oracle_us)),
    ]);

    // --- Experiment 3: Index loss & malicious corruption vs Tier 0A authoritative verdicts + rebuild ---
    let mut wiped_idx = idx.clone();
    wiped_idx.corrupt_clear();
    let mut stripped_idx = idx.clone();
    stripped_idx.corrupt_drop_indirect_edges();
    let mut hidden_simd_idx = idx.clone();
    hidden_simd_idx.corrupt_hide_target_module(MOD_WASM_SIMD);

    let rot_simd_basis = basis_with_rotated_module(&basis, MOD_WASM_SIMD, "exp3_simd");
    let simd_trigger = InvalidationTrigger::TargetModuleChanged {
        module_name: MOD_WASM_SIMD.into(),
    };
    let prooflib_trigger = InvalidationTrigger::ProoflibChanged {
        module_name: shared.pl_clock_name.clone(),
        new_digest: Some(d("exp3_clock_v2")),
    };
    let expected_simd_inv: BTreeSet<AdmissionRootId> = simd_direct_roots
        .union(&simd_prooflib_roots)
        .copied()
        .collect();

    let ref_base = validate_roots_authoritatively(&store, &all_roots, &limits, &basis, Some(&idx));
    let ref_simd =
        validate_roots_authoritatively(&store, &all_roots, &limits, &rot_simd_basis, Some(&idx));
    let ref_glob =
        validate_roots_authoritatively(&store, &all_roots, &limits, &bumped_basis, Some(&idx));

    let states: [(&str, Option<&ReverseEvidenceIndex>); 5] = [
        ("healthy_index", Some(&idx)),
        ("dropped_index_none", None),
        ("wiped_index_corrupt_clear", Some(&wiped_idx)),
        ("poisoned_drop_indirect_edges", Some(&stripped_idx)),
        ("poisoned_hide_wasm_simd", Some(&hidden_simd_idx)),
    ];

    let mut corruption_rows = Vec::new();
    let mut total_divergences = 0usize;
    for (label, idx_opt) in states {
        let v_base = validate_roots_authoritatively(&store, &all_roots, &limits, &basis, idx_opt);
        let v_simd =
            validate_roots_authoritatively(&store, &all_roots, &limits, &rot_simd_basis, idx_opt);
        let v_glob =
            validate_roots_authoritatively(&store, &all_roots, &limits, &bumped_basis, idx_opt);
        let div = usize::from(v_base != ref_base)
            + usize::from(v_simd != ref_simd)
            + usize::from(v_glob != ref_glob);
        total_divergences += div;
        let untrusted_simd_reported = idx_opt
            .map(|ix| ix.invalidated_by(&simd_trigger).invalidated_roots.len())
            .unwrap_or(0);
        let untrusted_simd_missed = expected_simd_inv
            .len()
            .saturating_sub(untrusted_simd_reported);
        let untrusted_pl_reported = idx_opt
            .map(|ix| ix.invalidated_by(&prooflib_trigger).invalidated_roots.len())
            .unwrap_or(0);
        let untrusted_pl_missed = clock_prooflib_roots
            .len()
            .saturating_sub(untrusted_pl_reported);
        corruption_rows.push(JVal::obj(vec![
            ("index_state", JVal::s(label)),
            (
                "untrusted_index_simd_reported",
                JVal::u(untrusted_simd_reported),
            ),
            (
                "untrusted_index_simd_false_negatives",
                JVal::u(untrusted_simd_missed),
            ),
            (
                "untrusted_index_prooflib_reported",
                JVal::u(untrusted_pl_reported),
            ),
            (
                "untrusted_index_prooflib_false_negatives",
                JVal::u(untrusted_pl_missed),
            ),
            ("tier0a_authoritative_verdict_divergences", JVal::u(div)),
            (
                "bit_for_bit_identical_all_3_scenarios",
                JVal::Bool(div == 0),
            ),
        ]));
    }

    let rb_t0 = Instant::now();
    let rebuilt_idx = ReverseEvidenceIndex::build(&store, &all_roots, &limits).unwrap();
    let rebuild_us = rb_t0.elapsed().as_micros() as u64;
    let rebuild_exact = rebuilt_idx == idx;

    let exp3 = JVal::obj(vec![
        ("index_states_tested", JVal::Arr(corruption_rows)),
        ("total_verdict_divergences", JVal::u(total_divergences)),
        ("cold_rebuild_us", JVal::U64(rebuild_us)),
        ("initial_build_us", JVal::U64(idx_build_us)),
        ("rebuilt_index_equals_original", JVal::Bool(rebuild_exact)),
    ]);

    // --- Experiment 4: Oversized closure rejection BEFORE uncontrolled work (+1 past every limit) ---
    let exp4 = run_oversized_closure_rejections(&basis);

    JVal::obj(vec![
        ("baseline_invalid_roots", JVal::u(base_inv.len())),
        ("total_roots", JVal::u(total_roots)),
        ("exp1_scoped_changes", JVal::Arr(scoped_cases)),
        ("exp2_global_core_kernel_change", exp2),
        ("exp3_index_loss_and_corruption", exp3),
        ("exp4_oversized_closure_rejection", exp4),
    ])
}

/// Craft a valid-header TLV `EvidenceRecord` whose tag 5 (`premises`) declares `fanout_n` items
/// so Tier 0A decode hits `LimitExceeded(LimitKind::Fanout, cap, fanout_n, None)` BEFORE walking children.
fn craft_over_fanout_tlv(
    fanout_n: u32,
    ck: wrela_admit::kernel_id::CoreKernelId,
) -> (Digest, Vec<u8>) {
    let mut b = Vec::with_capacity(256);
    b.extend_from_slice(EVIDENCE_TLV_MAGIC);
    b.extend_from_slice(&EVIDENCE_TLV_VERSION.to_be_bytes());
    b.push(RecordKind::Evidence as u8);
    let dom = RecordKind::Evidence.domain().as_bytes();
    b.extend_from_slice(&(dom.len() as u32).to_be_bytes());
    b.extend_from_slice(dom);
    // 11 TLV fields
    b.extend_from_slice(&11u16.to_be_bytes());
    let push_fld = |buf: &mut Vec<u8>, tag: u16, payload: &[u8]| {
        buf.extend_from_slice(&tag.to_be_bytes());
        buf.extend_from_slice(&(payload.len() as u32).to_be_bytes());
        buf.extend_from_slice(payload);
    };
    push_fld(&mut b, 1, d("over_fanout:claim").as_bytes());
    push_fld(&mut b, 2, &1u16.to_be_bytes());
    push_fld(&mut b, 3, d("over_fanout:lean").as_bytes());
    push_fld(&mut b, 4, &0u32.to_be_bytes());
    // Tag 5: premises Vec header claiming `fanout_n` elements!
    push_fld(&mut b, 5, &fanout_n.to_be_bytes());
    push_fld(&mut b, 6, &0u32.to_be_bytes());
    push_fld(&mut b, 7, &0u32.to_be_bytes());
    // Tag 8..11 placeholders (never even reached because Tag 5 rejects immediately!)
    push_fld(&mut b, 8, &[6u8, 6u8, 0, 0, 0, 0, 1]);
    push_fld(&mut b, 9, ck.0.as_bytes());
    push_fld(&mut b, 10, &0u32.to_be_bytes());
    push_fld(&mut b, 11, TargetConeId::empty().0.as_bytes());
    let id = sha256(&b);
    (id, b)
}

fn build_deep_chain_for_limit_test(
    total_nodes: usize,
    ck: wrela_admit::kernel_id::CoreKernelId,
    limits: &GraphLimits,
) -> (SlabEvidenceStore, EvidenceId) {
    let mut store = SlabEvidenceStore::with_capacity(total_nodes * 340, total_nodes + 4);
    let sub = subj(
        "contract",
        SubjectKind::Contract,
        d("limit_chain:shared_sub"),
    );
    let cl = ClaimRecord {
        proposition_version: 1,
        kind: ClaimKind::Refinement,
        subjects: vec![sub.clone()],
        quantified_domain_digest: d("dom:lim"),
        observation_model_digest: d("obs:lim"),
        assumption_digests: vec![],
        conclusion_digest: d("conc:lim_shared"),
    };
    let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), limits));

    let mut prev: Option<EvidenceId> = None;
    for i in 0..total_nodes {
        let prems = prev
            .map(|peid| {
                vec![PremiseSlot {
                    slot_name: "p0".into(),
                    edge_kind: EdgeKind::Refinement,
                    evidence_id: peid,
                    expected_claim_kind: ClaimKind::Refinement,
                    expected_subject: sub.clone(),
                    expected_claim_id: Some(cid),
                }]
            })
            .unwrap_or_default();
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: 1,
            lean_export_digest: d_u64("lim_chain.lean", i as u64),
            proof_dependency_digests: vec![],
            premises: prems,
            prooflib_deps: vec![],
            tool_evidence: vec![],
            attestation: full_quorum(d_u64("lim_chain.tx", i as u64)),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: TargetConeId::empty(),
        };
        prev = Some(EvidenceId(
            store.put_object(&EvidenceObject::Evidence(ev), limits),
        ));
    }
    (store, prev.unwrap())
}

fn run_oversized_closure_rejections(basis: &TrustedBasis) -> JVal {
    let def_lim = GraphLimits::default();
    let ck = basis.core_kernel_id;
    let mut cases = Vec::new();

    // 1. max_record_bytes (+1) for BOTH default (262,144) and HARD_LIMITS (1,048,576)
    for (label, lim) in [
        ("max_record_bytes_default", def_lim),
        ("max_record_bytes_hard", HARD_LIMITS),
    ] {
        let mut store = SlabEvidenceStore::default();
        let (id, raw) = make_oversized_record_bytes(lim.max_record_bytes);
        store.insert_raw(id, &raw);
        let counting = CountingStore::new(&store);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, EvidenceId(id), &lim, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let expected_err = matches!(
            res,
            Err(EvidenceError::LimitExceeded(LimitKind::RecordBytes, c, a, _))
                if c == lim.max_record_bytes && a == lim.max_record_bytes + 1
        );
        cases.push(JVal::obj(vec![
            ("id", JVal::s(label)),
            ("limit_kind", JVal::s("RecordBytes")),
            ("configured_cap", JVal::u(lim.max_record_bytes)),
            ("attempted_value", JVal::u(lim.max_record_bytes + 1)),
            ("graph_total_nodes", JVal::u(1)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("bounded_work_max_loads", JVal::u(1)),
            ("bounded_work_ok", JVal::Bool(counting.load_calls() <= 1)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    // 2. max_nodes (+1): Build a 70,000-node wide-branching tree (depth <= 10 so max_depth does NOT fire first!)
    //    Test against default (max_nodes=8,192) AND HARD_LIMITS (max_nodes=65,536)!
    {
        let total_tree_nodes = 70_000usize;
        let mut store =
            SlabEvidenceStore::with_capacity(total_tree_nodes * 340, total_tree_nodes + 4);
        let sub = subj("contract", SubjectKind::Contract, d("lim_nodes:sub"));
        let cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::Refinement,
            subjects: vec![sub.clone()],
            quantified_domain_digest: d("dom:lim_nodes"),
            observation_model_digest: d("obs:lim_nodes"),
            assumption_digests: vec![],
            conclusion_digest: d("conc:lim_nodes"),
        };
        let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), &HARD_LIMITS));

        // Build a balanced 64-ary tree of 70,000 nodes (depth = 4 << max_depth!)
        // Wait: 1 + 64 + 4096 + 65,839 = 70,000 -> leaves at level 3 (65,839 leaves), grouped into <= 1030 parents?
        // With arity 64:
        // Level 0 (root): 1 node -> 64 children (Level 1)
        // Level 1: 64 nodes -> each has 16 children = 1,024 nodes (Level 2)
        // Level 2: 1,024 nodes -> each has 68 children = 69,632 leaves (Level 3)
        // Total = 1 + 64 + 1,024 + 69,632 = 70,721 nodes! Depth = 3, max fanout = 68 (<< 256)!
        let mk_ev_node =
            |store: &mut SlabEvidenceStore, idx: u64, kids: &[EvidenceId]| -> EvidenceId {
                let prems: Vec<PremiseSlot> = kids
                    .iter()
                    .enumerate()
                    .map(|(k, &kid)| PremiseSlot {
                        slot_name: format!("c_{k:03}"),
                        edge_kind: EdgeKind::Refinement,
                        evidence_id: kid,
                        expected_claim_kind: ClaimKind::Refinement,
                        expected_subject: sub.clone(),
                        expected_claim_id: Some(cid),
                    })
                    .collect();
                let ev = EvidenceRecord {
                    claim_id: cid,
                    rule_version: 1,
                    lean_export_digest: d_u64("lim_tree.lean", idx),
                    proof_dependency_digests: vec![],
                    premises: prems,
                    prooflib_deps: vec![],
                    tool_evidence: vec![],
                    attestation: full_quorum(d_u64("lim_tree.tx", idx)),
                    core_kernel_id: ck,
                    target_cone_modules: vec![],
                    target_cone_id: TargetConeId::empty(),
                };
                EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), &HARD_LIMITS))
            };

        let mut next_id = 0u64;
        let mut level2 = Vec::with_capacity(1024);
        for _ in 0..1024 {
            let mut leaves = Vec::with_capacity(68);
            for _ in 0..68 {
                leaves.push(mk_ev_node(&mut store, next_id, &[]));
                next_id += 1;
            }
            level2.push(mk_ev_node(&mut store, next_id, &leaves));
            next_id += 1;
        }
        let mut level1 = Vec::with_capacity(64);
        for chunk in level2.chunks(16) {
            level1.push(mk_ev_node(&mut store, next_id, chunk));
            next_id += 1;
        }
        let tree_root = mk_ev_node(&mut store, next_id, &level1);
        let actual_tree_nodes = (next_id + 1) as usize; // 70,721 nodes!

        for (label, lim) in [
            ("max_nodes_default", def_lim),
            ("max_nodes_hard", HARD_LIMITS),
        ] {
            let counting = CountingStore::new(&store);
            let t0 = Instant::now();
            let res = validate_evidence_node(&counting, tree_root, &lim, basis);
            let dt_us = t0.elapsed().as_micros() as u64;
            let expected_err = matches!(
                res,
                Err(EvidenceError::LimitExceeded(LimitKind::NodeCount, c, a, _))
                    if c == lim.max_nodes && a == lim.max_nodes + 1
            );
            // Total store loads = at most `max_nodes` evidence records + 1 shared claim = `max_nodes + 1`!
            let max_allowed_loads = lim.max_nodes + 1;
            let loads = counting.load_calls();
            cases.push(JVal::obj(vec![
                ("id", JVal::s(label)),
                ("limit_kind", JVal::s("NodeCount")),
                ("configured_cap", JVal::u(lim.max_nodes)),
                ("attempted_value", JVal::u(lim.max_nodes + 1)),
                ("graph_total_nodes", JVal::u(actual_tree_nodes)),
                ("store_load_calls", JVal::u(loads)),
                ("bounded_work_max_loads", JVal::u(max_allowed_loads)),
                ("bounded_work_ok", JVal::Bool(loads <= max_allowed_loads)),
                ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
                ("wall_us", JVal::U64(dt_us)),
            ]));
        }
    }

    // 3. max_depth (+1): default (4,096) on 17,000-node chain, HARD_LIMITS (16,384) on 17,000-node chain,
    //    AND asymmetric diamond cached-height depth overflow!
    {
        let (chain_store, chain_top) = build_deep_chain_for_limit_test(17_000, ck, &HARD_LIMITS);
        for (label, lim) in [
            ("max_depth_default", def_lim),
            ("max_depth_hard", HARD_LIMITS),
        ] {
            let counting = CountingStore::new(&chain_store);
            let t0 = Instant::now();
            let res = validate_evidence_node(&counting, chain_top, &lim, basis);
            let dt_us = t0.elapsed().as_micros() as u64;
            let expected_err = matches!(
                res,
                Err(EvidenceError::LimitExceeded(LimitKind::Depth, c, a, _))
                    if c == lim.max_depth && a == lim.max_depth + 1
            );
            // Depth 0..=max_depth loads `max_depth + 1` evidence records + 1 shared claim = `max_depth + 2`!
            let max_allowed_loads = lim.max_depth + 2;
            let loads = counting.load_calls();
            cases.push(JVal::obj(vec![
                ("id", JVal::s(label)),
                ("limit_kind", JVal::s("Depth")),
                ("configured_cap", JVal::u(lim.max_depth)),
                ("attempted_value", JVal::u(lim.max_depth + 1)),
                ("graph_total_nodes", JVal::u(17_000)),
                ("store_load_calls", JVal::u(loads)),
                ("bounded_work_max_loads", JVal::u(max_allowed_loads)),
                ("bounded_work_ok", JVal::Bool(loads <= max_allowed_loads)),
                ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
                ("wall_us", JVal::U64(dt_us)),
            ]));
        }

        // Asymmetric diamond cached subtree height overflow:
        // cap max_depth = 4; top -> short (visited first) -> shared_chain(len 3, height 2) [depth 3 <= 4],
        // and top -> long1 -> long2 -> shared_chain [depth 3 + height 2 = 5 > 4]!
        let tight_depth_lim = GraphLimits {
            max_depth: 4,
            ..def_lim
        };
        let mut dstore = SlabEvidenceStore::default();
        let sub = subj("contract", SubjectKind::Contract, d("asym:sub"));
        let cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::Refinement,
            subjects: vec![sub.clone()],
            quantified_domain_digest: d("dom:asym"),
            observation_model_digest: d("obs:asym"),
            assumption_digests: vec![],
            conclusion_digest: d("conc:asym"),
        };
        let cid = ClaimId(dstore.put_object(&EvidenceObject::Claim(cl), &def_lim));
        let mk =
            |st: &mut SlabEvidenceStore, tag: &str, prems: Vec<(&str, EvidenceId)>| -> EvidenceId {
                let ps = prems
                    .into_iter()
                    .map(|(nm, eid)| PremiseSlot {
                        slot_name: nm.into(),
                        edge_kind: EdgeKind::Refinement,
                        evidence_id: eid,
                        expected_claim_kind: ClaimKind::Refinement,
                        expected_subject: sub.clone(),
                        expected_claim_id: Some(cid),
                    })
                    .collect();
                let ev = EvidenceRecord {
                    claim_id: cid,
                    rule_version: 1,
                    lean_export_digest: d(&format!("asym:{tag}")),
                    proof_dependency_digests: vec![],
                    premises: ps,
                    prooflib_deps: vec![],
                    tool_evidence: vec![],
                    attestation: full_quorum(d(&format!("asym:tx:{tag}"))),
                    core_kernel_id: ck,
                    target_cone_modules: vec![],
                    target_cone_id: TargetConeId::empty(),
                };
                EvidenceId(st.put_object(&EvidenceObject::Evidence(ev), &def_lim))
            };
        let leaf = mk(&mut dstore, "leaf", vec![]);
        let s1 = mk(&mut dstore, "s1", vec![("p0", leaf)]);
        let shared_top = mk(&mut dstore, "shared_top", vec![("p0", s1)]); // height = 2
        let long2 = mk(&mut dstore, "long2", vec![("p0", shared_top)]);
        let long1 = mk(&mut dstore, "long1", vec![("p0", long2)]);
        // `p0_short` pops first (depth 1 -> shared_top at depth 1, total 3 <= 4, caches height=2),
        // then `p1_long` reaches shared_top at depth 3 -> 3 + 2 = 5 > 4!
        let top = mk(
            &mut dstore,
            "top",
            vec![("p0_short", shared_top), ("p1_long", long1)],
        );
        let counting = CountingStore::new(&dstore);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, top, &tight_depth_lim, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let expected_err = matches!(
            res,
            Err(EvidenceError::LimitExceeded(LimitKind::Depth, 4, 5, _))
        );
        cases.push(JVal::obj(vec![
            ("id", JVal::s("max_depth_asymmetric_diamond_cached_height")),
            ("limit_kind", JVal::s("Depth")),
            ("configured_cap", JVal::u(4)),
            ("attempted_value", JVal::u(5)),
            ("graph_total_nodes", JVal::u(6)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("bounded_work_max_loads", JVal::u(7)),
            ("bounded_work_ok", JVal::Bool(counting.load_calls() <= 7)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    // 4. max_fanout (+1) on validate_evidence_node (both default=256 and HARD_LIMITS=1024)
    for (label, lim) in [
        ("max_fanout_default", def_lim),
        ("max_fanout_hard", HARD_LIMITS),
    ] {
        let mut store = SlabEvidenceStore::default();
        let (id, raw) = craft_over_fanout_tlv((lim.max_fanout + 1) as u32, ck);
        store.insert_raw(id, &raw);
        let counting = CountingStore::new(&store);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, EvidenceId(id), &lim, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let expected_err = matches!(
            res,
            Err(EvidenceError::LimitExceeded(LimitKind::Fanout, c, a, _))
                if c == lim.max_fanout && a == lim.max_fanout + 1
        );
        cases.push(JVal::obj(vec![
            ("id", JVal::s(label)),
            ("limit_kind", JVal::s("Fanout")),
            ("configured_cap", JVal::u(lim.max_fanout)),
            ("attempted_value", JVal::u(lim.max_fanout + 1)),
            ("graph_total_nodes", JVal::u(lim.max_fanout + 2)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("bounded_work_max_loads", JVal::u(1)),
            ("bounded_work_ok", JVal::Bool(counting.load_calls() <= 1)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    // 4b. Cross-list fanout (+1): premises (128 <= 256) + prooflib_deps (129 <= 256) = 257 > 256.
    // Every individual vector passes single-vector decode, exercising combined cross-list fanout
    // enforcement alongside single-vector codec fanout rejection.
    {
        let mut store = SlabEvidenceStore::default();
        let sub = subj("contract", SubjectKind::Contract, d("xlist_fanout:sub"));
        let cl = ClaimRecord {
            proposition_version: 1,
            kind: ClaimKind::Refinement,
            subjects: vec![sub.clone()],
            quantified_domain_digest: d("dom:xlist_fanout"),
            observation_model_digest: d("obs:xlist_fanout"),
            assumption_digests: vec![],
            conclusion_digest: d("conc:xlist_fanout"),
        };
        let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), &HARD_LIMITS));
        let half = def_lim.max_fanout / 2;
        let rest = def_lim.max_fanout + 1 - half;
        let premises: Vec<PremiseSlot> = (0..half)
            .map(|k| PremiseSlot {
                slot_name: format!("p_{k:04}"),
                edge_kind: EdgeKind::Refinement,
                evidence_id: EvidenceId(d_u64("xlist_fanout:prem", k as u64)),
                expected_claim_kind: ClaimKind::Refinement,
                expected_subject: sub.clone(),
                expected_claim_id: Some(cid),
            })
            .collect();
        let prooflib_deps: Vec<ProoflibDepRef> = (0..rest)
            .map(|k| ProoflibDepRef {
                module_name: format!("Pl.Mod{k:04}"),
                module_digest: d_u64("xlist_fanout:plmod", k as u64),
                evidence_id: EvidenceId(d_u64("xlist_fanout:plev", k as u64)),
            })
            .collect();
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: 1,
            lean_export_digest: d("xlist_fanout:lean"),
            proof_dependency_digests: vec![],
            premises,
            prooflib_deps,
            tool_evidence: vec![],
            attestation: full_quorum(d("xlist_fanout:tx")),
            core_kernel_id: ck,
            target_cone_modules: vec![],
            target_cone_id: TargetConeId::empty(),
        };
        let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), &HARD_LIMITS));
        let counting = CountingStore::new(&store);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, eid, &def_lim, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let expected_err = matches!(
            res,
            Err(EvidenceError::LimitExceeded(LimitKind::Fanout, c, a, _))
                if c == def_lim.max_fanout && a == def_lim.max_fanout + 1
        );
        cases.push(JVal::obj(vec![
            ("id", JVal::s("max_fanout_cross_list_default")),
            ("limit_kind", JVal::s("Fanout")),
            ("configured_cap", JVal::u(def_lim.max_fanout)),
            ("attempted_value", JVal::u(def_lim.max_fanout + 1)),
            ("graph_total_nodes", JVal::u(def_lim.max_fanout + 2)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("bounded_work_max_loads", JVal::u(1)),
            ("bounded_work_ok", JVal::Bool(counting.load_calls() <= 1)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    // 5a. max_total_decoded_bytes (+1) at default cap (33,554,432 B = 32 MiB) using 1,100 valid ~32 KiB nodes
    {
        let mut store = SlabEvidenceStore::with_capacity(40 * 1024 * 1024, 2400);
        let pad = "x".repeat(3800);
        let mut prev: Option<(EvidenceId, ClaimId, wrela_admit::evidence::SubjectRef)> = None;
        let chain_len = 1_100usize;
        for i in 0..chain_len {
            let mut subs = Vec::with_capacity(8);
            for j in 0..8usize {
                subs.push(subj(
                    &format!("r{j}_{pad}"),
                    SubjectKind::Contract,
                    d_u64("lim_bytes.sub", (i * 8 + j) as u64),
                ));
            }
            subs.sort();
            let primary_sub = subs[0].clone();
            let cl = ClaimRecord {
                proposition_version: 1,
                kind: ClaimKind::Refinement,
                subjects: subs,
                quantified_domain_digest: d("dom:lim_bytes"),
                observation_model_digest: d("obs:lim_bytes"),
                assumption_digests: vec![],
                conclusion_digest: d_u64("lim_bytes.conc", i as u64),
            };
            let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), &def_lim));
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
                lean_export_digest: d_u64("lim_bytes.lean", i as u64),
                proof_dependency_digests: vec![],
                premises: prems,
                prooflib_deps: vec![],
                tool_evidence: vec![],
                attestation: full_quorum(d_u64("lim_bytes.tx", i as u64)),
                core_kernel_id: ck,
                target_cone_modules: vec![],
                target_cone_id: TargetConeId::empty(),
            };
            let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), &def_lim));
            prev = Some((eid, cid, primary_sub));
        }
        let top_eid = prev.unwrap().0;
        let counting = CountingStore::new(&store);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, top_eid, &def_lim, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let (expected_err, attempted_bytes) = match res {
            Err(EvidenceError::LimitExceeded(LimitKind::TotalDecodedBytes, c, a, _))
                if c == def_lim.max_total_decoded_bytes && a > c =>
            {
                (true, a)
            }
            _ => (false, 0),
        };
        let bytes_read = counting.total_bytes_read();
        let bounded_ok = bytes_read <= def_lim.max_total_decoded_bytes + def_lim.max_record_bytes
            && counting.load_calls() < chain_len * 2;
        cases.push(JVal::obj(vec![
            ("id", JVal::s("max_total_decoded_bytes_default")),
            ("limit_kind", JVal::s("TotalDecodedBytes")),
            ("configured_cap", JVal::u(def_lim.max_total_decoded_bytes)),
            ("attempted_value", JVal::u(attempted_bytes)),
            ("graph_total_nodes", JVal::u(chain_len)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("store_bytes_read", JVal::u(bytes_read)),
            ("bounded_work_max_loads", JVal::u(chain_len * 2 - 1)),
            ("bounded_work_ok", JVal::Bool(bounded_ok)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    // 5b. max_total_decoded_bytes (+1) at HARD_LIMITS cap (134,217,728 B = 128 MiB) using a
    //     160-node chain of valid ~968 KiB ClaimRecords under HARD_LIMITS (~155 MiB total),
    //     halting early around ~135 MiB with LimitKind::TotalDecodedBytes and bounded loads.
    {
        let chain_len = 160usize;
        let mut store = SlabEvidenceStore::with_capacity(165 * 1024 * 1024, chain_len * 2 + 8);
        let pad = "x".repeat(3990);
        let mut prev: Option<(EvidenceId, ClaimId, wrela_admit::evidence::SubjectRef)> = None;
        for i in 0..chain_len {
            let mut subs = Vec::with_capacity(240);
            for j in 0..240usize {
                subs.push(subj(
                    &format!("s{j:03}_{pad}"),
                    SubjectKind::Contract,
                    d_u64("lim_bytes_hard.sub", (i * 240 + j) as u64),
                ));
            }
            let primary_sub = subs[0].clone();
            let cl = ClaimRecord {
                proposition_version: 1,
                kind: ClaimKind::Refinement,
                subjects: subs,
                quantified_domain_digest: d("dom:lim_bytes_hard"),
                observation_model_digest: d("obs:lim_bytes_hard"),
                assumption_digests: vec![],
                conclusion_digest: d_u64("lim_bytes_hard.conc", i as u64),
            };
            let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), &HARD_LIMITS));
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
                lean_export_digest: d_u64("lim_bytes_hard.lean", i as u64),
                proof_dependency_digests: vec![],
                premises: prems,
                prooflib_deps: vec![],
                tool_evidence: vec![],
                attestation: full_quorum(d_u64("lim_bytes_hard.tx", i as u64)),
                core_kernel_id: ck,
                target_cone_modules: vec![],
                target_cone_id: TargetConeId::empty(),
            };
            let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), &HARD_LIMITS));
            prev = Some((eid, cid, primary_sub));
        }
        let top_eid = prev.unwrap().0;
        let counting = CountingStore::new(&store);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, top_eid, &HARD_LIMITS, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let (expected_err, attempted_bytes) = match res {
            Err(EvidenceError::LimitExceeded(LimitKind::TotalDecodedBytes, c, a, _))
                if c == HARD_LIMITS.max_total_decoded_bytes && a > c =>
            {
                (true, a)
            }
            _ => (false, 0),
        };
        let bytes_read = counting.total_bytes_read();
        let bounded_ok = bytes_read
            <= HARD_LIMITS.max_total_decoded_bytes + HARD_LIMITS.max_record_bytes
            && counting.load_calls() < chain_len * 2;
        cases.push(JVal::obj(vec![
            ("id", JVal::s("max_total_decoded_bytes_hard")),
            ("limit_kind", JVal::s("TotalDecodedBytes")),
            (
                "configured_cap",
                JVal::u(HARD_LIMITS.max_total_decoded_bytes),
            ),
            ("attempted_value", JVal::u(attempted_bytes)),
            ("graph_total_nodes", JVal::u(chain_len)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("store_bytes_read", JVal::u(bytes_read)),
            ("bounded_work_max_loads", JVal::u(chain_len * 2 - 1)),
            ("bounded_work_ok", JVal::Bool(bounded_ok)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    // 6. Attempt to weaken Tier 0A past HARD_LIMITS (e.g. max_nodes = 1,000,000) -> InvalidLimits with 0 loads!
    {
        let illegal_lim = GraphLimits {
            max_nodes: 1_000_000,
            ..HARD_LIMITS
        };
        let empty_store = SlabEvidenceStore::default();
        let counting = CountingStore::new(&empty_store);
        let t0 = Instant::now();
        let res = validate_evidence_node(&counting, EvidenceId(d("any")), &illegal_lim, basis);
        let dt_us = t0.elapsed().as_micros() as u64;
        let expected_err = matches!(res, Err(EvidenceError::InvalidLimits(_)));
        cases.push(JVal::obj(vec![
            (
                "id",
                JVal::s("hard_limits_bypass_attempt_1m_monolithic_closure"),
            ),
            ("limit_kind", JVal::s("InvalidLimits")),
            ("configured_cap", JVal::u(HARD_LIMITS.max_nodes)),
            ("attempted_value", JVal::u(1_000_000)),
            ("graph_total_nodes", JVal::u(1_000_000)),
            ("store_load_calls", JVal::u(counting.load_calls())),
            ("bounded_work_max_loads", JVal::u(0)),
            ("bounded_work_ok", JVal::Bool(counting.load_calls() == 0)),
            ("rejected_with_exact_limit_error", JVal::Bool(expected_err)),
            ("wall_us", JVal::U64(dt_us)),
        ]));
    }

    JVal::Arr(cases)
}

/// Live Mandatory Experiment 5: Exercise `AU-T1` non-register `WrelaTargets.Isa.DataflowWitness`.
pub fn run_dataflow_witness_exercise(
    repo_root: &Path,
    ident: &RepoIdentities,
) -> Result<JVal, String> {
    let limits = GraphLimits::default();
    let df_cone = compute_target_cone_identity(repo_root, &[MOD_DATAFLOW_WITNESS.to_string()])
        .map_err(|e| format!("compute_target_cone_identity(DataflowWitness): {e}"))?;

    let single_module_cone = df_cone.modules == vec![MOD_DATAFLOW_WITNESS.to_string()];
    let zero_rv64_target_deps = !df_cone
        .modules
        .iter()
        .any(|m| m.contains("Rv64") || m.contains("Wasm"));

    let mut store = SlabEvidenceStore::default();
    let mut basis = ident.build_trusted_basis();
    let exec_dig = sha256(DATAFLOW_AFFINE_FILTER_WINDOW_BYTES);
    let df_axes = vec![
        CostAxisBound {
            axis: "elem_ops".into(),
            lin_num: 3,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 0,
        },
        CostAxisBound {
            axis: "stage_evals".into(),
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 3,
        },
        CostAxisBound {
            axis: "wire_tokens".into(),
            lin_num: 3,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 0,
        },
    ];

    // Positive non-register DataflowWitness admission root
    let (df_root, _, _, _) = build_app_root(
        &mut store,
        &mut basis,
        &limits,
        9001,
        "combinational_dataflow_stream_v1",
        vec![MOD_DATAFLOW_WITNESS.into()],
        vec![],
        vec![],
        None,
        None,
        6,
        Some((
            exec_dig,
            DATAFLOW_AFFINE_FILTER_WINDOW_BYTES.len() as u64,
            "entry_tap_3",
            "wrela.cost.combinational_dataflow_3axis",
            df_axes,
        )),
    );

    // Co-resident RV64IM, Wasm, and WasmSimd roots in the same store
    let (rv64_root, _, _, _) = build_app_root(
        &mut store,
        &mut basis,
        &limits,
        9002,
        "rv64im",
        vec![],
        vec![],
        vec![],
        None,
        None,
        4,
        None,
    );
    let (wasm_root, _, _, _) = build_app_root(
        &mut store,
        &mut basis,
        &limits,
        9003,
        "wasm_int",
        vec![MOD_WASM.into(), MOD_WASM_TARGET.into()],
        vec![],
        vec![],
        None,
        None,
        4,
        None,
    );
    let (simd_root, _, _, _) = build_app_root(
        &mut store,
        &mut basis,
        &limits,
        9004,
        "wasm_simd128",
        vec![
            MOD_WASM.into(),
            MOD_WASM_SIMD.into(),
            MOD_WASM_SIMD_TARGET.into(),
        ],
        vec![],
        vec![],
        None,
        None,
        4,
        None,
    );

    let all_roots = vec![df_root, rv64_root, wasm_root, simd_root];
    let df_closure = validate_admission_root(&store, df_root, &limits, &basis)
        .map_err(|e| format!("DataflowWitness Tier 0A validation failed: {e}"))?;
    let all_valid = all_roots
        .iter()
        .all(|&r| validate_admission_root(&store, r, &limits, &basis).is_ok());

    let idx = ReverseEvidenceIndex::build(&store, &all_roots, &limits)
        .map_err(|e| format!("ReverseEvidenceIndex::build: {e}"))?;

    // Scoped invalidation A: rotate ONLY WrelaTargets.Isa.DataflowWitness
    let rot_df = basis_with_rotated_module(&basis, MOD_DATAFLOW_WITNESS, "exp5_df");
    let (oracle_df_inv, _) = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_df);
    let idx_df_inv = idx
        .invalidated_by(&InvalidationTrigger::TargetModuleChanged {
            module_name: MOD_DATAFLOW_WITNESS.into(),
        })
        .invalidated_roots;
    let only_df_invalidated =
        oracle_df_inv == BTreeSet::from([df_root]) && idx_df_inv == oracle_df_inv;

    // Scoped invalidation B: rotate ONLY WrelaTargets.Isa.WasmSimd -> DataflowWitness stays untouched!
    let rot_simd = basis_with_rotated_module(&basis, MOD_WASM_SIMD, "exp5_simd");
    let (oracle_simd_inv, _) = oracle_invalidated_roots(&store, &all_roots, &limits, &rot_simd);
    let idx_simd_inv = idx
        .invalidated_by(&InvalidationTrigger::TargetModuleChanged {
            module_name: MOD_WASM_SIMD.into(),
        })
        .invalidated_roots;
    let df_untouched_by_simd = !oracle_simd_inv.contains(&df_root)
        && oracle_simd_inv == BTreeSet::from([simd_root])
        && idx_simd_inv == oracle_simd_inv;

    // Negative check: DataflowWitness evidence smuggled under an empty-cone AdmissionRoot -> UndeclaredTargetModule
    let (bad_df_root_rejected, bad_df_diag) = {
        let raw_df = store.load_object(df_root.0).unwrap().unwrap();
        let EvidenceObject::AdmissionRoot(mut rec) =
            wrela_admit::evidence::decode_object(&raw_df, &limits).unwrap()
        else {
            unreachable!();
        };
        rec.target_cone_modules = vec![];
        rec.target_cone_id = TargetConeId::empty();
        let bad_id =
            AdmissionRootId(store.put_object(&EvidenceObject::AdmissionRoot(rec), &limits));
        match validate_admission_root(&store, bad_id, &limits, &basis) {
            Err(EvidenceError::UndeclaredTargetModule(_, m)) if m == MOD_DATAFLOW_WITNESS => {
                (true, format!("UndeclaredTargetModule({m})"))
            }
            other => (false, format!("{other:?}")),
        }
    };

    // Confirm generic evidence records needed zero register/PC/RV64 fields to bind DataflowWitness.
    let df_closure_cone_exact = df_closure.target_cone_modules
        == BTreeSet::from([MOD_DATAFLOW_WITNESS.to_string()])
        && df_closure.target_cone_ids == BTreeSet::from([df_cone.target_cone_id]);

    Ok(JVal::obj(vec![
        ("module", JVal::s(MOD_DATAFLOW_WITNESS)),
        ("target_cone_id", JVal::s(df_cone.target_cone_id.to_hex())),
        ("cone_file_count", JVal::u(df_cone.files.len())),
        (
            "cone_modules",
            JVal::Arr(df_cone.modules.iter().map(JVal::s).collect()),
        ),
        (
            "single_module_cone_no_transitive_targets",
            JVal::Bool(single_module_cone),
        ),
        (
            "zero_rv64_or_wasm_target_deps",
            JVal::Bool(zero_rv64_target_deps),
        ),
        (
            "program_bytes_len",
            JVal::u(DATAFLOW_AFFINE_FILTER_WINDOW_BYTES.len()),
        ),
        ("program_sha256", JVal::s(exec_dig.to_hex())),
        (
            "cost_model",
            JVal::s("wrela.cost.combinational_dataflow_3axis"),
        ),
        ("all_coresident_roots_valid", JVal::Bool(all_valid)),
        (
            "closure_evidence_nodes_visited",
            JVal::u(df_closure.metrics.evidence_nodes_visited),
        ),
        (
            "closure_cone_binding_exact",
            JVal::Bool(df_closure_cone_exact),
        ),
        (
            "scoped_df_rotation_invalidates_only_df",
            JVal::Bool(only_df_invalidated),
        ),
        (
            "scoped_df_fn",
            JVal::u(oracle_df_inv.difference(&idx_df_inv).count()),
        ),
        (
            "scoped_df_fp",
            JVal::u(idx_df_inv.difference(&oracle_df_inv).count()),
        ),
        (
            "scoped_simd_rotation_leaves_df_untouched",
            JVal::Bool(df_untouched_by_simd),
        ),
        (
            "scoped_simd_fn",
            JVal::u(oracle_simd_inv.difference(&idx_simd_inv).count()),
        ),
        (
            "scoped_simd_fp",
            JVal::u(idx_simd_inv.difference(&oracle_simd_inv).count()),
        ),
        (
            "undeclared_df_module_rejected",
            JVal::Bool(bad_df_root_rejected),
        ),
        ("undeclared_df_diagnostic", JVal::s(bad_df_diag)),
    ]))
}

/// Fast self-test verifying real compiled Tier 0A validator & Tier 2A reverse index invariants.
pub fn run_driver_selftest(repo_root: &Path, ident: &RepoIdentities) -> Result<JVal, String> {
    let limits = GraphLimits::default();
    let basis = ident.build_trusted_basis();
    let ck = basis.core_kernel_id;

    // 1. Live kernel-id + DataflowWitness cone non-empty
    let df_cone = compute_target_cone_identity(repo_root, &[MOD_DATAFLOW_WITNESS.to_string()])
        .map_err(|e| format!("df_cone: {e}"))?;
    let cone_ok = !df_cone.target_cone_id.is_empty()
        && df_cone.modules == vec![MOD_DATAFLOW_WITNESS.to_string()];

    // 2. Oversized +1 record rejected on 1 load
    let mut s = SlabEvidenceStore::default();
    let (oid, oraw) = make_oversized_record_bytes(limits.max_record_bytes);
    s.insert_raw(oid, &oraw);
    let cs = CountingStore::new(&s);
    let over_ok = matches!(
        validate_evidence_node(&cs, EvidenceId(oid), &limits, &basis),
        Err(EvidenceError::LimitExceeded(LimitKind::RecordBytes, c, a, _))
            if c == limits.max_record_bytes && a == limits.max_record_bytes + 1
    ) && cs.load_calls() == 1;

    // 3. InvalidLimits (> HARD_LIMITS) rejected with 0 loads
    let bad_lim = GraphLimits {
        max_nodes: HARD_LIMITS.max_nodes + 1,
        ..HARD_LIMITS
    };
    let cs2 = CountingStore::new(&s);
    let lim_ok = matches!(
        validate_evidence_node(&cs2, EvidenceId(oid), &bad_lim, &basis),
        Err(EvidenceError::InvalidLimits(_))
    ) && cs2.load_calls() == 0;

    // 4. Over-fanout crafted TLV rejected on 1 load
    let (fid, fraw) = craft_over_fanout_tlv((limits.max_fanout + 1) as u32, ck);
    s.insert_raw(fid, &fraw);
    let cs3 = CountingStore::new(&s);
    let fan_ok = matches!(
        validate_evidence_node(&cs3, EvidenceId(fid), &limits, &basis),
        Err(EvidenceError::LimitExceeded(LimitKind::Fanout, c, a, _))
            if c == limits.max_fanout && a == limits.max_fanout + 1
    ) && cs3.load_calls() == 1;

    // 5. Corrupted Tier 2A index cannot alter Tier 0A authoritative verdicts
    let mut st5 = SlabEvidenceStore::default();
    let mut b5 = ident.build_trusted_basis();
    let (r_df, _, _, _) = build_app_root(
        &mut st5,
        &mut b5,
        &limits,
        777,
        "st_df",
        vec![MOD_DATAFLOW_WITNESS.into()],
        vec![],
        vec![],
        None,
        None,
        2,
        None,
    );
    let (r_rv, _, _, _) = build_app_root(
        &mut st5,
        &mut b5,
        &limits,
        778,
        "st_rv",
        vec![],
        vec![],
        vec![],
        None,
        None,
        2,
        None,
    );
    let roots5 = vec![r_df, r_rv];
    let mut idx5 = ReverseEvidenceIndex::build(&st5, &roots5, &limits).unwrap();
    idx5.corrupt_hide_target_module(MOD_DATAFLOW_WITNESS);
    let rot5 = basis_with_rotated_module(&b5, MOD_DATAFLOW_WITNESS, "st5");
    let v_none = validate_roots_authoritatively(&st5, &roots5, &limits, &rot5, None);
    let v_corrupt = validate_roots_authoritatively(&st5, &roots5, &limits, &rot5, Some(&idx5));
    let corrupt_ok = v_none == v_corrupt && v_none[&r_df].is_err() && v_none[&r_rv].is_ok();

    let all_ok = cone_ok && over_ok && lim_ok && fan_ok && corrupt_ok;
    Ok(JVal::obj(vec![
        ("ok", JVal::Bool(all_ok)),
        ("dataflow_cone_live_ok", JVal::Bool(cone_ok)),
        ("oversized_record_rejected_bounded", JVal::Bool(over_ok)),
        ("hard_limits_bypass_rejected_zero_loads", JVal::Bool(lim_ok)),
        ("over_fanout_rejected_bounded", JVal::Bool(fan_ok)),
        (
            "corrupted_index_zero_verdict_divergence",
            JVal::Bool(corrupt_ok),
        ),
    ]))
}
