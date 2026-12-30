//! Reusable canonical evidence-graph construction and real repository `TrustedBasis` helpers.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use wrela_admit::evidence::{
    AdmissionRootId, AdmissionRootRecord, AuthenticatedConeManifest, CANONICAL_KERNEL_IDS, ClaimId,
    ClaimKind, ClaimRecord, ContractId, ContractRecord, CostAxisBound, EdgeKind, EvidenceId,
    EvidenceObject, EvidenceRecord, GoalBinding, GoalSlot, GraphLimits, KernelAttestation,
    MemoryMode, PlanKind, PremiseSlot, ProoflibDepRef, RealizationId, RealizationRecord,
    SUPPORTED_PROPOSITION_VERSION, SUPPORTED_RULE_VERSION, StructuralPlan, SubjectKind, SubjectRef,
    ToolEvidenceRef, ToolKind, TrustedBasis,
};
use wrela_admit::kernel_id::{
    CoreKernelId, RuntimeId, TargetConeId, compute_core_kernel_identity, compute_runtime_identity,
    compute_target_cone_identity,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

use crate::store::SlabEvidenceStore;

pub const HMAC_KEY: &[u8] = b"wrela-au-p7-foundation-scale-hmac-key-v1";
pub const MOD_WASM: &str = "WrelaTargets.Isa.Wasm";
pub const MOD_WASM_TARGET: &str = "WrelaTargets.Isa.WasmTarget";
pub const MOD_WASM_SIMD: &str = "WrelaTargets.Isa.WasmSimd";
pub const MOD_WASM_SIMD_TARGET: &str = "WrelaTargets.Isa.WasmSimdTarget";
pub const MOD_DATAFLOW_WITNESS: &str = "WrelaTargets.Isa.DataflowWitness";
pub const MOD_CLOCK_MONITOR: &str = "WrelaTargets.Domains.ClockMonitor";
pub const MOD_VIRTIO_BLK: &str = "WrelaTargets.Devices.VirtioBlk";

/// Canonical `"WDF1"` binary image of `WrelaTargets.Isa.DataflowWitness.affineFilterWindowDag`:
/// `affine(2, 1) -> filterGe(5) -> windowSum2`, `entryTap = 3`, `maxStreamLen = 32`.
pub const DATAFLOW_AFFINE_FILTER_WINDOW_BYTES: &[u8] = &[
    0x57, 0x44, 0x46, 0x31, // magic "WDF1"
    0x03, // stages.length = 3
    0x03, // entryTap = 3
    0x20, // maxStreamLen = 32
    0x01, 0x02, 0x01, // StreamOp.affine 2 1
    0x03, 0x05, // StreamOp.filterGe 5
    0x04, // StreamOp.windowSum2
];

pub fn d(tag: &str) -> Digest {
    sha256(tag.as_bytes())
}

pub fn d_u64(domain: &str, idx: u64) -> Digest {
    let mut h = Hasher::new();
    h.update_domain(domain);
    h.update(&idx.to_le_bytes());
    h.finalize()
}

pub fn subj(role: &str, kind: SubjectKind, digest: Digest) -> SubjectRef {
    SubjectRef {
        role: role.into(),
        kind,
        digest,
    }
}

pub fn canon_subjects(mut xs: Vec<SubjectRef>) -> Vec<SubjectRef> {
    xs.sort();
    xs.dedup();
    xs
}

pub fn full_quorum(tag_digest: Digest) -> KernelAttestation {
    KernelAttestation {
        kernels_ok: 6,
        kernels_total: 6,
        kernel_ids: CANONICAL_KERNEL_IDS.iter().map(|s| (*s).into()).collect(),
        sandboxed: true,
        transcript_digest: tag_digest,
    }
}

pub fn serial_plan(own_tag: &str) -> StructuralPlan {
    StructuralPlan {
        kind: PlanKind::Serial,
        memory_mode: MemoryMode::Private,
        worker_min: 1,
        worker_max: 1,
        components: vec![],
        ownership_contract_digest: d(own_tag),
        region_contract: None,
    }
}

/// Real repository identities computed via Tier 0A `wrela_admit::kernel_id`.
#[derive(Debug, Clone)]
pub struct RepoIdentities {
    pub core_kernel_id: CoreKernelId,
    pub core_kernel_file_count: usize,
    pub runtime_id: RuntimeId,
    pub runtime_file_count: usize,
    pub cones: BTreeMap<Vec<String>, TargetConeId>,
}

impl RepoIdentities {
    pub fn compute_live(repo_root: &Path) -> Result<Self, String> {
        let ck = compute_core_kernel_identity(repo_root)
            .map_err(|e| format!("compute_core_kernel_identity: {e}"))?;
        let rt = compute_runtime_identity(repo_root)
            .map_err(|e| format!("compute_runtime_identity: {e}"))?;
        let mut cones = BTreeMap::new();
        cones.insert(vec![], TargetConeId::empty());

        let cone_specs: &[&[&str]] = &[
            &[MOD_WASM],
            &[MOD_WASM_TARGET],
            &[MOD_WASM, MOD_WASM_TARGET],
            &[MOD_WASM_SIMD],
            &[MOD_WASM_SIMD_TARGET],
            &[MOD_WASM, MOD_WASM_SIMD, MOD_WASM_SIMD_TARGET],
            &[MOD_DATAFLOW_WITNESS],
            &[MOD_CLOCK_MONITOR],
            &[MOD_VIRTIO_BLK],
            &[MOD_VIRTIO_BLK, MOD_CLOCK_MONITOR],
            &[MOD_WASM, MOD_WASM_TARGET, MOD_CLOCK_MONITOR],
            &[
                MOD_WASM,
                MOD_WASM_SIMD,
                MOD_WASM_SIMD_TARGET,
                MOD_CLOCK_MONITOR,
            ],
            &[MOD_DATAFLOW_WITNESS, MOD_CLOCK_MONITOR],
        ];
        for spec in cone_specs {
            let roots: Vec<String> = spec.iter().map(|s| (*s).to_string()).collect();
            let tc = compute_target_cone_identity(repo_root, &roots)
                .map_err(|e| format!("compute_target_cone_identity({roots:?}): {e}"))?;
            cones.insert(tc.modules, tc.target_cone_id);
        }
        Ok(Self {
            core_kernel_id: ck.core_kernel_id,
            core_kernel_file_count: ck.files.len(),
            runtime_id: rt.runtime_id,
            runtime_file_count: rt.files.len(),
            cones,
        })
    }

    pub fn build_trusted_basis(&self) -> TrustedBasis {
        let mut basis = TrustedBasis {
            core_kernel_id: self.core_kernel_id,
            runtime_id: Some(self.runtime_id),
            hmac_key: HMAC_KEY.to_vec(),
            target_cones: BTreeMap::new(),
            pinned_snapshots: BTreeMap::from([("defaults".into(), d("wrela.defaults.v1"))]),
        };
        for (mods, &cid) in &self.cones {
            let manifest = sign_cone_manifest(self.core_kernel_id, mods, cid, "live", HMAC_KEY);
            basis.target_cones.insert(mods.clone(), manifest);
        }
        basis
    }
}

pub fn sign_cone_manifest(
    ck: CoreKernelId,
    mods: &[String],
    cid: TargetConeId,
    epoch_tag: &str,
    key: &[u8],
) -> AuthenticatedConeManifest {
    let mut oleans = BTreeMap::new();
    oleans.insert(
        "WrelaCore".into(),
        d(&format!("olean:WrelaCore:{epoch_tag}")),
    );
    for m in mods {
        oleans.insert(m.clone(), d(&format!("olean:{m}:{epoch_tag}")));
    }
    AuthenticatedConeManifest::sign(ck, mods.to_vec(), cid, oleans, key)
}

/// Ensure a sorted module cone exists in `basis`, returning its `(sorted_mods, TargetConeId)`.
pub fn ensure_cone(basis: &mut TrustedBasis, mut mods: Vec<String>) -> (Vec<String>, TargetConeId) {
    mods.sort();
    mods.dedup();
    if let Some(existing) = basis.target_cones.get(&mods) {
        return (mods, existing.target_cone_id);
    }
    let cid = if mods.is_empty() {
        TargetConeId::empty()
    } else {
        TargetConeId(d(&format!("cone:derived:{}", mods.join(","))))
    };
    let man = sign_cone_manifest(basis.core_kernel_id, &mods, cid, "derived", &basis.hmac_key);
    basis.target_cones.insert(mods.clone(), man);
    (mods, cid)
}

/// Clone `basis` and rotate EVERY target cone containing `module_name` (re-signing manifests).
/// Disjoint cones remain untouched.
pub fn basis_with_rotated_module(
    base: &TrustedBasis,
    module_name: &str,
    tag: &str,
) -> TrustedBasis {
    let mut mutated = base.clone();
    for (mods, manifest) in mutated.target_cones.iter_mut() {
        if mods.iter().any(|m| m == module_name) {
            let new_cid = TargetConeId(d(&format!(
                "rotated_cone:{module_name}:{tag}:{}",
                mods.join(",")
            )));
            *manifest = sign_cone_manifest(
                base.core_kernel_id,
                mods,
                new_cid,
                &format!("rot:{module_name}:{tag}"),
                &base.hmac_key,
            );
        }
    }
    mutated
}

/// Clone `basis` and bump `core_kernel_id` globally, re-signing all cone manifests for `new_ck`.
pub fn basis_with_bumped_core_kernel(
    base: &TrustedBasis,
    tag: &str,
) -> (TrustedBasis, CoreKernelId) {
    let new_ck = CoreKernelId(d(&format!("bumped_core_kernel_id:{tag}")));
    let mut mutated = base.clone();
    mutated.core_kernel_id = new_ck;
    for (mods, manifest) in mutated.target_cones.iter_mut() {
        *manifest = sign_cone_manifest(
            new_ck,
            mods,
            manifest.target_cone_id,
            &format!("ck:{tag}"),
            &base.hmac_key,
        );
    }
    (mutated, new_ck)
}

/// Shared library, tool, and supplier fixtures reused across corpus roots.
#[derive(Debug, Clone)]
pub struct SharedFixtures {
    pub pl_core_name: String,
    pub pl_core_digest: Digest,
    pub pl_core_ev: EvidenceId,
    pub pl_simd_name: String,
    pub pl_simd_digest: Digest,
    pub pl_simd_ev: EvidenceId,
    pub pl_simd_mods: Vec<String>,
    pub pl_clock_name: String,
    pub pl_clock_digest: Digest,
    pub pl_clock_ev: EvidenceId,
    pub pl_clock_mods: Vec<String>,
    pub pl_dataflow_name: String,
    pub pl_dataflow_digest: Digest,
    pub pl_dataflow_ev: EvidenceId,
    pub pl_dataflow_mods: Vec<String>,
    pub tool_k1_digest: Digest,
    pub tool_k1_ev: EvidenceId,
    pub tool_c_digest: Digest,
    pub tool_c_ev: EvidenceId,
    pub tool_elab_digest: Digest,
    pub tool_elab_ev: EvidenceId,
    pub supplier_journal_ev: EvidenceId,
    pub supplier_journal_claim: ClaimId,
    pub supplier_journal_sub: SubjectRef,
    pub supplier_journal_mods: Vec<String>,
    pub supplier_mem_ev: EvidenceId,
    pub supplier_mem_claim: ClaimId,
    pub supplier_mem_sub: SubjectRef,
    pub shared_evidence_count: usize,
}

pub fn build_shared_fixtures(
    store: &mut SlabEvidenceStore,
    basis: &mut TrustedBasis,
    limits: &GraphLimits,
) -> SharedFixtures {
    let ck = basis.core_kernel_id;
    let mut ev_count = 0usize;

    let mut mk_prooflib = |name: &str,
                           mods_in: Vec<String>,
                           sub_deps: Vec<ProoflibDepRef>,
                           store: &mut SlabEvidenceStore,
                           basis: &mut TrustedBasis|
     -> (String, Digest, EvidenceId, Vec<String>) {
        let (mods, cid) = ensure_cone(basis, mods_in);
        let mod_dig = d(&format!("prooflib_module:{name}"));
        let cl = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::Composition,
            subjects: vec![subj("prooflib", SubjectKind::ProoflibModule, mod_dig)],
            quantified_domain_digest: d("dom:prooflib"),
            observation_model_digest: d("obs:prooflib"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("conc:prooflib:{name}")),
        };
        let cl_id = ClaimId(store.put_object(&EvidenceObject::Claim(cl), limits));
        let ev = EvidenceRecord {
            claim_id: cl_id,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:prooflib:{name}")),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: sub_deps,
            tool_evidence: vec![],
            attestation: full_quorum(d(&format!("tx:prooflib:{name}"))),
            core_kernel_id: ck,
            target_cone_modules: mods.clone(),
            target_cone_id: cid,
        };
        let ev_id = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), limits));
        ev_count += 1;
        (name.to_string(), mod_dig, ev_id, mods)
    };

    let (pl_core_name, pl_core_digest, pl_core_ev, _) =
        mk_prooflib("Prooflib.CoreArith", vec![], vec![], store, basis);

    let (pl_simd_name, pl_simd_digest, pl_simd_ev, pl_simd_mods) = mk_prooflib(
        "Prooflib.SimdVec",
        vec![
            MOD_WASM.into(),
            MOD_WASM_SIMD.into(),
            MOD_WASM_SIMD_TARGET.into(),
        ],
        vec![ProoflibDepRef {
            module_name: pl_core_name.clone(),
            module_digest: pl_core_digest,
            evidence_id: pl_core_ev,
        }],
        store,
        basis,
    );

    let (pl_clock_name, pl_clock_digest, pl_clock_ev, pl_clock_mods) = mk_prooflib(
        "Prooflib.ClockLaw",
        vec![MOD_CLOCK_MONITOR.into()],
        vec![],
        store,
        basis,
    );

    let (pl_dataflow_name, pl_dataflow_digest, pl_dataflow_ev, pl_dataflow_mods) = mk_prooflib(
        "Prooflib.DataflowStream",
        vec![MOD_DATAFLOW_WITNESS.into()],
        vec![],
        store,
        basis,
    );

    // Multi-generation tool chain: CheckerK1 (gen0) <- CompilerC (gen1) <- Elaborator (gen2)
    let (empty_mods, empty_cid) = ensure_cone(basis, vec![]);
    let mut mk_tool = |label: &str,
                       parent: Option<(ToolKind, Digest, EvidenceId)>,
                       store: &mut SlabEvidenceStore|
     -> (Digest, EvidenceId) {
        let dig = d(&format!("tool_bin:{label}"));
        let cl = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::ToolSoundness,
            subjects: vec![subj("tool", SubjectKind::ToolArtifact, dig)],
            quantified_domain_digest: d("dom:tool"),
            observation_model_digest: d("obs:tool"),
            assumption_digests: vec![],
            conclusion_digest: d(&format!("conc:tool:{label}")),
        };
        let cl_id = ClaimId(store.put_object(&EvidenceObject::Claim(cl), limits));
        let tool_ev_refs = parent
            .map(|(tk, pd, pev)| {
                vec![ToolEvidenceRef {
                    tool_kind: tk,
                    tool_artifact_digest: pd,
                    evidence_id: pev,
                }]
            })
            .unwrap_or_default();
        let ev = EvidenceRecord {
            claim_id: cl_id,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d(&format!("lean:tool:{label}")),
            proof_dependency_digests: vec![],
            premises: vec![],
            prooflib_deps: vec![],
            tool_evidence: tool_ev_refs,
            attestation: full_quorum(d(&format!("tx:tool:{label}"))),
            core_kernel_id: ck,
            target_cone_modules: empty_mods.clone(),
            target_cone_id: empty_cid,
        };
        let ev_id = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), limits));
        ev_count += 1;
        (dig, ev_id)
    };

    let (tool_k1_digest, tool_k1_ev) = mk_tool("k1_gen0", None, store);
    let (tool_c_digest, tool_c_ev) = mk_tool(
        "compiler_c_gen1",
        Some((ToolKind::CheckerK1, tool_k1_digest, tool_k1_ev)),
        store,
    );
    let (tool_elab_digest, tool_elab_ev) = mk_tool(
        "elaborator_gen2",
        Some((ToolKind::CompilerC, tool_c_digest, tool_c_ev)),
        store,
    );

    // Supplier chain: JournalFlush (VirtioBlk device cone) and independent MemOnly (empty cone).
    let (sup_j_mods, sup_j_cid) = ensure_cone(basis, vec![MOD_VIRTIO_BLK.into()]);
    let sup_j_sub = subj(
        "supplier",
        SubjectKind::TargetDescriptor,
        d("supplier:journal_flush_v1"),
    );
    let sup_j_cl = ClaimRecord {
        proposition_version: SUPPORTED_PROPOSITION_VERSION,
        kind: ClaimKind::SupplierDischarge,
        subjects: vec![sup_j_sub.clone()],
        quantified_domain_digest: d("dom:supplier_journal"),
        observation_model_digest: d("obs:supplier_journal"),
        assumption_digests: vec![d("residual:storage_honors_flush")],
        conclusion_digest: d("conc:supplier:journal_flush"),
    };
    let sup_j_cid_cl = ClaimId(store.put_object(&EvidenceObject::Claim(sup_j_cl), limits));
    let sup_j_ev_rec = EvidenceRecord {
        claim_id: sup_j_cid_cl,
        rule_version: SUPPORTED_RULE_VERSION,
        lean_export_digest: d("lean:supplier:journal_flush"),
        proof_dependency_digests: vec![],
        premises: vec![],
        prooflib_deps: vec![],
        tool_evidence: vec![],
        attestation: full_quorum(d("tx:supplier:journal_flush")),
        core_kernel_id: ck,
        target_cone_modules: sup_j_mods.clone(),
        target_cone_id: sup_j_cid,
    };
    let supplier_journal_ev =
        EvidenceId(store.put_object(&EvidenceObject::Evidence(sup_j_ev_rec), limits));
    ev_count += 1;

    let sup_m_sub = subj(
        "supplier",
        SubjectKind::TargetDescriptor,
        d("supplier:mem_only_v1"),
    );
    let sup_m_cl = ClaimRecord {
        proposition_version: SUPPORTED_PROPOSITION_VERSION,
        kind: ClaimKind::SupplierDischarge,
        subjects: vec![sup_m_sub.clone()],
        quantified_domain_digest: d("dom:supplier_mem"),
        observation_model_digest: d("obs:supplier_mem"),
        assumption_digests: vec![],
        conclusion_digest: d("conc:supplier:mem_only"),
    };
    let sup_m_cid_cl = ClaimId(store.put_object(&EvidenceObject::Claim(sup_m_cl), limits));
    let sup_m_ev_rec = EvidenceRecord {
        claim_id: sup_m_cid_cl,
        rule_version: SUPPORTED_RULE_VERSION,
        lean_export_digest: d("lean:supplier:mem_only"),
        proof_dependency_digests: vec![],
        premises: vec![],
        prooflib_deps: vec![],
        tool_evidence: vec![],
        attestation: full_quorum(d("tx:supplier:mem_only")),
        core_kernel_id: ck,
        target_cone_modules: empty_mods,
        target_cone_id: empty_cid,
    };
    let supplier_mem_ev =
        EvidenceId(store.put_object(&EvidenceObject::Evidence(sup_m_ev_rec), limits));
    ev_count += 1;

    SharedFixtures {
        pl_core_name,
        pl_core_digest,
        pl_core_ev,
        pl_simd_name,
        pl_simd_digest,
        pl_simd_ev,
        pl_simd_mods,
        pl_clock_name,
        pl_clock_digest,
        pl_clock_ev,
        pl_clock_mods,
        pl_dataflow_name,
        pl_dataflow_digest,
        pl_dataflow_ev,
        pl_dataflow_mods,
        tool_k1_digest,
        tool_k1_ev,
        tool_c_digest,
        tool_c_ev,
        tool_elab_digest,
        tool_elab_ev,
        supplier_journal_ev,
        supplier_journal_claim: sup_j_cid_cl,
        supplier_journal_sub: sup_j_sub,
        supplier_journal_mods: sup_j_mods,
        supplier_mem_ev,
        supplier_mem_claim: sup_m_cid_cl,
        supplier_mem_sub: sup_m_sub,
        shared_evidence_count: ev_count,
    }
}

/// Build a bounded `AdmissionRoot` whose `Refinement` goal contains an internal DAG
/// of `extra_internal_nodes` evidence nodes (diamond + chain steps) so each root contributes
/// `base_goals + extra_internal_nodes` unique evidence nodes.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn build_app_root(
    store: &mut SlabEvidenceStore,
    basis: &mut TrustedBasis,
    limits: &GraphLimits,
    root_idx: u64,
    family_tag: &str,
    node_mods_in: Vec<String>,
    prooflibs: Vec<(ProoflibDepRef, Vec<String>)>,
    tools: Vec<ToolEvidenceRef>,
    supplier: Option<(EvidenceId, ClaimId, SubjectRef, Vec<String>)>,
    reuse_contract_real: Option<(ContractId, RealizationId, Digest, Digest, Digest)>,
    extra_internal_nodes: usize,
    custom_exec: Option<(Digest, u64, &str, &str, Vec<CostAxisBound>)>,
) -> (AdmissionRootId, ContractId, RealizationId, usize) {
    let ck = basis.core_kernel_id;
    let defaults = *basis
        .pinned_snapshots
        .entry("defaults".into())
        .or_insert_with(|| d("wrela.defaults.v1"));
    let (node_mods, node_cid) = ensure_cone(basis, node_mods_in);

    let mut all_mods: BTreeSet<String> = node_mods.iter().cloned().collect();
    let mut pl_refs = Vec::with_capacity(prooflibs.len());
    for (p, pmods) in prooflibs {
        all_mods.extend(pmods);
        pl_refs.push(p);
    }
    pl_refs.sort_by(|a, b| a.module_name.cmp(&b.module_name));

    let mut tool_refs = tools;
    tool_refs.sort_by_key(|t| t.tool_artifact_digest);

    if let Some((_, _, _, ref smods)) = supplier {
        all_mods.extend(smods.iter().cloned());
    }
    let (root_mods, root_cid) = ensure_cone(basis, all_mods.into_iter().collect());

    let (contract_id, real_id, target_desc, plan_dig, src_dig) =
        if let Some((cid, rid, td, pd, sd)) = reuse_contract_real {
            (cid, rid, td, pd, sd)
        } else {
            let contract = ContractRecord {
                behavior_id: BehaviorId(d_u64("p7.beh", root_idx)),
                canonical_behavior_digest: d_u64("p7.cbeh", root_idx),
                canonical_behavior_len: 256,
                defaults_digest: defaults,
                imported_semantic_closure: vec![d("std.core")],
                environment_semantics_digest: d_u64("p7.env", root_idx),
                interaction_semantics_digest: d_u64("p7.int", root_idx),
                release_semantics_digest: d_u64("p7.rel", root_idx),
            };
            let cid = ContractId(store.put_object(&EvidenceObject::Contract(contract), limits));
            let td = d(&format!("tdesc:{family_tag}"));
            let plan = serial_plan("own:serial");
            let (exec_dig, exec_len, entry_sym) = if let Some((ed, el, sym, _, _)) = &custom_exec {
                (*ed, *el, (*sym).to_string())
            } else {
                (
                    d_u64("p7.bin", root_idx),
                    2048,
                    format!("entry_{family_tag}_{root_idx}"),
                )
            };
            let real = RealizationRecord {
                executable_digest: exec_dig,
                executable_len: exec_len,
                target_descriptor_digest: td,
                entry_symbol: entry_sym,
                entry_offset: 0,
                external_schema_digest: d("ext:v1"),
                state_schema_digest: d("state:v1"),
                structural_plan: plan,
            };
            let pd = real.structural_plan_digest(limits).unwrap();
            let rid = RealizationId(store.put_object(&EvidenceObject::Realization(real), limits));
            let sd = d_u64("p7.src", root_idx);
            (cid, rid, td, pd, sd)
        };

    let deploy_id = DeployId(d_u64("p7.dep", root_idx));
    let mut created_ev = 0usize;

    let mk_ev = |store: &mut SlabEvidenceStore,
                 kind: ClaimKind,
                 subs: Vec<SubjectRef>,
                 premises: Vec<PremiseSlot>,
                 pl: Vec<ProoflibDepRef>,
                 tl: Vec<ToolEvidenceRef>,
                 salt: u64,
                 counter: &mut usize|
     -> (ClaimId, EvidenceId) {
        let cl = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind,
            subjects: canon_subjects(subs),
            quantified_domain_digest: d("q:p7"),
            observation_model_digest: d("o:p7"),
            assumption_digests: vec![],
            conclusion_digest: d_u64("p7.conc", salt),
        };
        let cid = ClaimId(store.put_object(&EvidenceObject::Claim(cl), limits));
        let ev = EvidenceRecord {
            claim_id: cid,
            rule_version: SUPPORTED_RULE_VERSION,
            lean_export_digest: d_u64("p7.lean", salt),
            proof_dependency_digests: vec![],
            premises,
            prooflib_deps: pl,
            tool_evidence: tl,
            attestation: full_quorum(d_u64("p7.tx", salt)),
            core_kernel_id: ck,
            target_cone_modules: node_mods.clone(),
            target_cone_id: node_cid,
        };
        let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), limits));
        *counter += 1;
        (cid, eid)
    };

    let base_salt = root_idx.wrapping_mul(64);
    let (src_cid, src_eid) = mk_ev(
        store,
        ClaimKind::SourceCorrespondence,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("source", SubjectKind::SourceArtifact, src_dig),
        ],
        vec![],
        vec![],
        vec![],
        base_salt + 1,
        &mut created_ev,
    );

    // Optional bounded internal diamond + chain lemma DAG attached under `Refinement`.
    let mut ref_premises = vec![PremiseSlot {
        slot_name: "p0_source".into(),
        edge_kind: EdgeKind::SourceCorrespondence,
        evidence_id: src_eid,
        expected_claim_kind: ClaimKind::SourceCorrespondence,
        expected_subject: subj("contract", SubjectKind::Contract, contract_id.0),
        expected_claim_id: Some(src_cid),
    }];

    if extra_internal_nodes > 0 {
        // Share one ClaimRecord across internal lemma nodes of this root for compact realism.
        let lemma_sub = subj("realization", SubjectKind::Realization, real_id.0);
        let lemma_cl = ClaimRecord {
            proposition_version: SUPPORTED_PROPOSITION_VERSION,
            kind: ClaimKind::Composition,
            subjects: vec![lemma_sub.clone()],
            quantified_domain_digest: d("q:p7:lemma"),
            observation_model_digest: d("o:p7:lemma"),
            assumption_digests: vec![],
            conclusion_digest: d_u64("p7.lemma_conc", root_idx),
        };
        let lemma_cid = ClaimId(store.put_object(&EvidenceObject::Claim(lemma_cl), limits));

        let mut mk_lemma =
            |store: &mut SlabEvidenceStore, prems: Vec<PremiseSlot>, idx: usize| -> EvidenceId {
                let ev = EvidenceRecord {
                    claim_id: lemma_cid,
                    rule_version: SUPPORTED_RULE_VERSION,
                    lean_export_digest: d_u64("p7.lemma_lean", base_salt + 16 + idx as u64),
                    proof_dependency_digests: vec![],
                    premises: prems,
                    prooflib_deps: vec![],
                    tool_evidence: vec![],
                    attestation: full_quorum(d_u64("p7.lemma_tx", base_salt + 16 + idx as u64)),
                    core_kernel_id: ck,
                    target_cone_modules: node_mods.clone(),
                    target_cone_id: node_cid,
                };
                let eid = EvidenceId(store.put_object(&EvidenceObject::Evidence(ev), limits));
                created_ev += 1;
                eid
            };

        // First node is the leaf; then build diamond triplets (left, right, merge) while >= 3 remain,
        // and finish any remainder as a chain!
        let mut head = mk_lemma(store, vec![], 0);
        let mut made = 1usize;
        while made + 3 <= extra_internal_nodes {
            let slot_prev = |nm: &str, eid: EvidenceId| PremiseSlot {
                slot_name: nm.into(),
                edge_kind: EdgeKind::Composition,
                evidence_id: eid,
                expected_claim_kind: ClaimKind::Composition,
                expected_subject: lemma_sub.clone(),
                expected_claim_id: Some(lemma_cid),
            };
            let left = mk_lemma(store, vec![slot_prev("p0", head)], made);
            let right = mk_lemma(store, vec![slot_prev("p0", head)], made + 1);
            let merge = mk_lemma(
                store,
                vec![slot_prev("p0_left", left), slot_prev("p1_right", right)],
                made + 2,
            );
            head = merge;
            made += 3;
        }
        while made < extra_internal_nodes {
            let prem = PremiseSlot {
                slot_name: "p0_chain".into(),
                edge_kind: EdgeKind::Composition,
                evidence_id: head,
                expected_claim_kind: ClaimKind::Composition,
                expected_subject: lemma_sub.clone(),
                expected_claim_id: Some(lemma_cid),
            };
            head = mk_lemma(store, vec![prem], made);
            made += 1;
        }
        ref_premises.push(PremiseSlot {
            slot_name: "p1_internal_dag".into(),
            edge_kind: EdgeKind::Composition,
            evidence_id: head,
            expected_claim_kind: ClaimKind::Composition,
            expected_subject: lemma_sub,
            expected_claim_id: Some(lemma_cid),
        });
    }

    let (_, ref_eid) = mk_ev(
        store,
        ClaimKind::Refinement,
        vec![
            subj("contract", SubjectKind::Contract, contract_id.0),
            subj("realization", SubjectKind::Realization, real_id.0),
        ],
        ref_premises,
        pl_refs,
        tool_refs,
        base_salt + 2,
        &mut created_ev,
    );

    let (cost_cid, cost_eid) = mk_ev(
        store,
        ClaimKind::CostBound,
        vec![subj("realization", SubjectKind::Realization, real_id.0)],
        vec![],
        vec![],
        vec![],
        base_salt + 3,
        &mut created_ev,
    );

    let (_, bud_eid) = mk_ev(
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
        base_salt + 4,
        &mut created_ev,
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
            evidence_id: bud_eid,
        },
    ];

    if let Some((sup_ev, sup_cid, sup_sub, _)) = supplier {
        let (_, sup_goal_eid) = mk_ev(
            store,
            ClaimKind::SupplierDischarge,
            vec![subj("contract", SubjectKind::Contract, contract_id.0)],
            vec![PremiseSlot {
                slot_name: "p0_supplier".into(),
                edge_kind: EdgeKind::SupplierDischarge,
                evidence_id: sup_ev,
                expected_claim_kind: ClaimKind::SupplierDischarge,
                expected_subject: sup_sub,
                expected_claim_id: Some(sup_cid),
            }],
            vec![],
            vec![],
            base_salt + 5,
            &mut created_ev,
        );
        goal_slots.push(GoalBinding {
            slot: GoalSlot::SupplierDischarge,
            evidence_id: sup_goal_eid,
        });
    }

    let (cost_model, cost_axes) = if let Some((_, _, _, cm, axes)) = custom_exec {
        (cm.to_string(), axes)
    } else {
        (
            "exact_step_mem_v1".into(),
            vec![CostAxisBound {
                axis: "steps".into(),
                lin_num: 1,
                lin_den: 1,
                log_mul: 0,
                quad_mul: 0,
                const_val: 16,
            }],
        )
    };

    let root = AdmissionRootRecord {
        source_digest: src_dig,
        contract_id,
        deploy_id,
        target_descriptor_digest: target_desc,
        structural_plan_digest: plan_dig,
        realization_id: real_id,
        goal_slots,
        core_kernel_id: ck,
        target_cone_modules: root_mods,
        target_cone_id: root_cid,
        cost_model,
        cost_axes,
        unresolved_assumptions: vec![],
    };
    let root_id = AdmissionRootId(store.put_object(&EvidenceObject::AdmissionRoot(root), limits));
    (root_id, contract_id, real_id, created_ev)
}
