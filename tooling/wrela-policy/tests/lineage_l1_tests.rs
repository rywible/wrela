//! Live integration and adversarial tests for AU-L1 ("Map the toolchain into
//! replaceable contracts") and Design Contract H.
//!
//! Exercises:
//! 1. Complete installed toolchain contract inventory (`docs/unification/toolchain_contracts.json`)
//!    with strict 3-role classification and zero implicit privileged plugin class.
//! 2. Complete audited tool lineage reconstruction for ONE real RV64 admission
//!    (`rv64_min_u64`) and ONE real Wasm admission (`dual_target_add_u64.wasm_int`)
//!    using pinned G4 digests from `docs/unification/g4_cas_fixture_manifest.json`.
//! 3. Seed miner (`M0`) proposing a structural edit to its OWN `SearchProgramData`
//!    through the ordinary `ToolProposalRecord` interface, plus all 5 edit kinds
//!    (parameter, structural AST/combinator, algorithmic/custom, learned-weight, proof-library).
//! 4. All 5 adversarial lineage rejections (self-cycle & multi-hop cycle, missing parent,
//!    stale objective & evaluator epochs, unbound/mismatched model & executable digests +
//!    fabricated external digest, self-certified seed & self-certified checker / mutual cycle).
//! 5. Strict `ProofOnly` switch policy refusing `EmpiricalSwitch` (and proving exact
//!    rational `ProvedSwitch` checks) + `ToolImpactRecord` opportunity indexing.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::sha256::{Digest, sha256};
use wrela_policy::lineage::*;

const G4_CORE_KERNEL_ID: &str = "106e6b765a0feb0e85dc6aee8363ee94f0f91edcaf1d2647a0f33814bcc35043";
const G4_RUNTIME_ID: &str = "841d6e101b14c07ec53c2d78ed1cfedf7e508d95717f786f650dfb6152bbca09";

fn repo_root() -> PathBuf {
    // CARGO_MANIFEST_DIR is `<repo>/tooling/wrela-policy`
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tooling dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn load_repo_inventory() -> ToolchainContractInventory {
    let path = repo_root().join("docs/unification/toolchain_contracts.json");
    ToolchainContractInventory::load_from_path(&path)
        .expect("docs/unification/toolchain_contracts.json must load and validate")
}

fn load_g4_fixture_manifest() -> JsonValue {
    let path = repo_root().join("docs/unification/g4_cas_fixture_manifest.json");
    let raw = std::fs::read_to_string(&path).expect("read g4_cas_fixture_manifest.json");
    // Strip float timing fields by parsing only the integer/string/object sections we check,
    // or locate exact digest strings directly from the raw JSON.
    // Note: g4_cas_fixture_manifest.json contains float timings in `timings_seconds`,
    // whereas `wrela_admit::json::parse_json` is strictly float-free!
    // Slice out `timings_seconds` before strict integer-only JSON parsing.
    let marker = ",\n  \"timings_seconds\":";
    let prefix = raw
        .split(marker)
        .next()
        .expect("timings_seconds section present");
    let integer_only_json = format!("{prefix}\n}}\n");
    parse_json(&integer_only_json).expect("parse g4_cas_fixture_manifest records")
}

fn load_l1_bundle(filename: &str) -> LineageBundle {
    let path = repo_root()
        .join("cas_seed/recursion/l1_fixtures")
        .join(filename);
    LineageBundle::load_from_path(&path)
        .unwrap_or_else(|e| panic!("failed to load L1 bundle {filename}: {e}"))
}

// ---------------------------------------------------------------------------
// 1. Complete Installed Toolchain Contract Inventory
// ---------------------------------------------------------------------------

#[test]
fn inventory_loads_repo_toolchain_contracts_and_covers_all_tiers_and_roles() {
    let inv = load_repo_inventory();
    assert_eq!(inv.schema_version, TOOLCHAIN_CONTRACTS_SCHEMA_VERSION);
    assert_eq!(inv.baseline_gate, "G4");
    assert_eq!(inv.pinned_g4_commit, "762bef7");
    assert!(!inv.allow_implicit_privileged_plugins);
    assert_eq!(inv.core_kernel_id.to_hex(), G4_CORE_KERNEL_ID);
    assert_eq!(inv.runtime_id.to_hex(), G4_RUNTIME_ID);

    // Every installed tier and all 3 roles must be represented.
    let tiers = inv.tier_counts();
    assert!(tiers.get(&TrustTier::Tier0A).copied().unwrap_or(0) >= 4);
    assert!(tiers.get(&TrustTier::Tier0B).copied().unwrap_or(0) >= 4);
    assert!(tiers.get(&TrustTier::Tier1).copied().unwrap_or(0) >= 1);
    assert!(tiers.get(&TrustTier::Tier2A).copied().unwrap_or(0) >= 14);
    assert!(tiers.get(&TrustTier::Tier3).copied().unwrap_or(0) >= 8);

    let roles = inv.role_counts();
    assert!(
        roles
            .get(&ToolRoleClass::ProtectedBasis)
            .copied()
            .unwrap_or(0)
            >= 9
    );
    assert!(
        roles
            .get(&ToolRoleClass::AdmittedReplaceableImpl)
            .copied()
            .unwrap_or(0)
            >= 15
    );
    assert!(
        roles
            .get(&ToolRoleClass::IsolatedProposer)
            .copied()
            .unwrap_or(0)
            >= 7
    );

    // Verify every required installed Wrela component is inventoried.
    let required_contracts = [
        "wrela.tool.tier0a.wrela_admit",
        "wrela.tool.tier0a.six_kernel_comparator",
        "wrela.tool.tier0a.canon_roundtrip",
        "wrela.tool.tier0a.wrela_core",
        "wrela.tool.tier0b.wasm_targets",
        "wrela.tool.tier0b.extended_isa_targets",
        "wrela.tool.tier0b.device_models",
        "wrela.tool.tier0b.domain_theories",
        "wrela.tool.tier1.wrela_serve_core",
        "wrela.tool.tier2a.wrela_spec.lexer_parser",
        "wrela.tool.tier2a.wrela_spec.expander",
        "wrela.tool.tier2a.wrela_spec.typechecker",
        "wrela.tool.tier2a.wrela_spec.lean_emit",
        "wrela.tool.tier2a.wrela_cli",
        "wrela.tool.tier2a.wrela_dst",
        "wrela.tool.tier2a.wrela_obs",
        "wrela.tool.tier2a.wrela_policy.ranking",
        "wrela.tool.tier2a.wrela_policy.distill",
        "wrela.tool.tier2a.wrela_policy.search",
        "wrela.tool.tier2a.wrela_policy.lineage",
        "wrela.tool.tier2a.wrela_sidecars",
        "wrela.tool.tier2a.wrela_intent",
        "wrela.tool.tier2a.spec_stdlib",
        "wrela.tool.tier3.wrelair_prooflib",
        "wrela.tool.tier3.wrelair_lowering",
        "wrela.tool.tier3.stage1_compiler",
        "wrela.tool.tier3.stage2_c_compiler",
        "wrela.tool.tier3.stage2_k1_checker",
        "wrela.tool.tier3.wasm_frame_adapter",
        "wrela.tool.tier3.proof_generator",
        "wrela.tool.tier3.meta_miner",
        "wrela.tool.tier3.screening_evaluator",
    ];
    for cid in required_contracts {
        let c = inv
            .get(cid)
            .unwrap_or_else(|| panic!("missing required contract '{cid}'"));
        assert!(!c.observable_effects.is_empty());
        assert!(!c.invariants.is_empty());
        assert!(!c.trusted_inputs.is_empty());
        assert!(!c.current_realization_ref.path.is_empty());
    }

    // Canonical JSON round-trip preserves digest bit-for-bit.
    let serialized = inv.to_json().to_pretty_string();
    let reparsed =
        ToolchainContractInventory::from_json_str(&serialized).expect("inventory round-trip");
    assert_eq!(inv, reparsed);
    assert_eq!(inv.canonical_digest(), reparsed.canonical_digest());
}

#[test]
fn inventory_rejects_privileged_plugin_class_and_tcb_misclassification() {
    let base = load_repo_inventory();

    // 1. Reject allow_implicit_privileged_plugins = true
    let mut with_plugins = base.clone();
    with_plugins.allow_implicit_privileged_plugins = true;
    assert_eq!(
        with_plugins.validate(),
        Err(InventoryError::ImplicitPrivilegedPluginsForbidden)
    );

    // 2. Reject unknown/privileged fourth role class in JSON
    let bad_role_json = base
        .to_json()
        .to_canonical_string()
        .replace("\"isolated_proposer\"", "\"privileged_plugin\"");
    assert!(matches!(
        ToolchainContractInventory::from_json_str(&bad_role_json),
        Err(InventoryError::ForbiddenOrUnknownRole { role }) if role == "privileged_plugin"
    ));

    // 3. Reject Tier 0A component downgraded out of ProtectedBasis
    let mut downgraded_t0a = base.clone();
    downgraded_t0a.components[0].role = ToolRoleClass::AdmittedReplaceableImpl;
    downgraded_t0a.components[0].replacement_authority =
        ReplacementAuthority::IndependentActivationOwner;
    downgraded_t0a.components[0].verification_mode = VerificationMode::SixKernelSandboxedQuorum;
    assert!(matches!(
        downgraded_t0a.validate(),
        Err(InventoryError::TrustBoundaryViolation { .. })
    ));

    // 4. Reject ProtectedBasis granting non-offline autonomous replacement authority
    let mut auto_basis = base.clone();
    auto_basis.components[0].replacement_authority =
        ReplacementAuthority::IndependentActivationOwner;
    assert!(matches!(
        auto_basis.validate(),
        Err(InventoryError::TrustBoundaryViolation { .. })
    ));

    // 5. Reject duplicate contract_id
    let mut dup = base;
    let first = dup.components[0].clone();
    dup.components.push(first);
    assert!(matches!(
        dup.validate(),
        Err(InventoryError::DuplicateContractId { .. })
    ));
}

// ---------------------------------------------------------------------------
// 2. Complete Audited Tool Lineage for Real RV64 & Real Wasm Admissions
// ---------------------------------------------------------------------------

#[test]
fn reconstruct_audited_lineage_for_real_rv64_min_u64_admission() {
    let inv = load_repo_inventory();
    let manifest = load_g4_fixture_manifest();
    let records = manifest.req_object("records").expect("records");
    let rv64_min = records.req_object("rv64_min_u64").expect("rv64_min_u64");
    let prooflib = records
        .req_object("prooflib_wrelair")
        .expect("prooflib_wrelair");

    let bundle = load_l1_bundle("rv64_min_u64_lineage.json");

    // Verify exact digest parity with real G4 manifest!
    assert_eq!(
        bundle.admission.admission_receipt_id.to_hex(),
        rv64_min.req_str("receipt_id").unwrap()
    );
    assert_eq!(
        bundle.admission.behavior_id.to_hex(),
        rv64_min.req_str("behavior_id").unwrap()
    );
    assert_eq!(
        bundle.admission.deploy_id.to_hex(),
        rv64_min.req_str("deploy_id").unwrap()
    );
    assert_eq!(
        bundle.admission.artifact_sha256.to_hex(),
        rv64_min.req_str("artifact_sha256").unwrap()
    );
    assert_eq!(
        bundle.admission.core_kernel_id.to_hex(),
        manifest.req_str("core_kernel_id").unwrap()
    );
    assert!(
        bundle
            .known_basis_receipts
            .iter()
            .any(|d| { d.to_hex() == prooflib.req_str("receipt_id").unwrap() })
    );

    let ctx = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let audited = validate_lineage(&bundle.admission, &ctx)
        .expect("real RV64 min_u64 admission lineage must validate");

    assert_eq!(audited.target_name, "rv64im");
    assert_eq!(audited.ordered_generations.len(), 9);
    assert!(audited.edge_count >= 12);

    // Verify exact topological order: every dependency/parent/certifier precedes its dependent.
    let pos: BTreeMap<Digest, usize> = audited
        .ordered_generations
        .iter()
        .enumerate()
        .map(|(i, n)| (n.generation_id, i))
        .collect();
    for g in &bundle.generations {
        let g_idx = pos[&g.generation_id];
        if let Some(pid) = g.parent_generation_id {
            assert!(pos[&pid] < g_idx, "parent must precede child in topo order");
        }
        for dep in &g.dependency_generation_ids {
            assert!(pos[dep] < g_idx, "dependency must precede dependent");
        }
        if let Some(cid) = g.certifying_generation_id {
            assert!(pos[&cid] < g_idx, "certifier must precede certified tool");
        }
    }

    // Verify all 3 role classes and all 4 reproducibility modes are explicitly accounted for.
    assert!(
        audited
            .protected_basis_contracts
            .contains("wrela.tool.tier0a.wrela_admit")
    );
    assert!(
        audited
            .protected_basis_contracts
            .contains("wrela.tool.tier0a.six_kernel_comparator")
    );
    assert!(
        audited
            .admitted_replaceable_contracts
            .contains("wrela.tool.tier3.wrelair_prooflib")
    );
    assert!(
        audited
            .isolated_proposer_contracts
            .contains("wrela.tool.tier3.stage1_compiler")
    );
    assert!(
        audited
            .isolated_proposer_contracts
            .contains("wrela.tool.tier3.proof_generator")
    );
    assert_eq!(
        audited.reproducibility_modes,
        BTreeSet::from([
            ReproducibilityMode::DeterministicDiscovery,
            ReproducibilityMode::RecordedProposalReplay,
            ReproducibilityMode::ByteRebuild,
            ReproducibilityMode::EvidenceRecheck,
        ])
    );

    // Lossless JSON round-trip yields identical audited lineage digest.
    let rt_json = bundle.to_json().to_canonical_string();
    let rt_bundle =
        LineageBundle::from_json(&parse_json(&rt_json).unwrap()).expect("round-trip bundle");
    let rt_ctx = rt_bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let rt_audited = validate_lineage(&rt_bundle.admission, &rt_ctx).unwrap();
    assert_eq!(audited.lineage_digest, rt_audited.lineage_digest);
}

#[test]
fn reconstruct_audited_lineage_for_real_wasm_add_u64_admission() {
    let inv = load_repo_inventory();
    let manifest = load_g4_fixture_manifest();
    let records = manifest.req_object("records").expect("records");
    let dual = records
        .req_object("dual_target_add_u64")
        .expect("dual_target_add_u64");
    let wasm = dual.req_object("wasm_int").expect("wasm_int");
    let adapter = records
        .req_object("wasm_frame_adapter")
        .expect("wasm_frame_adapter");

    let bundle = load_l1_bundle("wasm_add_u64_lineage.json");

    // Verify exact digest parity with real G4 manifest!
    assert_eq!(
        bundle.admission.behavior_id.to_hex(),
        dual.req_str("shared_behavior_id").unwrap()
    );
    assert_eq!(
        bundle.admission.admission_receipt_id.to_hex(),
        wasm.req_str("receipt_id").unwrap()
    );
    assert_eq!(
        bundle.admission.deploy_id.to_hex(),
        wasm.req_str("deploy_id").unwrap()
    );
    assert_eq!(
        bundle.admission.artifact_sha256.to_hex(),
        wasm.req_str("artifact_sha256").unwrap()
    );
    assert_eq!(
        bundle.admission.target_cone_id.to_hex(),
        wasm.req_str("target_cone_id").unwrap()
    );
    assert_eq!(
        bundle.admission.target_cone_modules,
        vec![
            "WrelaTargets.Isa.Wasm".to_string(),
            "WrelaTargets.Isa.WasmTarget".to_string()
        ]
    );
    assert!(
        bundle
            .known_basis_receipts
            .iter()
            .any(|d| { d.to_hex() == adapter.req_str("receipt_id").unwrap() })
    );

    let ctx = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let audited = validate_lineage(&bundle.admission, &ctx)
        .expect("real wasm_int add_u64 admission lineage must validate");

    assert_eq!(audited.target_name, "wasm_int");
    assert_eq!(audited.ordered_generations.len(), 9);
    assert!(
        audited
            .protected_basis_contracts
            .contains("wrela.tool.tier0b.wasm_targets")
    );
    assert!(
        audited
            .admitted_replaceable_contracts
            .contains("wrela.tool.tier3.wasm_frame_adapter")
    );
    // Producer independence: direct Wasm admission bypassed WrelaIR completely.
    assert!(
        !audited
            .admitted_replaceable_contracts
            .contains("wrela.tool.tier3.wrelair_prooflib")
    );
}

// ---------------------------------------------------------------------------
// 3. Seed Miner Self-Edit via Ordinary Proposal Interface + All 5 Edit Kinds
// ---------------------------------------------------------------------------

#[test]
fn seed_miner_proposes_structural_edit_to_own_search_program_via_ordinary_interface() {
    let inv = load_repo_inventory();
    let path =
        repo_root().join("cas_seed/recursion/l1_fixtures/seed_miner_self_edit_proposal.json");
    let raw = std::fs::read_to_string(&path).expect("read self-edit fixture");
    let root = parse_json(&raw).expect("parse self-edit fixture");

    let ceiling =
        HostBudgetEnvelope::from_json(root.req_object("supervisor_ceiling").unwrap()).unwrap();
    let seed_prog =
        SearchProgramData::from_json(root.req_object("seed_search_program").unwrap()).unwrap();
    let expected_child_prog =
        SearchProgramData::from_json(root.req_object("child_search_program").unwrap()).unwrap();
    let proposal = ToolProposalRecord::from_json(root.req_object("proposal").unwrap()).unwrap();
    let bundle = LineageBundle::from_json(root.req_object("lineage_bundle").unwrap()).unwrap();

    // Locate M0 (seed miner), M1 (expected child miner), and independent evaluator.
    let m0 = bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier3.meta_miner" && g.is_seed_generation)
        .expect("M0 seed miner present");
    let expected_m1 = bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier3.meta_miner" && !g.is_seed_generation)
        .expect("M1 child miner present");
    let independent_eval = bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier2a.wrela_policy.ranking")
        .expect("independent evaluator present");

    // Verify M0 is proposing an edit to ITSELF through the ordinary proposal interface!
    assert_eq!(proposal.proposer_generation_id, m0.generation_id);
    assert_eq!(proposal.parent_generation_id, m0.generation_id);
    assert_eq!(proposal.target_contract_id, "wrela.tool.tier3.meta_miner");
    assert_eq!(proposal.proposal_id, proposal.compute_proposal_id());

    // Materialize child M1 from the proposal and verify exact match & preserved seed recovery point.
    let materialized_m1 = proposal
        .materialize_search_program_child(&MaterializeChildRequest {
            parent: m0,
            base_program: &seed_prog,
            supervisor_ceiling: &ceiling,
            child_executable_digest: expected_m1.executable_digest,
            new_ledger_digest: expected_m1.ledger_digest,
            certifying_generation_id: Some(independent_eval.generation_id),
            certifying_basis_receipt_id: None,
        })
        .expect("materialize child generation M1 from M0 self-edit proposal");

    assert_eq!(materialized_m1.generation_id, expected_m1.generation_id);
    assert_eq!(materialized_m1.parent_generation_id, Some(m0.generation_id));
    assert!(!materialized_m1.is_seed_generation);
    assert_eq!(
        materialized_m1.recovery_point_digest, m0.recovery_point_digest,
        "reproducible seed recovery point must stay intact across M0 -> M1"
    );
    assert_eq!(
        materialized_m1.search_program_digest,
        Some(expected_child_prog.program_id)
    );
    assert_ne!(
        materialized_m1.search_program_digest,
        m0.search_program_digest
    );

    // Validate the full M0 -> M1 lineage bundle with switch evidence required!
    let ctx = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, true);
    let audited = validate_lineage(&bundle.admission, &ctx)
        .expect("M0 -> M1 lineage with independent empirical switch evidence must validate");
    assert_eq!(audited.validated_switches.len(), 1);
    assert_eq!(
        audited.validated_switches[0].evidence_label,
        "empirical_under_signed_policy"
    );
    assert!(audited.validated_switches[0].requires_independent_activation_owner);
    assert_eq!(
        audited.recovery_points[&m0.generation_id],
        audited.recovery_points[&materialized_m1.generation_id]
    );
}

#[test]
fn search_program_data_supports_all_five_edit_kinds_and_enforces_host_budget() {
    let path =
        repo_root().join("cas_seed/recursion/l1_fixtures/seed_miner_self_edit_proposal.json");
    let raw = std::fs::read_to_string(&path).expect("read self-edit fixture");
    let root = parse_json(&raw).expect("parse self-edit fixture");
    let ceiling =
        HostBudgetEnvelope::from_json(root.req_object("supervisor_ceiling").unwrap()).unwrap();
    let seed =
        SearchProgramData::from_json(root.req_object("seed_search_program").unwrap()).unwrap();

    // 1. Parameter edit
    let p_param = seed
        .apply_edit(
            &SearchProgramEdit::ParameterEdit {
                key: "beam_width".to_string(),
                old_value: Some(8),
                new_value: 16,
            },
            &ceiling,
        )
        .expect("parameter edit");
    assert_eq!(p_param.hyperparameters["beam_width"], 16);
    assert_ne!(p_param.program_id, seed.program_id);

    // 2. Structural AST/combinator edit
    let p_struct = seed
        .apply_edit(
            &SearchProgramEdit::StructuralAstEdit {
                target_path: vec![1],
                replacement_node: SearchNode::BoundedRepeat {
                    max_iters: 4,
                    body: Box::new(SearchNode::LeafOperator {
                        op_id: "iter_refute".to_string(),
                        kind: OperatorKind::RefuteCheap,
                        params: BTreeMap::from([("max_probes".to_string(), 64)]),
                    }),
                },
                description: "Wrap refuter in bounded iterative deepening repeat".to_string(),
            },
            &ceiling,
        )
        .expect("structural AST edit");
    assert_ne!(p_struct.program_id, seed.program_id);
    assert!(p_struct.pipeline_ast.max_depth() > seed.pipeline_ast.max_depth());

    // 3. Algorithmic edit (introducing a brand-new custom algorithm family — never hardcoded!)
    let p_algo = seed
        .apply_edit(
            &SearchProgramEdit::AlgorithmicEdit {
                new_algorithm_family: SearchAlgorithmFamily::Custom(
                    "neuro_symbolic_egraph_mcts_v2".to_string(),
                ),
                new_pipeline_ast: SearchNode::Conditional {
                    predicate: "spec_has_loop_invariant".to_string(),
                    on_true: Box::new(SearchNode::LeafOperator {
                        op_id: "custom_inv_synth".to_string(),
                        kind: OperatorKind::CustomOp("cegis_invariant_synthesizer".to_string()),
                        params: BTreeMap::from([("rounds".to_string(), 12)]),
                    }),
                    on_false: Box::new(SearchNode::LeafOperator {
                        op_id: "direct_egraph".to_string(),
                        kind: OperatorKind::EGraphRewrite,
                        params: BTreeMap::from([("nodes".to_string(), 512)]),
                    }),
                },
                rationale: "Introduce custom CEGIS + e-graph hybrid algorithm family".to_string(),
            },
            &ceiling,
        )
        .expect("algorithmic custom edit");
    assert_eq!(
        p_algo.algorithm_family,
        SearchAlgorithmFamily::Custom("neuro_symbolic_egraph_mcts_v2".to_string())
    );
    // Verify custom family + custom operator survive JSON round-trip!
    let p_algo_rt = SearchProgramData::from_json(&p_algo.to_json()).expect("round-trip custom");
    assert_eq!(p_algo, p_algo_rt);

    // 4. Learned-weight edit (float-free exact integer weights with provenance digest)
    let p_weights = seed
        .apply_edit(
            &SearchProgramEdit::LearnedWeightEdit {
                table_id: "op_priority_v1".to_string(),
                new_scale_den: 1000,
                new_weights: BTreeMap::from([
                    ("egraph_rewrite".to_string(), 520),
                    ("lemma_retrieve".to_string(), 330),
                    ("propose_candidate".to_string(), 150),
                ]),
                training_provenance_digest: sha256(b"wrela.au.public_traces.m1_update"),
            },
            &ceiling,
        )
        .expect("learned weight edit");
    assert_ne!(
        p_weights.learned_weights[0].weights_digest,
        seed.learned_weights[0].weights_digest
    );

    // 5. Proof-library edit
    let new_lib = ProoflibSnapshotRef {
        module_name: "DistilledSelectLemmas".to_string(),
        receipt_id: sha256(b"receipt:DistilledSelectLemmas"),
        artifact_sha256: sha256(b"artifact:DistilledSelectLemmas"),
        install_record_digest: sha256(b"install:DistilledSelectLemmas"),
    };
    let p_lib = seed
        .apply_edit(
            &SearchProgramEdit::ProofLibraryEdit {
                add_refs: vec![new_lib],
                remove_modules: vec![],
            },
            &ceiling,
        )
        .expect("proof library edit");
    assert_eq!(p_lib.prooflib_refs.len(), 2);

    // Negative: no-op edit rejected
    assert!(matches!(
        seed.apply_edit(
            &SearchProgramEdit::ParameterEdit {
                key: "beam_width".to_string(),
                old_value: Some(8),
                new_value: 8,
            },
            &ceiling,
        ),
        Err(SearchProgramError::NoOpEdit { .. })
    ));

    // Negative: host budget exceeding supervisor ceiling rejected
    let tighter_ceiling = HostBudgetEnvelope {
        max_cpu_ms: 1000,
        ..ceiling
    };
    assert!(matches!(
        seed.validate(Some(&tighter_ceiling)),
        Err(SearchProgramError::BudgetExceedsSupervisorCeiling { field, .. })
            if field == "max_cpu_ms"
    ));

    // Negative: AST exceeding MAX_SEARCH_AST_DEPTH rejected
    let mut deep = SearchNode::LeafOperator {
        op_id: "leaf".to_string(),
        kind: OperatorKind::ProposeCandidate,
        params: BTreeMap::new(),
    };
    for _ in 0..MAX_SEARCH_AST_DEPTH {
        deep = SearchNode::BoundedRepeat {
            max_iters: 1,
            body: Box::new(deep),
        };
    }
    assert!(matches!(
        deep.validate_bounded(),
        Err(SearchProgramError::AstDepthExceeded { .. })
    ));
}

// ---------------------------------------------------------------------------
// 4. All 5 Adversarial Lineage Rejections + Proof-Only Policy Refusal
// ---------------------------------------------------------------------------

#[test]
fn adversarial_rejection_1_cycles_self_and_multi_hop() {
    let inv = load_repo_inventory();

    // 1a. Self-cycle (generation lists itself as parent_generation_id)
    let bundle = load_l1_bundle("rv64_min_u64_lineage.json");
    let mut ctx = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let target_id = bundle.admission.invoked_generation_ids[1];
    {
        let g = ctx.generations.get_mut(&target_id).unwrap();
        g.is_seed_generation = false;
        g.parent_generation_id = Some(target_id);
    }
    let err = validate_lineage(&bundle.admission, &ctx).unwrap_err();
    assert_eq!(err.rejection_boundary(), "lineage_acyclic_dag");
    assert!(
        matches!(err, LineageError::CycleDetected { cycle_path } if cycle_path == vec![target_id, target_id])
    );

    // 1b. Multi-hop 3-node cycle (A -> B -> C -> A)
    let mut ctx_multi = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let prover_id = bundle.admission.invoked_generation_ids[1];
    let stage1_id = ctx_multi.generations[&prover_id].dependency_generation_ids[0];
    let lean_emit_id = ctx_multi.generations[&stage1_id].dependency_generation_ids[0];
    // Close the cycle: lean_emit -> prover -> stage1 -> lean_emit
    ctx_multi
        .generations
        .get_mut(&lean_emit_id)
        .unwrap()
        .dependency_generation_ids
        .push(prover_id);
    let err_multi = validate_lineage(&bundle.admission, &ctx_multi).unwrap_err();
    assert_eq!(err_multi.rejection_boundary(), "lineage_acyclic_dag");
    assert!(matches!(
        err_multi,
        LineageError::CycleDetected { cycle_path } if cycle_path.len() == 4
    ));
}

#[test]
fn adversarial_rejection_2_missing_parent_generation() {
    let inv = load_repo_inventory();
    let bundle = load_l1_bundle("rv64_min_u64_lineage.json");

    // 2a. Explicit parent_generation_id absent from graph
    let mut ctx = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let target_id = bundle.admission.invoked_generation_ids[1];
    let missing_parent = sha256(b"ghost.parent.generation.does_not_exist");
    {
        let g = ctx.generations.get_mut(&target_id).unwrap();
        g.is_seed_generation = false;
        g.parent_generation_id = Some(missing_parent);
    }
    let err = validate_lineage(&bundle.admission, &ctx).unwrap_err();
    assert_eq!(err.rejection_boundary(), "lineage_parent_closure");
    assert_eq!(
        err,
        LineageError::MissingParentGeneration {
            generation_id: target_id,
            missing_parent_id: Some(missing_parent),
        }
    );

    // 2b. Non-seed generation with parent_generation_id = None
    let mut ctx_none = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    {
        let g = ctx_none.generations.get_mut(&target_id).unwrap();
        g.is_seed_generation = false;
        g.parent_generation_id = None;
    }
    let err_none = validate_lineage(&bundle.admission, &ctx_none).unwrap_err();
    assert_eq!(err_none.rejection_boundary(), "lineage_parent_closure");
    assert_eq!(
        err_none,
        LineageError::MissingParentGeneration {
            generation_id: target_id,
            missing_parent_id: None,
        }
    );
}

#[test]
fn adversarial_rejection_3_stale_objective_and_evaluator_epochs() {
    let inv = load_repo_inventory();
    let bundle = load_l1_bundle("rv64_min_u64_lineage.json");

    // 3a. Stale objective epoch (active epoch moved from 1 -> 2, invoked prover still on epoch 1)
    let mut admission_obj = bundle.admission.clone();
    admission_obj.active_objective_epoch = 2;
    let mut ctx_obj = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_obj.active_objective_epoch = 2;
    let err_obj = validate_lineage(&admission_obj, &ctx_obj).unwrap_err();
    assert_eq!(err_obj.rejection_boundary(), "lineage_epoch_freshness");
    assert!(matches!(
        err_obj,
        LineageError::StaleObjectiveEpoch {
            generation_epoch: 1,
            active_epoch: 2,
            ..
        }
    ));

    // 3b. Stale evaluator epoch (active evaluator epoch moved from 1 -> 3)
    let mut admission_eval = bundle.admission.clone();
    admission_eval.active_evaluator_epoch = 3;
    let mut ctx_eval = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_eval.active_evaluator_epoch = 3;
    let err_eval = validate_lineage(&admission_eval, &ctx_eval).unwrap_err();
    assert_eq!(err_eval.rejection_boundary(), "lineage_epoch_freshness");
    assert!(matches!(
        err_eval,
        LineageError::StaleEvaluatorEpoch {
            generation_epoch: 1,
            active_epoch: 3,
            ..
        }
    ));

    // 3c. Child regressing objective_epoch below parent (parent=2, child=1) with genuinely hashed IDs!
    let path =
        repo_root().join("cas_seed/recursion/l1_fixtures/seed_miner_self_edit_proposal.json");
    let root = parse_json(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let se_bundle = LineageBundle::from_json(root.req_object("lineage_bundle").unwrap()).unwrap();
    let mut ctx_reg = se_bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let m0_orig = se_bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier3.meta_miner" && g.is_seed_generation)
        .unwrap()
        .clone();
    let m1_orig = se_bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier3.meta_miner" && !g.is_seed_generation)
        .unwrap()
        .clone();
    let mut m0_e2 = m0_orig;
    m0_e2.objective_epoch = 2;
    let m0_e2 = m0_e2.with_computed_id();
    let mut m1_reg = m1_orig;
    m1_reg.parent_generation_id = Some(m0_e2.generation_id);
    m1_reg.objective_epoch = 1;
    let m1_reg = m1_reg.with_computed_id();
    let m1_reg_id = m1_reg.generation_id;
    ctx_reg.generations.insert(m0_e2.generation_id, m0_e2);
    ctx_reg.generations.insert(m1_reg_id, m1_reg);
    let mut adm_reg = se_bundle.admission.clone();
    adm_reg.invoked_generation_ids[1] = m1_reg_id;
    let err_reg = validate_lineage(&adm_reg, &ctx_reg).unwrap_err();
    assert_eq!(err_reg.rejection_boundary(), "lineage_epoch_freshness");
    assert!(matches!(
        err_reg,
        LineageError::EpochRegression {
            axis: "objective_epoch",
            child_epoch: 1,
            parent_epoch: 2,
            ..
        }
    ));
}

#[test]
fn adversarial_rejection_4_unbound_model_and_executable_digests() {
    let inv = load_repo_inventory();
    let bundle = load_l1_bundle("rv64_min_u64_lineage.json");
    let prover_id = bundle.admission.invoked_generation_ids[1];

    // 4a. Missing local_digest on a local model weight binding
    let mut ctx_missing = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_missing
        .generations
        .get_mut(&prover_id)
        .unwrap()
        .model_bindings[0]
        .local_digest = None;
    let err_missing = validate_lineage(&bundle.admission, &ctx_missing).unwrap_err();
    assert_eq!(
        err_missing.rejection_boundary(),
        "lineage_artifact_digest_binding"
    );
    assert!(matches!(
        err_missing,
        LineageError::UnboundArtifactDigest { artifact_id, .. }
            if artifact_id == "tactic_priors_rv64_seed_v1"
    ));

    // 4b. Mismatched local model digest vs verified_local_digests registry
    let mut ctx_mismatch = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_mismatch.verified_local_digests.insert(
        "tactic_priors_rv64_seed_v1".to_string(),
        sha256(b"tampered.model.weights.bytes"),
    );
    let err_mismatch = validate_lineage(&bundle.admission, &ctx_mismatch).unwrap_err();
    assert_eq!(
        err_mismatch.rejection_boundary(),
        "lineage_artifact_digest_binding"
    );
    assert!(matches!(
        err_mismatch,
        LineageError::UnboundArtifactDigest { .. }
    ));

    // 4c. All-zero executable_digest
    let mut ctx_zero = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_zero
        .generations
        .get_mut(&prover_id)
        .unwrap()
        .executable_digest = Digest::from_bytes([0u8; 32]);
    let err_zero = validate_lineage(&bundle.admission, &ctx_zero).unwrap_err();
    assert_eq!(
        err_zero.rejection_boundary(),
        "lineage_artifact_digest_binding"
    );
    assert!(matches!(
        err_zero,
        LineageError::UnboundArtifactDigest { artifact_id, .. }
            if artifact_id == "executable_digest"
    ));

    // 4d. Fabricated local_digest on an external inference provider ("Never invent a weights digest")
    let mut ctx_ext_fake = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_ext_fake
        .generations
        .get_mut(&prover_id)
        .unwrap()
        .model_bindings
        .push(ModelArtifactBinding {
            artifact_id: "remote_llm_adapter".to_string(),
            role: ModelArtifactRole::ExternalInferenceAdapter,
            local_digest: Some(sha256(b"fabricated_weights_hash")),
            is_external_provider: true,
            provider_revision: Some("provider-rev-2026-12".to_string()),
            sampling_settings: Some("temp=0,top_p=1".to_string()),
            unavailable_internals_note: Some("weights hosted remotely by provider".to_string()),
        });
    let err_ext = validate_lineage(&bundle.admission, &ctx_ext_fake).unwrap_err();
    assert_eq!(
        err_ext.rejection_boundary(),
        "lineage_artifact_digest_binding"
    );
    assert!(matches!(
        err_ext,
        LineageError::FabricatedExternalModelDigest { artifact_id, .. }
            if artifact_id == "remote_llm_adapter"
    ));

    // 4e. Honest external provider (local_digest=None + provider_revision + unavailable_internals_note) succeeds!
    let mut ctx_ext_ok = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let mut updated_prover = ctx_ext_ok.generations.remove(&prover_id).unwrap();
    updated_prover
        .model_bindings
        .push(ModelArtifactBinding::external_provider(
            "remote_llm_adapter",
            "provider-rev-2026-12",
            "temp=0,seed=42",
            "remote provider weights and internal routing are not locally inspectable",
        ));
    let updated_prover = updated_prover.with_computed_id();
    let new_prover_id = updated_prover.generation_id;
    let exec_d = updated_prover.executable_digest;
    ctx_ext_ok.generations.insert(new_prover_id, updated_prover);
    ctx_ext_ok
        .verified_local_digests
        .insert(format!("exec:{}", new_prover_id.to_hex()), exec_d);
    let mut adm_ok = bundle.admission.clone();
    adm_ok.invoked_generation_ids[1] = new_prover_id;
    validate_lineage(&adm_ok, &ctx_ext_ok)
        .expect("honest external provider binding with no fabricated digest must pass");
}

#[test]
fn adversarial_rejection_5_self_certified_seed_and_self_certified_checker() {
    let inv = load_repo_inventory();
    let bundle = load_l1_bundle("rv64_min_u64_lineage.json");
    let prover_id = bundle.admission.invoked_generation_ids[1];
    let stage1_id = bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier3.stage1_compiler")
        .unwrap()
        .generation_id;
    let prooflib_id = bundle
        .generations
        .iter()
        .find(|g| g.tool_contract_id == "wrela.tool.tier3.wrelair_prooflib")
        .unwrap()
        .generation_id;

    // 5a. Seed generation certifying itself via certifying_generation_id == Some(self)
    let mut ctx_self_seed = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_self_seed
        .generations
        .get_mut(&prover_id)
        .unwrap()
        .certifying_generation_id = Some(prover_id);
    let err_5a = validate_lineage(&bundle.admission, &ctx_self_seed).unwrap_err();
    assert_eq!(
        err_5a.rejection_boundary(),
        "lineage_independent_certification"
    );
    assert!(matches!(err_5a, LineageError::SelfCertifiedSeed { .. }));

    // 5b. Non-basis seed with NO independent certifier at all (unanchored seed)
    let mut ctx_unanchored =
        bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    {
        let g = ctx_unanchored.generations.get_mut(&prover_id).unwrap();
        g.certifying_generation_id = None;
        g.certifying_basis_receipt_id = None;
    }
    let err_5b = validate_lineage(&bundle.admission, &ctx_unanchored).unwrap_err();
    assert_eq!(
        err_5b.rejection_boundary(),
        "lineage_independent_certification"
    );
    assert!(matches!(err_5b, LineageError::SelfCertifiedSeed { .. }));

    // 5c. Non-seed Stage-2 checker (K1.bin) certifying itself!
    let mut ctx_checker_self =
        bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let k1_seed_id = prooflib_id; // reuse existing node as parent for a synthetic K1 child
    let mut k1_child = ToolGenerationRecord {
        schema_version: TOOL_GENERATION_SCHEMA_VERSION.to_string(),
        generation_id: Digest::from_bytes([0u8; 32]),
        parent_generation_id: Some(k1_seed_id),
        is_seed_generation: false,
        tool_contract_id: "wrela.tool.tier3.stage2_k1_checker".to_string(),
        executable_digest: sha256(b"k1_checker_v2.bin"),
        model_bindings: vec![],
        dependency_generation_ids: vec![],
        certifying_generation_id: None,
        certifying_basis_receipt_id: None,
        search_space_version: "wrela.search_space.v1".to_string(),
        search_program_digest: None,
        prooflib_snapshot_digest: sha256(b"prooflib"),
        evaluator_epoch: 1,
        objective_epoch: 1,
        data_provenance: bundle.generations[0].data_provenance.clone(),
        ledger_digest: sha256(b"ledger:k1"),
        state_schema_version: 1,
        recovery_point_digest: sha256(b"recovery:k1"),
        reproducibility_mode: ReproducibilityMode::ByteRebuild,
    }
    .with_computed_id();
    let k1_id = k1_child.generation_id;
    k1_child.certifying_generation_id = Some(k1_id); // checker certifies itself!
    ctx_checker_self.generations.insert(k1_id, k1_child);
    let mut adm_k1 = bundle.admission.clone();
    adm_k1.invoked_generation_ids.push(k1_id);
    let err_5c = validate_lineage(&adm_k1, &ctx_checker_self).unwrap_err();
    assert_eq!(
        err_5c.rejection_boundary(),
        "lineage_independent_certification"
    );
    assert!(matches!(
        err_5c,
        LineageError::SelfCertifiedGeneration { generation_id, .. } if generation_id == k1_id
    ));

    // 5d. Mutual self-certification cycle (checker A certifies checker B, checker B certifies checker A)
    let mut ctx_mutual = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let id_a = sha256(b"mutual.checker.a");
    let id_b = sha256(b"mutual.checker.b");
    let make_mutual = |my_id: Digest, other_id: Digest| ToolGenerationRecord {
        schema_version: TOOL_GENERATION_SCHEMA_VERSION.to_string(),
        generation_id: my_id,
        parent_generation_id: Some(prooflib_id),
        is_seed_generation: false,
        tool_contract_id: "wrela.tool.tier3.stage2_k1_checker".to_string(),
        executable_digest: sha256(my_id.as_bytes()),
        model_bindings: vec![],
        dependency_generation_ids: vec![],
        certifying_generation_id: Some(other_id),
        certifying_basis_receipt_id: None,
        search_space_version: "wrela.search_space.v1".to_string(),
        search_program_digest: None,
        prooflib_snapshot_digest: sha256(b"prooflib"),
        evaluator_epoch: 1,
        objective_epoch: 1,
        data_provenance: bundle.generations[0].data_provenance.clone(),
        ledger_digest: sha256(b"ledger:mutual"),
        state_schema_version: 1,
        recovery_point_digest: sha256(b"recovery:mutual"),
        reproducibility_mode: ReproducibilityMode::ByteRebuild,
    };
    ctx_mutual.generations.insert(id_a, make_mutual(id_a, id_b));
    ctx_mutual.generations.insert(id_b, make_mutual(id_b, id_a));
    let mut adm_mutual = bundle.admission.clone();
    adm_mutual.invoked_generation_ids.push(id_a);
    let err_5d = validate_lineage(&adm_mutual, &ctx_mutual).unwrap_err();
    assert_eq!(
        err_5d.rejection_boundary(),
        "lineage_independent_certification"
    );
    assert!(matches!(
        err_5d,
        LineageError::SelfCertifiedGeneration { .. }
    ));

    // 5e. Untrusted IsolatedProposer (stage1_compiler) cannot certify an AdmittedReplaceableImpl (wrelair_prooflib)
    let mut ctx_proposer_cert =
        bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    let mut stage1_indep = ctx_proposer_cert.generations[&stage1_id].clone();
    stage1_indep
        .dependency_generation_ids
        .retain(|d| *d != prooflib_id);
    let stage1_indep = stage1_indep.with_computed_id();
    let mut prooflib_bad_cert = ctx_proposer_cert.generations[&prooflib_id].clone();
    prooflib_bad_cert.certifying_generation_id = Some(stage1_indep.generation_id);
    prooflib_bad_cert.certifying_basis_receipt_id = None;
    let prooflib_bad_cert = prooflib_bad_cert.with_computed_id();
    let bad_prooflib_id = prooflib_bad_cert.generation_id;
    ctx_proposer_cert
        .generations
        .insert(stage1_indep.generation_id, stage1_indep);
    ctx_proposer_cert
        .generations
        .insert(bad_prooflib_id, prooflib_bad_cert);
    let mut adm_bad_cert = bundle.admission.clone();
    adm_bad_cert.invoked_generation_ids.push(bad_prooflib_id);
    let err_5e = validate_lineage(&adm_bad_cert, &ctx_proposer_cert).unwrap_err();
    assert_eq!(
        err_5e.rejection_boundary(),
        "lineage_independent_certification"
    );
    assert!(matches!(
        err_5e,
        LineageError::SelfCertifiedGeneration { .. }
    ));

    // 5f. Content-address tampering (mutating state_schema_version without recomputing generation_id) rejected!
    let mut ctx_tamper = bundle.to_context(&inv, SwitchPolicyMode::EmpiricalAllowed, 200, false);
    ctx_tamper
        .generations
        .get_mut(&prover_id)
        .unwrap()
        .state_schema_version = 999;
    let err_5f = validate_lineage(&bundle.admission, &ctx_tamper).unwrap_err();
    assert_eq!(err_5f.rejection_boundary(), "lineage_digest_integrity");
    assert!(matches!(err_5f, LineageError::GenerationIdMismatch { .. }));
}

#[test]
fn adversarial_rejection_6_proof_only_policy_refuses_empirical_switch_evidence() {
    let inv = load_repo_inventory();
    let path =
        repo_root().join("cas_seed/recursion/l1_fixtures/seed_miner_self_edit_proposal.json");
    let root = parse_json(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let bundle = LineageBundle::from_json(root.req_object("lineage_bundle").unwrap()).unwrap();

    // Under SwitchPolicyMode::ProofOnly, EmpiricalSwitch evidence MUST BE REFUSED fail-closed!
    let ctx_proof_only = bundle.to_context(&inv, SwitchPolicyMode::ProofOnly, 200, true);
    let err = validate_lineage(&bundle.admission, &ctx_proof_only).unwrap_err();
    assert_eq!(err.rejection_boundary(), "switch_evidence_policy");
    assert!(matches!(
        err,
        LineageError::SwitchPolicyRejected(
            SwitchPolicyError::ProofOnlyPolicyRefusedEmpiricalEvidence { .. }
        )
    ));

    // Also verify SwitchPolicyMode::ProofOnly ACCEPTS valid ProvedSwitch (U(switch) > U(continue))
    let from_id = bundle.switch_evidence[0].from_generation_id;
    let to_id = bundle.switch_evidence[0].to_generation_id;
    let valid_proved = SwitchEvidenceRecord {
        schema_version: SWITCH_EVIDENCE_SCHEMA_VERSION.to_string(),
        evidence_id: Digest::from_bytes([0u8; 32]),
        from_generation_id: from_id,
        to_generation_id: to_id,
        objective_epoch: 1,
        evaluator_epoch: 1,
        kind: SwitchEvidenceKind::ProvedSwitch(ProvedSwitchEvidence {
            theorem_name: "WrelaTargets.Domains.SwitchUtility.switch_beats_continue".to_string(),
            model_id: "finite_search_mdp_v1_h16".to_string(),
            incumbent_basis_receipt_id: Digest::from_hex(G4_CORE_KERNEL_ID).unwrap(),
            core_kernel_id: Digest::from_hex(G4_CORE_KERNEL_ID).unwrap(),
            target_cone_id: sha256(b"WrelaTargets.Domains.SwitchUtility"),
            remaining_horizon: 16,
            switch_utility_num: 17,
            switch_utility_den: 10,
            continue_incumbent_utility_num: 15,
            continue_incumbent_utility_den: 10,
            charged_search_and_check_cost: 40,
            transfer_cost: 12,
            live_precondition_digest: sha256(b"cut_state_precond_ok"),
            preconditions_satisfied_at_activation: true,
        }),
    }
    .with_computed_id();

    let mut ctx_proved_ok = bundle.to_context(&inv, SwitchPolicyMode::ProofOnly, 200, true);
    ctx_proved_ok.switch_evidence = vec![valid_proved.clone()];
    let audited = validate_lineage(&bundle.admission, &ctx_proved_ok)
        .expect("ProofOnly policy must accept valid ProvedSwitch");
    assert_eq!(
        audited.validated_switches[0].evidence_label,
        "proved_under_finite_model"
    );

    // ProvedSwitch tie (U(switch) == U(continue incumbent)) retains incumbent!
    let mut tie_proved = valid_proved.clone();
    if let SwitchEvidenceKind::ProvedSwitch(ref mut p) = tie_proved.kind {
        p.switch_utility_num = 15;
    }
    let tie_proved = tie_proved.with_computed_id();
    assert_eq!(
        evaluate_switch_policy(SwitchPolicyMode::ProofOnly, 0, 1, 1, &tie_proved),
        Err(SwitchPolicyError::ProvedUtilityNotStrictlyGreater)
    );

    // ProvedSwitch with preconditions_satisfied_at_activation = false rejected!
    let mut unprecond = valid_proved;
    if let SwitchEvidenceKind::ProvedSwitch(ref mut p) = unprecond.kind {
        p.preconditions_satisfied_at_activation = false;
    }
    let unprecond = unprecond.with_computed_id();
    assert_eq!(
        evaluate_switch_policy(SwitchPolicyMode::ProofOnly, 0, 1, 1, &unprecond),
        Err(SwitchPolicyError::ProvedPreconditionsNotSatisfied)
    );

    // EmpiricalSwitch where candidate evaluates itself rejected!
    let mut self_eval = bundle.switch_evidence[0].clone();
    if let SwitchEvidenceKind::EmpiricalSwitch(ref mut e) = self_eval.kind {
        e.independent_evaluator_generation_id = to_id;
    }
    let self_eval = self_eval.with_computed_id();
    assert_eq!(
        evaluate_switch_policy(SwitchPolicyMode::EmpiricalAllowed, 200, 1, 1, &self_eval),
        Err(SwitchPolicyError::SelfEvaluatedCandidate {
            generation_id: to_id
        })
    );
}

// ---------------------------------------------------------------------------
// 5. ToolImpactRecord Indexes Opportunities (Not Just Historical Imports)
// ---------------------------------------------------------------------------

#[test]
fn tool_impact_record_indexes_opportunities_beyond_historical_imports() {
    let impact = ToolImpactRecord {
        schema_version: TOOL_IMPACT_SCHEMA_VERSION.to_string(),
        impact_id: Digest::from_bytes([0u8; 32]),
        generation_id: sha256(b"gen:m1_meta_miner"),
        tool_contract_id: "wrela.tool.tier3.meta_miner".to_string(),
        improvement_layers: vec![ImprovementLayer::Search, ImprovementLayer::Representation],
        operations: vec!["branchless_select".to_string(), "u64_min".to_string()],
        contract_families: vec!["selection_with_ties".to_string()],
        targets: vec!["rv64im".to_string(), "wasm_int".to_string()],
        constraints: vec![ImpactConstraint::new("memory_mode", "private")],
        exploratory_sweep_budget_units: 200,
        invalidates_prior_proofs: false,
        changes_behavior_id: false,
    }
    .with_computed_id();

    // JSON round-trip validation
    let rt = ToolImpactRecord::from_json(&impact.to_json()).expect("impact JSON round-trip");
    assert_eq!(impact, rt);

    let b_never_used_tool = sha256(b"behavior:search_argmin_no_prior_tool");
    let b_pinned = sha256(b"behavior:pinned_service");
    let b_wrong_target = sha256(b"behavior:shared_regions_only");
    let b_wrong_constraint = sha256(b"behavior:non_private_mem");
    let b_unrelated = sha256(b"behavior:utf8_validator");

    let catalog = vec![
        BehaviorOpportunityProfile {
            behavior_id: b_never_used_tool,
            operations: vec!["branchless_select".to_string()],
            contract_families: vec!["selection_with_ties".to_string()],
            targets: vec!["wasm_int".to_string()],
            properties: BTreeMap::from([("memory_mode".to_string(), "private".to_string())]),
            historical_tool_contracts: vec![], // NEVER used meta_miner before!
            pinned_no_auto_rollout: false,
        },
        BehaviorOpportunityProfile {
            behavior_id: b_pinned,
            operations: vec!["u64_min".to_string()],
            contract_families: vec![],
            targets: vec!["rv64im".to_string()],
            properties: BTreeMap::from([("memory_mode".to_string(), "private".to_string())]),
            historical_tool_contracts: vec!["wrela.tool.tier3.meta_miner".to_string()],
            pinned_no_auto_rollout: true,
        },
        BehaviorOpportunityProfile {
            behavior_id: b_wrong_target,
            operations: vec!["u64_min".to_string()],
            contract_families: vec!["selection_with_ties".to_string()],
            targets: vec!["wasm_shared_regions".to_string()],
            properties: BTreeMap::from([("memory_mode".to_string(), "private".to_string())]),
            historical_tool_contracts: vec![],
            pinned_no_auto_rollout: false,
        },
        BehaviorOpportunityProfile {
            behavior_id: b_wrong_constraint,
            operations: vec!["u64_min".to_string()],
            contract_families: vec!["selection_with_ties".to_string()],
            targets: vec!["wasm_int".to_string()],
            properties: BTreeMap::from([("memory_mode".to_string(), "shared_regions".to_string())]),
            historical_tool_contracts: vec![],
            pinned_no_auto_rollout: false,
        },
        BehaviorOpportunityProfile {
            behavior_id: b_unrelated,
            operations: vec!["utf8_decode".to_string()],
            contract_families: vec!["byte_codec".to_string()],
            targets: vec!["rv64im".to_string()],
            properties: BTreeMap::from([("memory_mode".to_string(), "private".to_string())]),
            historical_tool_contracts: vec![],
            pinned_no_auto_rollout: false,
        },
    ];

    let matches = impact.match_opportunities(&catalog);
    assert_eq!(matches.len(), 5);

    // Behavior with ZERO historical dependency on the improved tool is still discovered!
    assert_eq!(matches[0].behavior_id, b_never_used_tool);
    assert!(!matches[0].had_prior_dependency);
    assert_eq!(
        matches[0].disposition,
        ConsumerDisposition::EligibleForReEvaluation
    );
    assert_eq!(matches[0].matched_operations, vec!["branchless_select"]);

    // Pinned consumer allows background evaluation only.
    assert_eq!(matches[1].behavior_id, b_pinned);
    assert!(matches[1].had_prior_dependency);
    assert_eq!(
        matches[1].disposition,
        ConsumerDisposition::PinnedBackgroundEvalOnly
    );

    assert_eq!(
        matches[2].disposition,
        ConsumerDisposition::IncompatibleTarget
    );
    assert_eq!(
        matches[3].disposition,
        ConsumerDisposition::IncompatibleConstraint
    );
    assert_eq!(
        matches[4].disposition,
        ConsumerDisposition::NoMatchingOpportunity
    );

    // Negative: a ToolImpactRecord claiming to invalidate prior proofs or alter BehaviorId is rejected.
    let mut bad_inv = impact.clone();
    bad_inv.invalidates_prior_proofs = true;
    let bad_inv = bad_inv.with_computed_id();
    assert!(bad_inv.validate().is_err());

    let mut bad_beh = impact;
    bad_beh.changes_behavior_id = true;
    let bad_beh = bad_beh.with_computed_id();
    assert!(bad_beh.validate().is_err());
}
