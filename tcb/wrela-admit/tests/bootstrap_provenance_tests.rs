//! Tier 0A bootstrap provenance & checker-to-source binding test suite (`AU-T3`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::bootstrap::{
    BOOTSTRAP_CHAIN_DOMAIN, BootstrapError, BootstrapNode, BootstrapProvenanceChain,
    BootstrapStepKind, CheckerSourceBinding, DEPLOY_TOKENS_DOMAIN, GRAMMAR_EPOCH_DOMAIN,
    SourceTokens, TrustContext, domain_digest, validate_bootstrap_chain,
    validate_checker_source_binding,
};
use wrela_admit::canon_roundtrip::{
    CANON_CHECKER_VERSION, CANON_TLV_VERSION, CanonBehavior, CanonBinOp, CanonDeploy, CanonExpr,
    CanonMemoryMode, CanonParam, CanonPure, CanonStepBudget, CanonTiePolicy, CanonType,
    compute_behavior_id, compute_deploy_id, encode_beh_tlv, encode_dep_tlv,
};
use wrela_admit::cas::CostBound;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, compute_target_cone_identity, core_kernel_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_tmp(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_au_t3_bootstrap_{tag}_{}_{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn flip_first_byte(d: Digest) -> Digest {
    let mut b = *d.as_bytes();
    b[0] ^= 0x01;
    Digest::from_bytes(b)
}

fn k1_cost_bound() -> CostBound {
    CostBound::parse("0,1,0,0,1024,0,1,0,0,256,0,1,0,0,288,0,1,0,0,128").unwrap()
}

fn unit_cost_bound() -> CostBound {
    CostBound::parse("0,1,0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0,1").unwrap()
}

struct LiveFixture {
    chain: BootstrapProvenanceChain,
    ctx: TrustContext,
    binding: CheckerSourceBinding,
    expected_source: SourceTokens,
    wasm_cone_id: TargetConeId,
    wasm_modules: Vec<String>,
    checker_receipt: Digest,
}

fn build_live_fixture() -> LiveFixture {
    let root = repo_root();
    let core_kid = core_kernel_identity_digest(&root).expect("core_kernel_id");
    let grammar_bytes = fs::read(root.join("wrela/GRAMMAR.md")).expect("GRAMMAR.md");
    let defaults_bytes = fs::read(root.join("wrela/defaults.wrela")).expect("defaults.wrela");
    let grammar_epoch = domain_digest(
        GRAMMAR_EPOCH_DOMAIN,
        &[
            &CANON_TLV_VERSION.to_le_bytes(),
            &CANON_CHECKER_VERSION.to_le_bytes(),
            &grammar_bytes,
            &defaults_bytes,
        ],
    );

    let wasm_cone = compute_target_cone_identity(&root, &["WrelaTargets.Isa.WasmTarget".into()])
        .expect("wasm target cone");
    let core_cone = TargetConeId::empty();
    let core_olean_manifest = sha256(b"authenticated-core-olean-manifest-v1");
    let wasm_olean_manifest = sha256(b"authenticated-wasm-int-olean-manifest-v1");

    let mut manifests = BTreeMap::new();
    manifests.insert(core_cone, core_olean_manifest);
    manifests.insert(wasm_cone.target_cone_id, wasm_olean_manifest);

    let ctx = TrustContext {
        core_kernel_id: core_kid,
        grammar_epoch_digest: grammar_epoch,
        authenticated_olean_manifests: manifests,
    };

    let stage2_common =
        sha256(&fs::read(root.join("cas_seed/stage2/stage2_common.py")).expect("stage2_common"));
    let rv64_lean =
        sha256(&fs::read(root.join("lean/core/WrelaCore/Isa/Rv64.lean")).expect("Rv64.lean"));
    let k1_gen_sha =
        sha256(&fs::read(root.join("cas_seed/stage2/gen_k1_checker.py")).expect("gen_k1"));

    let nodes = vec![
        BootstrapNode {
            step_id: "t0_initial_trusted_basis".into(),
            kind: BootstrapStepKind::InitialTrustedBasis,
            parent_step_ids: vec![],
            artifact_sha256: core_kid.0,
            core_kernel_id: core_kid,
            target_cone_id: core_cone,
            target_modules: vec![],
            grammar_epoch_digest: grammar_epoch,
            olean_manifest_digest: core_olean_manifest,
            cost_bound: unit_cost_bound(),
            executable_words: 0,
            executable_bytes: 0,
            certified_by_receipt: None,
        },
        BootstrapNode {
            step_id: "t1_grammar_epoch".into(),
            kind: BootstrapStepKind::GrammarEpoch,
            parent_step_ids: vec!["t0_initial_trusted_basis".into()],
            artifact_sha256: grammar_epoch,
            core_kernel_id: core_kid,
            target_cone_id: core_cone,
            target_modules: vec![],
            grammar_epoch_digest: grammar_epoch,
            olean_manifest_digest: core_olean_manifest,
            cost_bound: unit_cost_bound(),
            executable_words: 0,
            executable_bytes: 0,
            certified_by_receipt: None,
        },
        BootstrapNode {
            step_id: "t2_helper_prooflib".into(),
            kind: BootstrapStepKind::HelperProoflib,
            parent_step_ids: vec!["t1_grammar_epoch".into()],
            artifact_sha256: stage2_common,
            core_kernel_id: core_kid,
            target_cone_id: core_cone,
            target_modules: vec![],
            grammar_epoch_digest: grammar_epoch,
            olean_manifest_digest: core_olean_manifest,
            cost_bound: unit_cost_bound(),
            executable_words: 0,
            executable_bytes: 0,
            certified_by_receipt: None,
        },
        BootstrapNode {
            step_id: "t3_rv64_vm_semantics".into(),
            kind: BootstrapStepKind::VmAndSemantics,
            parent_step_ids: vec![
                "t0_initial_trusted_basis".into(),
                "t2_helper_prooflib".into(),
            ],
            artifact_sha256: rv64_lean,
            core_kernel_id: core_kid,
            target_cone_id: core_cone,
            target_modules: vec![],
            grammar_epoch_digest: grammar_epoch,
            olean_manifest_digest: core_olean_manifest,
            cost_bound: unit_cost_bound(),
            executable_words: 0,
            executable_bytes: 0,
            certified_by_receipt: None,
        },
        BootstrapNode {
            step_id: "t4_k1_checker_binary".into(),
            kind: BootstrapStepKind::CheckerBinary,
            parent_step_ids: vec!["t3_rv64_vm_semantics".into()],
            artifact_sha256: k1_gen_sha,
            core_kernel_id: core_kid,
            target_cone_id: core_cone,
            target_modules: vec![],
            grammar_epoch_digest: grammar_epoch,
            olean_manifest_digest: core_olean_manifest,
            cost_bound: k1_cost_bound(),
            executable_words: 727,
            executable_bytes: 727 * 4,
            certified_by_receipt: None,
        },
    ];

    let chain = BootstrapProvenanceChain {
        root_step_id: "t4_k1_checker_binary".into(),
        nodes,
    };
    let closure = validate_bootstrap_chain(&chain, &ctx).expect("baseline bootstrap chain valid");

    // Canonical smoke_add_u64 Wasm application source & deploy tokens
    let wasm_spec_bytes =
        fs::read(root.join("cas_seed/targets/wasm/smoke/smoke_add_u64.wrela")).unwrap();
    let beh = CanonBehavior::Pure(CanonPure {
        name: "add_u64".into(),
        params: vec![
            CanonParam {
                name: "a".into(),
                ty: CanonType::U64,
            },
            CanonParam {
                name: "b".into(),
                ty: CanonType::U64,
            },
        ],
        ret_ty: CanonType::U64,
        dom: CanonExpr::BinOp {
            op: CanonBinOp::Le,
            lhs: Box::new(CanonExpr::Var("a".into())),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Sub,
                lhs: Box::new(CanonExpr::U64Lit(u64::MAX)),
                rhs: Box::new(CanonExpr::Var("b".into())),
            }),
        },
        accept: CanonExpr::BoolLit(true),
        ensure: CanonExpr::BinOp {
            op: CanonBinOp::Eq,
            lhs: Box::new(CanonExpr::Var("result".into())),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Add,
                lhs: Box::new(CanonExpr::Var("a".into())),
                rhs: Box::new(CanonExpr::Var("b".into())),
            }),
        },
        tie: CanonTiePolicy::Any,
    });
    let dep = CanonDeploy {
        checker_version: CANON_CHECKER_VERSION,
        target: "wasm_int".into(),
        step_budget: CanonStepBudget {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 64,
        },
        max_effects: 0,
        max_mem_bytes: 2_359_296,
        memory_mode: CanonMemoryMode::Private,
        extra_constraints: vec![],
    };
    let beh_tlv = encode_beh_tlv(&beh);
    let dep_tlv = encode_dep_tlv(&dep);
    let bid = compute_behavior_id(&defaults_bytes, &beh_tlv, &[]);
    let did = compute_deploy_id(bid, &dep_tlv);
    let deploy_tokens_digest = domain_digest(DEPLOY_TOKENS_DOMAIN, &[&dep_tlv]);
    let source_tokens: SourceTokens = (sha256(&wasm_spec_bytes), bid, did, deploy_tokens_digest);

    let checker_receipt = sha256(b"k1-checker-6-kernel-receipt-v1");
    let consumer_receipt = sha256(b"smoke-add-u64-wasm-6-kernel-receipt-v1");

    let binding = CheckerSourceBinding {
        chain_root_digest: closure.chain_root_digest,
        checker_step_id: "t4_k1_checker_binary".into(),
        checker_receipt_digest: checker_receipt,
        consumer_receipt_digest: consumer_receipt,
        source_tokens,
        core_kernel_id: core_kid,
        grammar_epoch_digest: grammar_epoch,
        consumer_target_cone_id: wasm_cone.target_cone_id,
        consumer_modules: wasm_cone.modules.clone(),
        consumer_olean_manifest_digest: wasm_olean_manifest,
    };

    LiveFixture {
        chain,
        ctx,
        binding,
        expected_source: source_tokens,
        wasm_cone_id: wasm_cone.target_cone_id,
        wasm_modules: wasm_cone.modules,
        checker_receipt,
    }
}

#[test]
fn valid_chain_and_wasm_via_rv64_binding_report_honest_full_trusted_cone() {
    let f = build_live_fixture();
    let cl = validate_checker_source_binding(&f.chain, &f.binding, &f.ctx, f.expected_source)
        .expect("valid binding must succeed");

    // Full trusted cone exposes BOTH RV64 bootstrap basis AND Wasm application target cone!
    assert_eq!(cl.core_kernel_id, f.ctx.core_kernel_id);
    assert!(cl.rv64_bootstrap_provenance);
    assert!(cl.target_cones.contains(&TargetConeId::empty()));
    assert!(cl.target_cones.contains(&f.wasm_cone_id));
    for m in &f.wasm_modules {
        assert!(cl.target_modules.contains(m), "missing wasm module {m}");
    }
    assert_eq!(
        cl.topological_order,
        vec![
            "t0_initial_trusted_basis",
            "t1_grammar_epoch",
            "t2_helper_prooflib",
            "t3_rv64_vm_semantics",
            "t4_k1_checker_binary",
        ]
    );

    // Order-independence: reversing chain.nodes yields identical root digest & topological order.
    let mut rev_chain = f.chain.clone();
    rev_chain.nodes.reverse();
    let rev_cl = validate_checker_source_binding(&rev_chain, &f.binding, &f.ctx, f.expected_source)
        .expect("permuted node vector must remain valid with identical root");
    assert_eq!(rev_cl.chain_root_digest, cl.chain_root_digest);
    assert_eq!(rev_cl.topological_order, cl.topological_order);

    // Domain separation: bootstrap root digest is domain-separated from grammar epoch digest.
    assert_ne!(cl.chain_root_digest, f.ctx.grammar_epoch_digest);
    assert_ne!(BOOTSTRAP_CHAIN_DOMAIN, GRAMMAR_EPOCH_DOMAIN);
}

#[test]
fn neg1_missing_intermediate_rejected_fail_closed() {
    let f = build_live_fixture();

    // Case 1a: Drop intermediate VM/semantics node leaving dangling parent reference.
    let mut dangling = f.chain.clone();
    dangling
        .nodes
        .retain(|n| n.step_id != "t3_rv64_vm_semantics");
    assert!(matches!(
        validate_bootstrap_chain(&dangling, &f.ctx),
        Err(BootstrapError::MissingIntermediate(_))
    ));
    assert!(matches!(
        validate_checker_source_binding(&dangling, &f.binding, &f.ctx, f.expected_source),
        Err(BootstrapError::MissingIntermediate(_))
    ));

    // Case 1b: Drop HelperProoflib AND splice VM straight to GrammarEpoch (omitted stage).
    let mut spliced = f.chain.clone();
    spliced.nodes.retain(|n| n.step_id != "t2_helper_prooflib");
    for n in &mut spliced.nodes {
        if n.step_id == "t3_rv64_vm_semantics" {
            n.parent_step_ids = vec!["t1_grammar_epoch".into()];
        }
    }
    assert!(matches!(
        validate_bootstrap_chain(&spliced, &f.ctx),
        Err(BootstrapError::MissingIntermediate(_))
    ));

    // Case 1c: Missing root step ID.
    let mut bad_root = f.chain.clone();
    bad_root.root_step_id = "nonexistent_root".into();
    assert!(matches!(
        validate_bootstrap_chain(&bad_root, &f.ctx),
        Err(BootstrapError::MissingIntermediate(_))
    ));
}

#[test]
fn neg2_altered_deploy_tokens_and_source_binding_mismatch_rejected() {
    let f = build_live_fixture();

    // Case 2a: Mutate deploy budget token (`const_val: 64 -> 32`) -> distinct deploy_id & deploy_tokens_digest.
    let altered_dep = CanonDeploy {
        checker_version: CANON_CHECKER_VERSION,
        target: "wasm_int".into(),
        step_budget: CanonStepBudget {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 32,
        },
        max_effects: 0,
        max_mem_bytes: 2_359_296,
        memory_mode: CanonMemoryMode::Private,
        extra_constraints: vec![],
    };
    let altered_dep_tlv = encode_dep_tlv(&altered_dep);
    let altered_did = compute_deploy_id(f.expected_source.1, &altered_dep_tlv);
    let altered_dep_tok = domain_digest(DEPLOY_TOKENS_DOMAIN, &[&altered_dep_tlv]);
    assert_ne!(altered_did, f.expected_source.2);
    assert_ne!(altered_dep_tok, f.expected_source.3);

    let mut bad_binding = f.binding.clone();
    bad_binding.source_tokens.2 = altered_did;
    bad_binding.source_tokens.3 = altered_dep_tok;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_binding, &f.ctx, f.expected_source),
        Err(BootstrapError::DeployTokenMismatch(_))
    ));

    // Case 2b: Mutate source_sha256 only.
    let mut bad_src = f.binding.clone();
    bad_src.source_tokens.0 = flip_first_byte(bad_src.source_tokens.0);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_src, &f.ctx, f.expected_source),
        Err(BootstrapError::DeployTokenMismatch(_))
    ));

    // Case 2c: Zero source/deploy digests rejected even if expected mistakenly passed zero.
    let zero = Digest([0u8; 32]);
    let mut zero_binding = f.binding.clone();
    zero_binding.source_tokens.3 = zero;
    let mut zero_expected = f.expected_source;
    zero_expected.3 = zero;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &zero_binding, &f.ctx, zero_expected),
        Err(BootstrapError::DeployTokenMismatch(_))
    ));

    // Case 2d: Live Tier 0A `wrela-admit verify-canonical` rejects altered deploy tokens against original TLV.
    let root = repo_root();
    let tmp = fresh_tmp("neg2_deploy_tokens");
    let orig_src =
        fs::read_to_string(root.join("cas_seed/targets/wasm/smoke/smoke_add_u64.wrela")).unwrap();
    let altered_src = orig_src.replace("+ 64;", "+ 32;");
    assert_ne!(orig_src, altered_src);
    let spec_p = tmp.join("altered_deploy.wrela");
    let beh_p = tmp.join("beh.tlv");
    let dep_p = tmp.join("dep.tlv");
    fs::write(&spec_p, altered_src.as_bytes()).unwrap();
    let orig_dep = CanonDeploy {
        checker_version: CANON_CHECKER_VERSION,
        target: "wasm_int".into(),
        step_budget: CanonStepBudget {
            lin_num: 0,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 64,
        },
        max_effects: 0,
        max_mem_bytes: 2_359_296,
        memory_mode: CanonMemoryMode::Private,
        extra_constraints: vec![],
    };
    let beh = CanonBehavior::Pure(CanonPure {
        name: "add_u64".into(),
        params: vec![
            CanonParam {
                name: "a".into(),
                ty: CanonType::U64,
            },
            CanonParam {
                name: "b".into(),
                ty: CanonType::U64,
            },
        ],
        ret_ty: CanonType::U64,
        dom: CanonExpr::BinOp {
            op: CanonBinOp::Le,
            lhs: Box::new(CanonExpr::Var("a".into())),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Sub,
                lhs: Box::new(CanonExpr::U64Lit(u64::MAX)),
                rhs: Box::new(CanonExpr::Var("b".into())),
            }),
        },
        accept: CanonExpr::BoolLit(true),
        ensure: CanonExpr::BinOp {
            op: CanonBinOp::Eq,
            lhs: Box::new(CanonExpr::Var("result".into())),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Add,
                lhs: Box::new(CanonExpr::Var("a".into())),
                rhs: Box::new(CanonExpr::Var("b".into())),
            }),
        },
        tie: CanonTiePolicy::Any,
    });
    fs::write(&beh_p, encode_beh_tlv(&beh)).unwrap();
    fs::write(&dep_p, encode_dep_tlv(&orig_dep)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args([
            "verify-canonical",
            "--spec",
            spec_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .expect("spawn wrela-admit verify-canonical");
    assert!(
        !out.status.success(),
        "verify-canonical MUST reject altered deploy tokens"
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn neg3_checker_self_dependency_and_cycles_rejected_fail_closed() {
    let f = build_live_fixture();

    // Case 3a: Direct self-loop on checker node.
    let mut self_loop = f.chain.clone();
    self_loop
        .nodes
        .iter_mut()
        .find(|n| n.step_id == "t4_k1_checker_binary")
        .unwrap()
        .parent_step_ids
        .push("t4_k1_checker_binary".into());
    assert!(matches!(
        validate_bootstrap_chain(&self_loop, &f.ctx),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Case 3b: Indirect cycle through VM -> Checker -> VM.
    let mut indir = f.chain.clone();
    indir
        .nodes
        .iter_mut()
        .find(|n| n.step_id == "t3_rv64_vm_semantics")
        .unwrap()
        .parent_step_ids
        .push("t4_k1_checker_binary".into());
    assert!(matches!(
        validate_bootstrap_chain(&indir, &f.ctx),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Case 3c: Checker claims to be certified by its own receipt digest.
    let mut self_cert = f.chain.clone();
    self_cert
        .nodes
        .iter_mut()
        .find(|n| n.step_id == "t4_k1_checker_binary")
        .unwrap()
        .certified_by_receipt = Some(f.checker_receipt);
    let self_cert_root = validate_bootstrap_chain(&self_cert, &f.ctx)
        .expect("chain without binding sees opaque cert digest")
        .chain_root_digest;
    let mut self_cert_bind = f.binding.clone();
    self_cert_bind.chain_root_digest = self_cert_root;
    assert!(matches!(
        validate_checker_source_binding(&self_cert, &self_cert_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Case 3d: Ancestor (VM semantics) claims to be certified by the checker's own receipt digest!
    let mut anc_cert = f.chain.clone();
    anc_cert
        .nodes
        .iter_mut()
        .find(|n| n.step_id == "t3_rv64_vm_semantics")
        .unwrap()
        .certified_by_receipt = Some(f.checker_receipt);
    let anc_root = validate_bootstrap_chain(&anc_cert, &f.ctx)
        .unwrap()
        .chain_root_digest;
    let mut anc_bind = f.binding.clone();
    anc_bind.chain_root_digest = anc_root;
    assert!(matches!(
        validate_checker_source_binding(&anc_cert, &anc_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Case 3e: Consumer receipt equals checker receipt (self-certification at binding layer).
    let mut eq_rcpt = f.binding.clone();
    eq_rcpt.consumer_receipt_digest = eq_rcpt.checker_receipt_digest;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &eq_rcpt, &f.ctx, f.expected_source),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Case 3f: Non-checker cycle between helper and VM -> CycleDetected.
    let mut cyc = f.chain.clone();
    cyc.nodes
        .iter_mut()
        .find(|n| n.step_id == "t2_helper_prooflib")
        .unwrap()
        .parent_step_ids
        .push("t3_rv64_vm_semantics".into());
    assert!(matches!(
        validate_bootstrap_chain(&cyc, &f.ctx),
        Err(BootstrapError::CycleDetected(_))
    ));
}

#[test]
fn neg4_wrong_grammar_epoch_rejected_fail_closed() {
    let f = build_live_fixture();
    let wrong_epoch = flip_first_byte(f.ctx.grammar_epoch_digest);

    // Case 4a: Wrong grammar epoch on a chain node.
    let mut bad_chain = f.chain.clone();
    bad_chain.nodes[1].grammar_epoch_digest = wrong_epoch;
    assert!(matches!(
        validate_bootstrap_chain(&bad_chain, &f.ctx),
        Err(BootstrapError::GrammarEpochMismatch(_))
    ));

    // Case 4b: Wrong grammar epoch on CheckerSourceBinding.
    let mut bad_binding = f.binding.clone();
    bad_binding.grammar_epoch_digest = wrong_epoch;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_binding, &f.ctx, f.expected_source),
        Err(BootstrapError::GrammarEpochMismatch(_))
    ));

    // Case 4c: TrustContext bumped to checker_version=2 rejects v1 chain.
    let root = repo_root();
    let v2_epoch = domain_digest(
        GRAMMAR_EPOCH_DOMAIN,
        &[
            &CANON_TLV_VERSION.to_le_bytes(),
            &2u64.to_le_bytes(),
            &fs::read(root.join("wrela/GRAMMAR.md")).unwrap(),
            &fs::read(root.join("wrela/defaults.wrela")).unwrap(),
        ],
    );
    let mut v2_ctx = f.ctx.clone();
    v2_ctx.grammar_epoch_digest = v2_epoch;
    assert!(matches!(
        validate_bootstrap_chain(&f.chain, &v2_ctx),
        Err(BootstrapError::GrammarEpochMismatch(_))
    ));
}

#[test]
fn neg5_unauthenticated_and_tampered_target_olean_cache_rejected_fail_closed() {
    let f = build_live_fixture();

    // Case 5a: Consumer Wasm target cone absent from authenticated_olean_manifests.
    let mut missing_wasm_ctx = f.ctx.clone();
    missing_wasm_ctx
        .authenticated_olean_manifests
        .remove(&f.wasm_cone_id);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &f.binding, &missing_wasm_ctx, f.expected_source),
        Err(BootstrapError::UnauthenticatedTargetCache(_, c)) if c == f.wasm_cone_id
    ));

    // Case 5b: Tampered `.olean` manifest digest on consumer binding.
    let mut tampered_binding = f.binding.clone();
    tampered_binding.consumer_olean_manifest_digest =
        flip_first_byte(tampered_binding.consumer_olean_manifest_digest);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &tampered_binding, &f.ctx, f.expected_source),
        Err(BootstrapError::UnauthenticatedTargetCache(_, c)) if c == f.wasm_cone_id
    ));

    // Case 5c: Tampered `.olean` manifest digest on checker node.
    let mut tampered_chain = f.chain.clone();
    tampered_chain.nodes[4].olean_manifest_digest =
        flip_first_byte(tampered_chain.nodes[4].olean_manifest_digest);
    assert!(matches!(
        validate_bootstrap_chain(&tampered_chain, &f.ctx),
        Err(BootstrapError::UnauthenticatedTargetCache(_, _))
    ));

    // Case 5d: Live Tier 0A `wrela-admit sync-oleans` refuses `.olean` cache inside `.lake/`.
    let root = repo_root();
    let evil_cache = root.join(".lake").join("unauthenticated_au_t3_cache");
    let out = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .env("WRELA_TCB_OLEAN_CACHE_DIR", &evil_cache)
        .args(["sync-oleans", "--root", root.to_str().unwrap()])
        .output()
        .expect("spawn wrela-admit sync-oleans");
    assert!(
        !out.status.success(),
        "wrela-admit MUST refuse unauthenticated .olean cache inside .lake/"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("refusing TCB .olean cache inside .lake/"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn trusted_basis_mismatch_and_structural_invariants_rejected() {
    let f = build_live_fixture();

    // Wrong core_kernel_id on chain node
    let mut bad_kid_chain = f.chain.clone();
    bad_kid_chain.nodes[0].core_kernel_id =
        CoreKernelId::new(flip_first_byte(f.ctx.core_kernel_id.0));
    assert!(matches!(
        validate_bootstrap_chain(&bad_kid_chain, &f.ctx),
        Err(BootstrapError::CoreKernelIdMismatch(_))
    ));

    // Wrong core_kernel_id on binding
    let mut bad_kid_bind = f.binding.clone();
    bad_kid_bind.core_kernel_id = CoreKernelId::new(flip_first_byte(f.ctx.core_kernel_id.0));
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_kid_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::CoreKernelIdMismatch(_))
    ));

    // Mutated chain root digest rejected
    let mut bad_root_bind = f.binding.clone();
    bad_root_bind.chain_root_digest = flip_first_byte(bad_root_bind.chain_root_digest);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_root_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Invalid executable byte/word consistency on CheckerBinary
    let mut bad_len = f.chain.clone();
    bad_len.nodes[4].executable_words = 100;
    bad_len.nodes[4].executable_bytes = 4;
    assert!(matches!(
        validate_bootstrap_chain(&bad_len, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Disconnected checker node not reachable from root_step_id rejected by binding
    let mut disconnected = f.chain.clone();
    let mut rogue = disconnected.nodes[4].clone();
    rogue.step_id = "t4_rogue_disconnected_checker".into();
    disconnected.nodes.push(rogue);
    let disc_root = validate_bootstrap_chain(&disconnected, &f.ctx)
        .unwrap()
        .chain_root_digest;
    let mut disc_bind = f.binding.clone();
    disc_bind.chain_root_digest = disc_root;
    disc_bind.checker_step_id = "t4_rogue_disconnected_checker".into();
    assert!(matches!(
        validate_checker_source_binding(&disconnected, &disc_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));
}

fn normalize_non_tcb_telemetry_floats(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(raw.len());
    let (mut i, mut in_str, mut esc) = (0usize, false, false);
    while i < bytes.len() {
        let c = bytes[i] as char;
        if in_str {
            out.push(c);
            if esc {
                esc = false;
            } else if c == '\\' {
                esc = true;
            } else if c == '"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if c == '"' {
            in_str = true;
            out.push(c);
            i += 1;
            continue;
        }
        if c == '.' && out.ends_with(|ch: char| ch.is_ascii_digit()) {
            i += 1;
            while i < bytes.len() && (bytes[i] as char).is_ascii_digit() {
                i += 1;
            }
            continue;
        }
        out.push(c);
        i += 1;
    }
    out
}

#[test]
fn committed_bootstrap_chain_json_validates_in_tier0a_rust_with_identical_digests() {
    let root = repo_root();
    let raw = fs::read_to_string(root.join("cas_seed/stage2/bootstrap_chain.json"))
        .expect("committed cas_seed/stage2/bootstrap_chain.json must exist");
    let doc =
        parse_json(&normalize_non_tcb_telemetry_floats(&raw)).expect("parse bootstrap_chain.json");
    let ids = doc.req_object("identities").unwrap();
    let live_kid = core_kernel_identity_digest(&root).unwrap();
    assert_eq!(ids.req_str("core_kernel_id").unwrap(), live_kid.to_hex());

    let live_grammar_epoch = domain_digest(
        GRAMMAR_EPOCH_DOMAIN,
        &[
            &CANON_TLV_VERSION.to_le_bytes(),
            &CANON_CHECKER_VERSION.to_le_bytes(),
            &fs::read(root.join("wrela/GRAMMAR.md")).unwrap(),
            &fs::read(root.join("wrela/defaults.wrela")).unwrap(),
        ],
    );
    assert_eq!(
        ids.req_str("grammar_epoch_digest").unwrap(),
        live_grammar_epoch.to_hex()
    );

    let parse_kind = |s: &str| match s {
        "InitialTrustedBasis" => BootstrapStepKind::InitialTrustedBasis,
        "GrammarEpoch" => BootstrapStepKind::GrammarEpoch,
        "HelperProoflib" => BootstrapStepKind::HelperProoflib,
        "VmAndSemantics" => BootstrapStepKind::VmAndSemantics,
        "CheckerBinary" => BootstrapStepKind::CheckerBinary,
        "SourceEvidenceConsumer" => BootstrapStepKind::SourceEvidenceConsumer,
        other => panic!("unexpected step kind: {other}"),
    };
    let str_vec = |v: &wrela_admit::json::JsonValue, k: &str| -> Vec<String> {
        v.req_array(k)
            .unwrap()
            .iter()
            .map(|x| x.as_str().unwrap().to_string())
            .collect()
    };

    let ch_obj = doc.req_object("bootstrap_chain").unwrap();
    let mut manifests = BTreeMap::new();
    let mut nodes = Vec::new();
    for n in ch_obj.req_array("nodes").unwrap() {
        let cone =
            TargetConeId::new(Digest::from_hex(n.req_str("target_cone_id").unwrap()).unwrap());
        let mf = Digest::from_hex(n.req_str("olean_manifest_digest").unwrap()).unwrap();
        manifests.insert(cone, mf);
        let cert = n
            .get("certified_by_receipt")
            .and_then(|v| v.as_str())
            .map(|s| Digest::from_hex(s).unwrap());
        nodes.push(BootstrapNode {
            step_id: n.req_str("step_id").unwrap().into(),
            kind: parse_kind(n.req_str("kind").unwrap()),
            parent_step_ids: str_vec(n, "parent_step_ids"),
            artifact_sha256: Digest::from_hex(n.req_str("artifact_sha256").unwrap()).unwrap(),
            core_kernel_id: CoreKernelId::new(
                Digest::from_hex(n.req_str("core_kernel_id").unwrap()).unwrap(),
            ),
            target_cone_id: cone,
            target_modules: str_vec(n, "target_modules"),
            grammar_epoch_digest: Digest::from_hex(n.req_str("grammar_epoch_digest").unwrap())
                .unwrap(),
            olean_manifest_digest: mf,
            cost_bound: CostBound::parse(n.req_str("cost_bound_csv").unwrap()).unwrap(),
            executable_words: n.req_u64("executable_words").unwrap(),
            executable_bytes: n.req_u64("executable_bytes").unwrap(),
            certified_by_receipt: cert,
        });
    }
    let chain = BootstrapProvenanceChain {
        root_step_id: ch_obj.req_str("root_step_id").unwrap().into(),
        nodes,
    };

    let b = doc.req_object("checker_source_binding").unwrap();
    let consumer_cone =
        TargetConeId::new(Digest::from_hex(b.req_str("consumer_target_cone_id").unwrap()).unwrap());
    let consumer_mf =
        Digest::from_hex(b.req_str("consumer_olean_manifest_digest").unwrap()).unwrap();
    manifests.insert(consumer_cone, consumer_mf);
    let source_tokens: SourceTokens = (
        Digest::from_hex(b.req_str("source_sha256").unwrap()).unwrap(),
        BehaviorId::from_hex(b.req_str("behavior_id").unwrap()).unwrap(),
        DeployId::from_hex(b.req_str("deploy_id").unwrap()).unwrap(),
        Digest::from_hex(b.req_str("deploy_tokens_digest").unwrap()).unwrap(),
    );
    let binding = CheckerSourceBinding {
        chain_root_digest: Digest::from_hex(b.req_str("chain_root_digest").unwrap()).unwrap(),
        checker_step_id: b.req_str("checker_step_id").unwrap().into(),
        checker_receipt_digest: Digest::from_hex(b.req_str("checker_receipt_digest").unwrap())
            .unwrap(),
        consumer_receipt_digest: Digest::from_hex(b.req_str("consumer_receipt_digest").unwrap())
            .unwrap(),
        source_tokens,
        core_kernel_id: CoreKernelId::new(
            Digest::from_hex(b.req_str("core_kernel_id").unwrap()).unwrap(),
        ),
        grammar_epoch_digest: Digest::from_hex(b.req_str("grammar_epoch_digest").unwrap()).unwrap(),
        consumer_target_cone_id: consumer_cone,
        consumer_modules: str_vec(b, "consumer_modules"),
        consumer_olean_manifest_digest: consumer_mf,
    };
    let ctx = TrustContext {
        core_kernel_id: live_kid,
        grammar_epoch_digest: live_grammar_epoch,
        authenticated_olean_manifests: manifests,
    };

    let cl = validate_checker_source_binding(&chain, &binding, &ctx, source_tokens)
        .expect("Tier 0A Rust must validate committed bootstrap_chain.json");
    assert_eq!(
        cl.chain_root_digest.to_hex(),
        ids.req_str("chain_root_digest").unwrap(),
        "Rust Tier 0A chain_root_digest must match committed bootstrap_chain.json byte-for-byte"
    );
    assert!(cl.rv64_bootstrap_provenance);
    assert!(cl.target_cones.contains(&TargetConeId::empty()));
    assert!(cl.target_cones.contains(&consumer_cone));
    assert_eq!(
        cl.target_modules.iter().cloned().collect::<Vec<_>>(),
        vec![
            "WrelaTargets.Isa.Wasm".to_string(),
            "WrelaTargets.Isa.WasmTarget".to_string(),
        ]
    );
    let cone_doc = doc.req_object("wasm_via_rv64_full_trusted_cone").unwrap();
    assert_eq!(
        cl.topological_order,
        str_vec(cone_doc, "topological_step_order")
    );
}
