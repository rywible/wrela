//! Tier 0A bootstrap provenance & checker-to-source binding test suite (`AU-T3`).

use std::collections::{BTreeMap, BTreeSet};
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
use wrela_admit::cas::{
    AdmissionReceipt, CompositionStyle, ControlStyle, CostBound, IsaProfile, NicheKey, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, ReuseBucket, SizeBucket, TargetDescriptor,
};
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, compute_target_cone_identity, core_kernel_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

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

fn wasm_cost_bound() -> CostBound {
    CostBound::parse("0,11,0,3,0,2,0,0").unwrap()
}

fn unit_cost_bound() -> CostBound {
    CostBound::parse("0,1,0,0,1,0,1,0,0,1,0,1,0,0,1,0,1,0,0,1").unwrap()
}

fn six_kernel_names() -> Vec<String> {
    vec![
        "lean4_export".into(),
        "lean4checker".into(),
        "nanoda".into(),
        "lean4lean".into(),
        "tc_rust".into(),
        "tc_ocaml".into(),
    ]
}

fn compute_deploy_tokens_digest(
    checker_version: u64,
    target: &str,
    source_sha256: Digest,
    behavior_id: BehaviorId,
    deploy_id: DeployId,
) -> Digest {
    domain_digest(
        DEPLOY_TOKENS_DOMAIN,
        &[
            &checker_version.to_le_bytes(),
            target.as_bytes(),
            source_sha256.as_bytes(),
            behavior_id.as_bytes(),
            deploy_id.as_bytes(),
        ],
    )
}

#[allow(clippy::too_many_arguments)]
fn make_checker_receipt(
    core_kid: CoreKernelId,
    artifact_sha256: Digest,
    artifact_len: u64,
    target_cone_id: TargetConeId,
    target_modules: Vec<String>,
    cost_bound: CostBound,
    kind: ReceiptKind,
    sandboxed: bool,
    kernels_ok: u64,
    kernels_total: u64,
    kernel_names: Vec<String>,
) -> AdmissionReceipt {
    let niche = NicheKey {
        control_style: ControlStyle::Branching,
        isa_profile: IsaProfile::Rv64IM,
        size_bucket: SizeBucket::Large,
        reuse_bucket: ReuseBucket::Standalone,
        composition_style: CompositionStyle::Standalone,
    };
    let body = ReceiptBody::executable_rv64(
        kind,
        None,
        None,
        TargetDescriptor::rv64im_default(),
        artifact_sha256,
        artifact_len,
        0,
        core_kid,
        target_cone_id,
        target_modules,
        "root".into(),
        sandboxed,
        None,
        Some(sha256(b"k1-challenge-export")),
        Some(sha256(b"k1-proof-export")),
        Some(sha256(b"k1-solution-lean")),
        vec![],
        cost_bound,
        1,
        1,
        CompositionStyle::Standalone,
        niche,
        kernels_ok,
        kernels_total,
        kernel_names,
        None,
        None,
        None,
    );
    AdmissionReceipt::new(
        body,
        ReceiptTelemetry {
            wall_time_ms: 100,
            recorded_unix_secs: 1_700_000_000,
        },
    )
}

#[allow(clippy::too_many_arguments)]
fn make_wasm_consumer_receipt(
    core_kid: CoreKernelId,
    source_sha256: Digest,
    behavior_id: BehaviorId,
    deploy_id: DeployId,
    target_cone_id: TargetConeId,
    target_modules: Vec<String>,
    kind: ReceiptKind,
    sandboxed: bool,
    kernels_ok: u64,
    kernels_total: u64,
    kernel_names: Vec<String>,
) -> AdmissionReceipt {
    let niche = NicheKey {
        control_style: ControlStyle::Branching,
        isa_profile: IsaProfile::WasmInt,
        size_bucket: SizeBucket::Tiny,
        reuse_bucket: ReuseBucket::Standalone,
        composition_style: CompositionStyle::Standalone,
    };
    let body = ReceiptBody::executable(
        kind,
        Some(behavior_id),
        Some(deploy_id),
        TargetDescriptor::wasm_int_default(),
        sha256(b"smoke-add-u64-wasm-bytes"),
        107,
        0,
        core_kid,
        target_cone_id,
        target_modules,
        "root".into(),
        sandboxed,
        Some(source_sha256),
        Some(sha256(b"wasm-challenge-export")),
        Some(sha256(b"wasm-proof-export")),
        Some(sha256(b"wasm-solution-lean")),
        vec![],
        wasm_cost_bound(),
        1,
        1,
        CompositionStyle::Standalone,
        niche,
        kernels_ok,
        kernels_total,
        kernel_names,
        Some("canonical_only".into()),
        Some(CANON_CHECKER_VERSION),
        None,
    );
    AdmissionReceipt::new(
        body,
        ReceiptTelemetry {
            wall_time_ms: 50,
            recorded_unix_secs: 1_700_000_001,
        },
    )
}

struct LiveFixture {
    chain: BootstrapProvenanceChain,
    ctx: TrustContext,
    binding: CheckerSourceBinding,
    expected_source: SourceTokens,
    wasm_cone_id: TargetConeId,
    wasm_modules: Vec<String>,
    wasm_olean_manifest: Digest,
    checker_receipt: AdmissionReceipt,
    consumer_receipt: AdmissionReceipt,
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
            executable_words: 997,
            executable_bytes: 997 * 4,
            certified_by_receipt: None,
        },
    ];

    let chain = BootstrapProvenanceChain {
        root_step_id: "t4_k1_checker_binary".into(),
        nodes,
    };

    // Canonical smoke_add_u64 Wasm application source & deploy tokens
    let wasm_spec_bytes =
        fs::read(root.join("cas_seed/targets/wasm/smoke/smoke_add_u64.wrela")).unwrap();
    let wasm_spec_sha = sha256(&wasm_spec_bytes);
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
    let deploy_tokens_digest =
        compute_deploy_tokens_digest(CANON_CHECKER_VERSION, "wasm_int", wasm_spec_sha, bid, did);
    let source_tokens: SourceTokens = (wasm_spec_sha, bid, did, deploy_tokens_digest);

    let checker_receipt = make_checker_receipt(
        core_kid,
        k1_gen_sha,
        997 * 4,
        core_cone,
        vec![],
        k1_cost_bound(),
        ReceiptKind::CheckerAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );
    let consumer_receipt = make_wasm_consumer_receipt(
        core_kid,
        wasm_spec_sha,
        bid,
        did,
        wasm_cone.target_cone_id,
        wasm_cone.modules.clone(),
        ReceiptKind::AppAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );

    let mut manifests = BTreeMap::new();
    manifests.insert(core_cone, core_olean_manifest);
    manifests.insert(wasm_cone.target_cone_id, wasm_olean_manifest);

    let mut auth_cones = BTreeMap::new();
    auth_cones.insert(
        wasm_cone.target_cone_id,
        wasm_cone.modules.iter().cloned().collect::<BTreeSet<_>>(),
    );

    let mut auth_receipts = BTreeMap::new();
    auth_receipts.insert(checker_receipt.receipt_id, checker_receipt.clone());
    auth_receipts.insert(consumer_receipt.receipt_id, consumer_receipt.clone());

    let ctx = TrustContext {
        core_kernel_id: core_kid,
        grammar_epoch_digest: grammar_epoch,
        authenticated_olean_manifests: manifests,
        authenticated_target_cones: auth_cones,
        authenticated_receipts: auth_receipts,
    };

    let closure = validate_bootstrap_chain(&chain, &ctx).expect("baseline bootstrap chain valid");

    let binding = CheckerSourceBinding {
        chain_root_digest: closure.chain_root_digest,
        checker_step_id: "t4_k1_checker_binary".into(),
        checker_receipt_digest: checker_receipt.receipt_id,
        consumer_receipt_digest: consumer_receipt.receipt_id,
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
        wasm_olean_manifest,
        checker_receipt,
        consumer_receipt,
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
fn issue1_real_admission_receipt_attestation_quorum_sandbox_and_spoof_rejection() {
    let f = build_live_fixture();

    // 1a. Fabricated opaque digests ([0xAA; 32]) rejected fail-closed (both checker and consumer).
    let opaque = Digest([0xAA; 32]);
    let mut bad_chk = f.binding.clone();
    bad_chk.checker_receipt_digest = opaque;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_chk, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));
    let mut bad_cons = f.binding.clone();
    bad_cons.consumer_receipt_digest = opaque;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &bad_cons, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // 1b. 5/6 kernels rejected on BOTH checker and consumer receipts (and 6/7 partial fail, and dup kernel names).
    let chk_5of6 = make_checker_receipt(
        f.ctx.core_kernel_id,
        f.chain.nodes[4].artifact_sha256,
        997 * 4,
        TargetConeId::empty(),
        vec![],
        k1_cost_bound(),
        ReceiptKind::CheckerAdmission,
        true,
        5,
        6,
        six_kernel_names()[..5].to_vec(),
    );
    let mut ctx_5of6 = f.ctx.clone();
    ctx_5of6
        .authenticated_receipts
        .insert(chk_5of6.receipt_id, chk_5of6.clone());
    let mut b_5of6 = f.binding.clone();
    b_5of6.checker_receipt_digest = chk_5of6.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_5of6, &ctx_5of6, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let cons_5of5 = make_wasm_consumer_receipt(
        f.ctx.core_kernel_id,
        f.expected_source.0,
        f.expected_source.1,
        f.expected_source.2,
        f.wasm_cone_id,
        f.wasm_modules.clone(),
        ReceiptKind::AppAdmission,
        true,
        5,
        5,
        six_kernel_names()[..5].to_vec(),
    );
    let mut ctx_c5 = f.ctx.clone();
    ctx_c5
        .authenticated_receipts
        .insert(cons_5of5.receipt_id, cons_5of5.clone());
    let mut b_c5 = f.binding.clone();
    b_c5.consumer_receipt_digest = cons_5of5.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_c5, &ctx_c5, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let chk_dup_names = make_checker_receipt(
        f.ctx.core_kernel_id,
        f.chain.nodes[4].artifact_sha256,
        997 * 4,
        TargetConeId::empty(),
        vec![],
        k1_cost_bound(),
        ReceiptKind::CheckerAdmission,
        true,
        6,
        6,
        vec!["lean4_export".into(); 6],
    );
    let mut ctx_dn = f.ctx.clone();
    ctx_dn
        .authenticated_receipts
        .insert(chk_dup_names.receipt_id, chk_dup_names.clone());
    let mut b_dn = f.binding.clone();
    b_dn.checker_receipt_digest = chk_dup_names.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_dn, &ctx_dn, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // 1c. `sandboxed = false` rejected on both checker and consumer receipts.
    let unsandboxed_chk = make_checker_receipt(
        f.ctx.core_kernel_id,
        f.chain.nodes[4].artifact_sha256,
        997 * 4,
        TargetConeId::empty(),
        vec![],
        k1_cost_bound(),
        ReceiptKind::CheckerAdmission,
        false,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_us = f.ctx.clone();
    ctx_us
        .authenticated_receipts
        .insert(unsandboxed_chk.receipt_id, unsandboxed_chk.clone());
    let mut b_us = f.binding.clone();
    b_us.checker_receipt_digest = unsandboxed_chk.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_us, &ctx_us, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let unsandboxed_cons = make_wasm_consumer_receipt(
        f.ctx.core_kernel_id,
        f.expected_source.0,
        f.expected_source.1,
        f.expected_source.2,
        f.wasm_cone_id,
        f.wasm_modules.clone(),
        ReceiptKind::AppAdmission,
        false,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_usc = f.ctx.clone();
    ctx_usc
        .authenticated_receipts
        .insert(unsandboxed_cons.receipt_id, unsandboxed_cons.clone());
    let mut b_usc = f.binding.clone();
    b_usc.consumer_receipt_digest = unsandboxed_cons.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_usc, &ctx_usc, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // 1d. Wrong ReceiptKind (`CompilerAdmission` or `AppAdmission` as checker; `CheckerAdmission` as consumer).
    let wrong_kind_chk = make_checker_receipt(
        f.ctx.core_kernel_id,
        f.chain.nodes[4].artifact_sha256,
        997 * 4,
        TargetConeId::empty(),
        vec![],
        k1_cost_bound(),
        ReceiptKind::CompilerAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_wk = f.ctx.clone();
    ctx_wk
        .authenticated_receipts
        .insert(wrong_kind_chk.receipt_id, wrong_kind_chk.clone());
    let mut b_wk = f.binding.clone();
    b_wk.checker_receipt_digest = wrong_kind_chk.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_wk, &ctx_wk, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let wrong_kind_cons = make_checker_receipt(
        f.ctx.core_kernel_id,
        sha256(b"other-checker"),
        997 * 4,
        TargetConeId::empty(),
        vec![],
        k1_cost_bound(),
        ReceiptKind::CheckerAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_wkc = f.ctx.clone();
    ctx_wkc
        .authenticated_receipts
        .insert(wrong_kind_cons.receipt_id, wrong_kind_cons.clone());
    let mut b_wkc = f.binding.clone();
    b_wkc.consumer_receipt_digest = wrong_kind_cons.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_wkc, &ctx_wkc, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // 1e. Tampered receipt body without recomputing `receipt_id` (and map key mismatch).
    let mut ctx_tamp = f.ctx.clone();
    let mut tampered = f.checker_receipt.clone();
    tampered.body.artifact_len += 4;
    ctx_tamp
        .authenticated_receipts
        .insert(f.checker_receipt.receipt_id, tampered);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &f.binding, &ctx_tamp, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // 1f. Receipt with stale `core_kernel_id` (re-hashed validly) rejected with CoreKernelIdMismatch.
    let stale_chk = make_checker_receipt(
        CoreKernelId::new(flip_first_byte(f.ctx.core_kernel_id.0)),
        f.chain.nodes[4].artifact_sha256,
        997 * 4,
        TargetConeId::empty(),
        vec![],
        k1_cost_bound(),
        ReceiptKind::CheckerAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_stale = f.ctx.clone();
    ctx_stale
        .authenticated_receipts
        .insert(stale_chk.receipt_id, stale_chk.clone());
    let mut b_stale = f.binding.clone();
    b_stale.checker_receipt_digest = stale_chk.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_stale, &ctx_stale, f.expected_source),
        Err(BootstrapError::CoreKernelIdMismatch(_))
    ));

    // 1g. Mismatched checker receipt `cost_bound` / `artifact_len` / `artifact_sha256` rejected.
    let wrong_cost_chk = make_checker_receipt(
        f.ctx.core_kernel_id,
        f.chain.nodes[4].artifact_sha256,
        997 * 4,
        TargetConeId::empty(),
        vec![],
        unit_cost_bound(),
        ReceiptKind::CheckerAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_wc = f.ctx.clone();
    ctx_wc
        .authenticated_receipts
        .insert(wrong_cost_chk.receipt_id, wrong_cost_chk.clone());
    let mut b_wc = f.binding.clone();
    b_wc.checker_receipt_digest = wrong_cost_chk.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_wc, &ctx_wc, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // 1h. Consumer receipt with different `deploy_id` than binding+expected -> DeployTokenMismatch.
    let diff_dep_cons = make_wasm_consumer_receipt(
        f.ctx.core_kernel_id,
        f.expected_source.0,
        f.expected_source.1,
        DeployId::new(flip_first_byte(f.expected_source.2.0)),
        f.wasm_cone_id,
        f.wasm_modules.clone(),
        ReceiptKind::AppAdmission,
        true,
        6,
        6,
        six_kernel_names(),
    );
    let mut ctx_dd = f.ctx.clone();
    ctx_dd
        .authenticated_receipts
        .insert(diff_dep_cons.receipt_id, diff_dep_cons.clone());
    let mut b_dd = f.binding.clone();
    b_dd.consumer_receipt_digest = diff_dep_cons.receipt_id;
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &b_dd, &ctx_dd, f.expected_source),
        Err(BootstrapError::DeployTokenMismatch(_))
    ));

    // 1i. Wasm consumer tries to spoof t3/t4 `target_cone_id = wasm_cone_id` to hide RV64 bootstrap!
    //     Even with matching `wasm_modules` and `wasm_olean_manifest`, binding against the real K1
    //     CheckerAdmission receipt (which binds `TargetConeId::empty()`) MUST fail closed!
    let mut spoof_chain = f.chain.clone();
    for n in &mut spoof_chain.nodes {
        if n.step_id == "t3_rv64_vm_semantics" || n.step_id == "t4_k1_checker_binary" {
            n.target_cone_id = f.wasm_cone_id;
            n.target_modules = f.wasm_modules.clone();
            n.olean_manifest_digest = f.wasm_olean_manifest;
        }
    }
    let spoof_cl = validate_bootstrap_chain(&spoof_chain, &f.ctx)
        .expect("standalone chain with consistent wasm cone hashes");
    assert!(!spoof_cl.rv64_bootstrap_provenance);
    let mut spoof_bind = f.binding.clone();
    spoof_bind.chain_root_digest = spoof_cl.chain_root_digest;
    assert!(matches!(
        validate_checker_source_binding(&spoof_chain, &spoof_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));
}

#[test]
fn issue2_dag_stage_ordering_reachability_and_root_kind_probes() {
    let f = build_live_fixture();

    // Probe 1a (acyclic later-stage parent): GrammarEpoch (2) -> HelperProoflib (3) -> InitialTrustedBasis (1).
    let mut later_stage = f.chain.clone();
    for n in &mut later_stage.nodes {
        if n.step_id == "t1_grammar_epoch" {
            n.parent_step_ids = vec!["t2_helper_prooflib".into()];
        } else if n.step_id == "t2_helper_prooflib" {
            n.parent_step_ids = vec!["t0_initial_trusted_basis".into()];
        } else if n.step_id == "t3_rv64_vm_semantics" {
            n.parent_step_ids = vec!["t1_grammar_epoch".into()];
        }
    }
    assert!(matches!(
        validate_bootstrap_chain(&later_stage, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 1a (checker depending on later-stage SourceEvidenceConsumer without cycle) -> CheckerSelfDependency.
    let mut chk_dep_cons = f.chain.clone();
    let mut cons_node = chk_dep_cons.nodes[3].clone();
    cons_node.step_id = "t5_premature_consumer".into();
    cons_node.kind = BootstrapStepKind::SourceEvidenceConsumer;
    cons_node.parent_step_ids = vec!["t3_rv64_vm_semantics".into()];
    cons_node.artifact_sha256 = sha256(b"premature-consumer");
    chk_dep_cons.nodes.push(cons_node);
    chk_dep_cons.nodes[4]
        .parent_step_ids
        .push("t5_premature_consumer".into());
    assert!(matches!(
        validate_bootstrap_chain(&chk_dep_cons, &f.ctx),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Probe 1b (acyclic same-stage parent): HelperProoflib_2 (3) -> HelperProoflib_1 (3).
    let mut same_stage = f.chain.clone();
    let mut h2 = same_stage.nodes[2].clone();
    h2.step_id = "t2b_helper_prooflib_2".into();
    h2.parent_step_ids = vec!["t2_helper_prooflib".into()];
    h2.artifact_sha256 = sha256(b"helper-2");
    same_stage.nodes.push(h2);
    same_stage.nodes[3]
        .parent_step_ids
        .push("t2b_helper_prooflib_2".into());
    assert!(matches!(
        validate_bootstrap_chain(&same_stage, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 2a (disconnected extra HelperProoflib node) rejected fail-closed by validate_bootstrap_chain itself!
    let mut extra_node = f.chain.clone();
    let mut orphan = extra_node.nodes[2].clone();
    orphan.step_id = "t2_orphan_helper".into();
    orphan.artifact_sha256 = sha256(b"orphan-helper");
    extra_node.nodes.push(orphan);
    assert!(matches!(
        validate_bootstrap_chain(&extra_node, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 2b (disconnected rogue CheckerBinary subgraph) rejected fail-closed by validate_bootstrap_chain itself!
    let mut rogue_sub = f.chain.clone();
    let mut rogue = rogue_sub.nodes[4].clone();
    rogue.step_id = "t4_rogue_disconnected_checker".into();
    rogue.artifact_sha256 = sha256(b"rogue-checker");
    rogue_sub.nodes.push(rogue);
    assert!(matches!(
        validate_bootstrap_chain(&rogue_sub, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 2c-1: root_step_id pointing to VmAndSemantics (non-terminal stage) rejected fail-closed.
    let mut vm_root = f.chain.clone();
    vm_root
        .nodes
        .retain(|n| n.step_id != "t4_k1_checker_binary");
    vm_root.root_step_id = "t3_rv64_vm_semantics".into();
    assert!(matches!(
        validate_bootstrap_chain(&vm_root, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 2c-2: root_step_id is SourceEvidenceConsumer with NO CheckerBinary ancestor -> MissingIntermediate.
    let mut no_chk_cons = vm_root.clone();
    let mut cnode = no_chk_cons.nodes[3].clone();
    cnode.step_id = "t5_consumer_no_checker".into();
    cnode.kind = BootstrapStepKind::SourceEvidenceConsumer;
    cnode.parent_step_ids = vec!["t3_rv64_vm_semantics".into()];
    cnode.artifact_sha256 = sha256(b"consumer-no-checker");
    no_chk_cons.nodes.push(cnode);
    no_chk_cons.root_step_id = "t5_consumer_no_checker".into();
    assert!(matches!(
        validate_bootstrap_chain(&no_chk_cons, &f.ctx),
        Err(BootstrapError::MissingIntermediate(_))
    ));

    // Positive complement for 2c: SourceEvidenceConsumer root WITH CheckerBinary ancestor succeeds!
    let mut valid_cons_root = f.chain.clone();
    let mut cnode_ok = valid_cons_root.nodes[3].clone();
    cnode_ok.step_id = "t5_wasm_consumer".into();
    cnode_ok.kind = BootstrapStepKind::SourceEvidenceConsumer;
    cnode_ok.parent_step_ids = vec!["t4_k1_checker_binary".into()];
    cnode_ok.artifact_sha256 = f.consumer_receipt.body.artifact_sha256;
    cnode_ok.target_cone_id = f.wasm_cone_id;
    cnode_ok.target_modules = f.wasm_modules.clone();
    cnode_ok.olean_manifest_digest = f.wasm_olean_manifest;
    cnode_ok.certified_by_receipt = Some(f.consumer_receipt.receipt_id);
    valid_cons_root.nodes.push(cnode_ok);
    valid_cons_root.root_step_id = "t5_wasm_consumer".into();
    let cl_cons = validate_bootstrap_chain(&valid_cons_root, &f.ctx)
        .expect("SourceEvidenceConsumer root backed by CheckerBinary must succeed");
    let mut bind_cons = f.binding.clone();
    bind_cons.chain_root_digest = cl_cons.chain_root_digest;
    let bound_cons = validate_checker_source_binding(
        &valid_cons_root,
        &bind_cons,
        &f.ctx,
        f.expected_source,
    )
    .expect("binding against SourceEvidenceConsumer root with CheckerBinary ancestor must succeed");
    assert!(bound_cons.rv64_bootstrap_provenance);
    assert_eq!(
        bound_cons.topological_order.last().unwrap(),
        "t5_wasm_consumer"
    );
}

#[test]
fn issue3_permutation_invariance_duplicate_rejection_and_probe6_domain_separation() {
    let f = build_live_fixture();
    let base_cl = validate_bootstrap_chain(&f.chain, &f.ctx).unwrap();

    // Probe 3a: Permuting parent_step_ids on t3 AND on a diamond DAG with unordered sibling helpers
    // yields IDENTICAL topological_order and chain_root_digest.
    let mut perm_parents = f.chain.clone();
    perm_parents.nodes[3].parent_step_ids.reverse();
    let perm_cl = validate_bootstrap_chain(&perm_parents, &f.ctx).unwrap();
    assert_eq!(perm_cl.topological_order, base_cl.topological_order);
    assert_eq!(perm_cl.chain_root_digest, base_cl.chain_root_digest);

    // Diamond DAG with two independent HelperProoflib siblings (h_a, h_b) in both orders.
    let mut diam_a = f.chain.clone();
    let mut h_b = diam_a.nodes[2].clone();
    h_b.step_id = "t2_helper_z_second".into();
    h_b.artifact_sha256 = sha256(b"helper-second-sibling");
    diam_a.nodes.push(h_b);
    diam_a.nodes[3].parent_step_ids = vec![
        "t0_initial_trusted_basis".into(),
        "t2_helper_prooflib".into(),
        "t2_helper_z_second".into(),
    ];
    let mut diam_b = diam_a.clone();
    diam_b.nodes.reverse();
    diam_b
        .nodes
        .iter_mut()
        .find(|n| n.step_id == "t3_rv64_vm_semantics")
        .unwrap()
        .parent_step_ids = vec![
        "t2_helper_z_second".into(),
        "t0_initial_trusted_basis".into(),
        "t2_helper_prooflib".into(),
    ];
    let da_cl = validate_bootstrap_chain(&diam_a, &f.ctx).unwrap();
    let db_cl = validate_bootstrap_chain(&diam_b, &f.ctx).unwrap();
    assert_eq!(da_cl.topological_order, db_cl.topological_order);
    assert_eq!(da_cl.chain_root_digest, db_cl.chain_root_digest);

    // Probe 3b: Permuting target_modules on a non-empty-cone node AND consumer_modules on binding
    // yields IDENTICAL chain_root_digest and TrustedConeClosure.
    let mut mod_chain_a = f.chain.clone();
    let mut cnode = mod_chain_a.nodes[3].clone();
    cnode.step_id = "t5_wasm_consumer".into();
    cnode.kind = BootstrapStepKind::SourceEvidenceConsumer;
    cnode.parent_step_ids = vec!["t4_k1_checker_binary".into()];
    cnode.artifact_sha256 = f.consumer_receipt.body.artifact_sha256;
    cnode.target_cone_id = f.wasm_cone_id;
    cnode.target_modules = f.wasm_modules.clone();
    cnode.olean_manifest_digest = f.wasm_olean_manifest;
    mod_chain_a.nodes.push(cnode);
    mod_chain_a.root_step_id = "t5_wasm_consumer".into();

    let mut mod_chain_b = mod_chain_a.clone();
    mod_chain_b
        .nodes
        .last_mut()
        .unwrap()
        .target_modules
        .reverse();
    assert_ne!(
        mod_chain_a.nodes.last().unwrap().target_modules,
        mod_chain_b.nodes.last().unwrap().target_modules
    );
    let ma_cl = validate_bootstrap_chain(&mod_chain_a, &f.ctx).unwrap();
    let mb_cl = validate_bootstrap_chain(&mod_chain_b, &f.ctx).unwrap();
    assert_eq!(ma_cl.chain_root_digest, mb_cl.chain_root_digest);
    assert_eq!(ma_cl.target_modules, mb_cl.target_modules);

    let mut perm_bind = f.binding.clone();
    perm_bind.consumer_modules.reverse();
    assert_ne!(perm_bind.consumer_modules, f.binding.consumer_modules);
    let pb_cl = validate_checker_source_binding(&f.chain, &perm_bind, &f.ctx, f.expected_source)
        .expect("reversed consumer_modules must validate identically");
    let orig_bound =
        validate_checker_source_binding(&f.chain, &f.binding, &f.ctx, f.expected_source).unwrap();
    assert_eq!(pb_cl, orig_bound);

    // Probe 3c: Duplicate entries in parent_step_ids, target_modules, AND consumer_modules rejected!
    let mut dup_parents = f.chain.clone();
    dup_parents.nodes[1]
        .parent_step_ids
        .push("t0_initial_trusted_basis".into());
    assert!(matches!(
        validate_bootstrap_chain(&dup_parents, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let mut dup_tmods = mod_chain_a.clone();
    let first_mod = dup_tmods.nodes.last().unwrap().target_modules[0].clone();
    dup_tmods
        .nodes
        .last_mut()
        .unwrap()
        .target_modules
        .push(first_mod);
    assert!(matches!(
        validate_bootstrap_chain(&dup_tmods, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let mut dup_cmods = f.binding.clone();
    let first_cm = dup_cmods.consumer_modules[0].clone();
    dup_cmods.consumer_modules.push(first_cm);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &dup_cmods, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 6: Structural tag byte `0x02` + le64(node_count) prevents ANY collision with
    // `domain_digest(BOOTSTRAP_CHAIN_DOMAIN, ...)` (which only ever emits `0x01` length-prefixed items).
    // Independently verify exact preimage framing (including the `0x02` separator byte) and verify
    // non-collision against `domain_digest(BOOTSTRAP_CHAIN_DOMAIN, &[root, ...])`.
    let mut h_manual = Hasher::new();
    h_manual.update_domain(BOOTSTRAP_CHAIN_DOMAIN);
    h_manual.update_len_prefixed(f.chain.root_step_id.as_bytes());
    h_manual.update(&[0x02]);
    h_manual.update(&(base_cl.topological_order.len() as u64).to_le_bytes());
    let mut node_stream = Vec::new();
    for sid in &base_cl.topological_order {
        let n = f.chain.nodes.iter().find(|x| &x.step_id == sid).unwrap();
        let mut h_chk = Hasher::new();
        let ps: BTreeSet<&str> = n.parent_step_ids.iter().map(String::as_str).collect();
        let ms: BTreeSet<&str> = n.target_modules.iter().map(String::as_str).collect();
        let mut chunk = Vec::new();
        chunk.extend_from_slice(&[n.kind as u8, u8::from(n.certified_by_receipt.is_some())]);
        chunk.extend_from_slice(n.artifact_sha256.as_bytes());
        chunk.extend_from_slice(n.core_kernel_id.0.as_bytes());
        chunk.extend_from_slice(n.target_cone_id.0.as_bytes());
        chunk.extend_from_slice(n.grammar_epoch_digest.as_bytes());
        chunk.extend_from_slice(n.olean_manifest_digest.as_bytes());
        chunk.extend_from_slice(&n.executable_words.to_le_bytes());
        chunk.extend_from_slice(&n.executable_bytes.to_le_bytes());
        for lp in [n.step_id.as_bytes(), n.cost_bound.to_csv().as_bytes()] {
            chunk.push(0x01);
            chunk.extend_from_slice(&(lp.len() as u64).to_be_bytes());
            chunk.extend_from_slice(lp);
        }
        for set in [&ps, &ms] {
            chunk.extend_from_slice(&(set.len() as u64).to_le_bytes());
            for s in set {
                chunk.push(0x01);
                chunk.extend_from_slice(&(s.len() as u64).to_be_bytes());
                chunk.extend_from_slice(s.as_bytes());
            }
        }
        if let Some(c) = n.certified_by_receipt {
            chunk.extend_from_slice(c.as_bytes());
        }
        let _ = &mut h_chk;
        node_stream.extend_from_slice(&chunk);
    }
    h_manual.update(&node_stream);
    assert_eq!(
        h_manual.finalize(),
        base_cl.chain_root_digest,
        "manual 0x02-tagged canonical stream must match chain_root_digest byte-for-byte"
    );
    // Attempt the Probe 6 domain_digest collision against the exact same domain + root + node_stream:
    assert_ne!(
        domain_digest(
            BOOTSTRAP_CHAIN_DOMAIN,
            &[f.chain.root_step_id.as_bytes(), &node_stream]
        ),
        base_cl.chain_root_digest
    );
    let mut with_tag = vec![0x02];
    with_tag.extend_from_slice(&(base_cl.topological_order.len() as u64).to_le_bytes());
    with_tag.extend_from_slice(&node_stream);
    assert_ne!(
        domain_digest(
            BOOTSTRAP_CHAIN_DOMAIN,
            &[f.chain.root_step_id.as_bytes(), &with_tag]
        ),
        base_cl.chain_root_digest
    );
    assert_ne!(
        domain_digest(BOOTSTRAP_CHAIN_DOMAIN, &[f.chain.root_step_id.as_bytes()]),
        base_cl.chain_root_digest
    );
}

#[test]
fn issue4_target_modules_and_target_cone_validation_probes() {
    let f = build_live_fixture();

    // Probe 4a-1: Empty target_cone_id with non-empty target_modules on a node -> InvalidBootstrap.
    let mut empty_cone_nonempty_mods = f.chain.clone();
    empty_cone_nonempty_mods.nodes[3].target_modules = vec!["WrelaTargets.Isa.Wasm".into()];
    assert!(matches!(
        validate_bootstrap_chain(&empty_cone_nonempty_mods, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 4a-2: Non-empty target_cone_id with empty target_modules on a node -> InvalidBootstrap.
    let mut nonempty_cone_empty_mods = f.chain.clone();
    nonempty_cone_empty_mods.nodes[3].target_cone_id = f.wasm_cone_id;
    nonempty_cone_empty_mods.nodes[3].olean_manifest_digest = f.wasm_olean_manifest;
    nonempty_cone_empty_mods.nodes[3].target_modules = vec![];
    assert!(matches!(
        validate_bootstrap_chain(&nonempty_cone_empty_mods, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 4a-3: Invalid module names on node AND on consumer binding -> InvalidBootstrap.
    for bad_mod in [
        "WrelaCI.All",
        "WrelaCore.Isa.Rv64",
        "WrelaTargets.",
        "../evil",
        "WrelaTargets.123bad",
    ] {
        let mut bad_node = f.chain.clone();
        bad_node.nodes[3].target_cone_id = f.wasm_cone_id;
        bad_node.nodes[3].olean_manifest_digest = f.wasm_olean_manifest;
        bad_node.nodes[3].target_modules = vec![bad_mod.into()];
        assert!(
            matches!(
                validate_bootstrap_chain(&bad_node, &f.ctx),
                Err(BootstrapError::InvalidBootstrap(_))
            ),
            "node invalid module '{bad_mod}' must be rejected"
        );

        let mut bad_bind = f.binding.clone();
        bad_bind.consumer_modules = vec![bad_mod.into()];
        assert!(
            matches!(
                validate_checker_source_binding(&f.chain, &bad_bind, &f.ctx, f.expected_source),
                Err(BootstrapError::InvalidBootstrap(_))
            ),
            "consumer invalid module '{bad_mod}' must be rejected"
        );
    }

    // Probe 4a-4: Consumer empty cone with non-empty modules AND non-empty cone with empty modules.
    let mut cons_empty_cone = f.binding.clone();
    cons_empty_cone.consumer_target_cone_id = TargetConeId::empty();
    cons_empty_cone.consumer_olean_manifest_digest =
        f.ctx.authenticated_olean_manifests[&TargetConeId::empty()];
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &cons_empty_cone, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));
    let mut cons_empty_mods = f.binding.clone();
    cons_empty_mods.consumer_modules.clear();
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &cons_empty_mods, &f.ctx, f.expected_source),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 4b-1: Non-empty target_cone_id with valid .olean manifest but ABSENT from authenticated_target_cones.
    let mut ctx_no_cone_mods = f.ctx.clone();
    ctx_no_cone_mods
        .authenticated_target_cones
        .remove(&f.wasm_cone_id);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &f.binding, &ctx_no_cone_mods, f.expected_source),
        Err(BootstrapError::UnauthenticatedTargetCache(_, c)) if c == f.wasm_cone_id
    ));

    // Probe 4b-2: Non-empty target_cone_id paired with incomplete or forged target_modules set.
    let mut partial_node = f.chain.clone();
    partial_node.nodes[3].target_cone_id = f.wasm_cone_id;
    partial_node.nodes[3].olean_manifest_digest = f.wasm_olean_manifest;
    partial_node.nodes[3].target_modules = vec!["WrelaTargets.Isa.Wasm".into()];
    assert!(matches!(
        validate_bootstrap_chain(&partial_node, &f.ctx),
        Err(BootstrapError::UnauthenticatedTargetCache(_, c)) if c == f.wasm_cone_id
    ));

    let mut forged_cons = f.binding.clone();
    forged_cons.consumer_modules = vec!["WrelaTargets.Isa.Wasm".into()];
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &forged_cons, &f.ctx, f.expected_source),
        Err(BootstrapError::UnauthenticatedTargetCache(_, c)) if c == f.wasm_cone_id
    ));
}

#[test]
fn issue5_zero_digests_reverse_consumer_cert_and_checker_size_overflow_probes() {
    let f = build_live_fixture();
    let zero = Digest([0u8; 32]);

    // Probe 5a: All-zero BehaviorId AND all-zero DeployId rejected even when expected also has zero.
    let mut z_bid_bind = f.binding.clone();
    z_bid_bind.source_tokens.1 = BehaviorId::new(zero);
    let mut z_bid_exp = f.expected_source;
    z_bid_exp.1 = BehaviorId::new(zero);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &z_bid_bind, &f.ctx, z_bid_exp),
        Err(BootstrapError::DeployTokenMismatch(_))
    ));

    let mut z_did_bind = f.binding.clone();
    z_did_bind.source_tokens.2 = DeployId::new(zero);
    let mut z_did_exp = f.expected_source;
    z_did_exp.2 = DeployId::new(zero);
    assert!(matches!(
        validate_checker_source_binding(&f.chain, &z_did_bind, &f.ctx, z_did_exp),
        Err(BootstrapError::DeployTokenMismatch(_))
    ));

    // Probe 5b: `certified_by_receipt == Some(zero)` rejected fail-closed on any node.
    let mut z_cert = f.chain.clone();
    z_cert.nodes[3].certified_by_receipt = Some(zero);
    assert!(matches!(
        validate_bootstrap_chain(&z_cert, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    // Probe 5c: Reverse consumer-certifies-checker circularity rejected with CheckerSelfDependency!
    let mut rev_chk = f.chain.clone();
    rev_chk.nodes[4].certified_by_receipt = Some(f.consumer_receipt.receipt_id);
    let rev_chk_root = validate_bootstrap_chain(&rev_chk, &f.ctx)
        .unwrap()
        .chain_root_digest;
    let mut rev_chk_bind = f.binding.clone();
    rev_chk_bind.chain_root_digest = rev_chk_root;
    assert!(matches!(
        validate_checker_source_binding(&rev_chk, &rev_chk_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    let mut rev_anc = f.chain.clone();
    rev_anc.nodes[3].certified_by_receipt = Some(f.consumer_receipt.receipt_id);
    let rev_anc_root = validate_bootstrap_chain(&rev_anc, &f.ctx)
        .unwrap()
        .chain_root_digest;
    let mut rev_anc_bind = f.binding.clone();
    rev_anc_bind.chain_root_digest = rev_anc_root;
    assert!(matches!(
        validate_checker_source_binding(&rev_anc, &rev_anc_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    let mut rev_art = f.chain.clone();
    rev_art.nodes[2].artifact_sha256 = f.consumer_receipt.receipt_id;
    let rev_art_root = validate_bootstrap_chain(&rev_art, &f.ctx)
        .unwrap()
        .chain_root_digest;
    let mut rev_art_bind = f.binding.clone();
    rev_art_bind.chain_root_digest = rev_art_root;
    assert!(matches!(
        validate_checker_source_binding(&rev_art, &rev_art_bind, &f.ctx, f.expected_source),
        Err(BootstrapError::CheckerSelfDependency(_))
    ));

    // Probe 5d: CheckerBinary zero executable_words AND checked_mul(4) overflow rejected fail-closed.
    let mut zero_words = f.chain.clone();
    zero_words.nodes[4].executable_words = 0;
    zero_words.nodes[4].executable_bytes = 4;
    assert!(matches!(
        validate_bootstrap_chain(&zero_words, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let mut ovf_words = f.chain.clone();
    ovf_words.nodes[4].executable_words = (u64::MAX / 4) + 1;
    ovf_words.nodes[4].executable_bytes = u64::MAX;
    assert!(matches!(
        validate_bootstrap_chain(&ovf_words, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));

    let mut max_words = f.chain.clone();
    max_words.nodes[4].executable_words = u64::MAX;
    max_words.nodes[4].executable_bytes = u64::MAX;
    assert!(matches!(
        validate_bootstrap_chain(&max_words, &f.ctx),
        Err(BootstrapError::InvalidBootstrap(_))
    ));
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
    let altered_dep_tok = compute_deploy_tokens_digest(
        CANON_CHECKER_VERSION,
        "wasm_int",
        f.expected_source.0,
        f.expected_source.1,
        altered_did,
    );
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
        .certified_by_receipt = Some(f.checker_receipt.receipt_id);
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
        .certified_by_receipt = Some(f.checker_receipt.receipt_id);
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
    let mut auth_cones: BTreeMap<TargetConeId, BTreeSet<String>> = BTreeMap::new();
    let mut nodes = Vec::new();
    for n in ch_obj.req_array("nodes").unwrap() {
        let cone =
            TargetConeId::new(Digest::from_hex(n.req_str("target_cone_id").unwrap()).unwrap());
        let mf = Digest::from_hex(n.req_str("olean_manifest_digest").unwrap()).unwrap();
        let tmods = str_vec(n, "target_modules");
        manifests.insert(cone, mf);
        if !cone.is_empty() {
            auth_cones.insert(cone, tmods.iter().cloned().collect());
        }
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
            target_modules: tmods,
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
    let consumer_mods = str_vec(b, "consumer_modules");
    manifests.insert(consumer_cone, consumer_mf);
    auth_cones.insert(consumer_cone, consumer_mods.iter().cloned().collect());

    let src_sha = Digest::from_hex(b.req_str("source_sha256").unwrap()).unwrap();
    let bid = BehaviorId::from_hex(b.req_str("behavior_id").unwrap()).unwrap();
    let did = DeployId::from_hex(b.req_str("deploy_id").unwrap()).unwrap();
    let dep_tok = Digest::from_hex(b.req_str("deploy_tokens_digest").unwrap()).unwrap();
    assert_eq!(
        dep_tok,
        compute_deploy_tokens_digest(CANON_CHECKER_VERSION, "wasm_int", src_sha, bid, did),
        "unified deploy_tokens_digest must match byte-for-byte between Rust and Python"
    );
    let source_tokens: SourceTokens = (src_sha, bid, did, dep_tok);

    // Parse & cryptographically verify real Tier 0A AdmissionReceipts embedded in bootstrap_chain.json!
    let rcpts_obj = doc.req_object("authenticated_receipts").unwrap();
    let mut auth_receipts = BTreeMap::new();
    for key in ["checker_receipt", "consumer_receipt"] {
        let r_val = rcpts_obj.req_object(key).unwrap();
        let expected_id = Digest::from_hex(r_val.req_str("receipt_id").unwrap()).unwrap();
        let r_bytes = r_val.to_canonical_string().into_bytes();
        let verified = AdmissionReceipt::parse_and_verify(
            expected_id,
            &r_bytes,
            Path::new("cas_seed/stage2/bootstrap_chain.json"),
        )
        .expect("embedded AdmissionReceipt must pass Tier 0A parse_and_verify");
        auth_receipts.insert(verified.receipt_id, verified);
    }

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
        consumer_modules: consumer_mods,
        consumer_olean_manifest_digest: consumer_mf,
    };
    let ctx = TrustContext {
        core_kernel_id: live_kid,
        grammar_epoch_digest: live_grammar_epoch,
        authenticated_olean_manifests: manifests,
        authenticated_target_cones: auth_cones,
        authenticated_receipts: auth_receipts,
    };

    let cl = validate_checker_source_binding(&chain, &binding, &ctx, source_tokens).expect(
        "Tier 0A Rust must validate committed bootstrap_chain.json with real AdmissionReceipts",
    );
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
