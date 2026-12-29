#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::canon_roundtrip::CanonMemoryMode;
use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasStore, CompositionStyle, ControlStyle, CostBound,
    EXEC_PLAN_KIND_SHARED_REGIONS, ExecutionPlanDescriptor, ExecutionPlanMode, HostCapabilities,
    IsaProfile, MIN_PARANOID_KERNELS, MemoryMode, NicheKey, ParallelBudgetBounds, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, RegisteredTargetKind, ReuseBucket, SelectionConstraints,
    SharedRegionsContract, SizeBucket, TargetDescriptor, WASM_BINARY_HEADER,
    WASM_SHARED_REGIONS_DEFAULT_PAGES, WASM_SHARED_REGIONS_MEM_BYTES,
    has_required_wasm_shared_regions_target_modules, validate_private_wasm_binary_sections,
    validate_shared_regions_wasm_binary_pages, validate_shared_regions_wasm_binary_sections,
    validate_shared_regions_wasm_binary_sections_for_profile,
};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, sha256};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas(tag: &str) -> (PathBuf, CasStore) {
    let dir = std::env::temp_dir().join(format!(
        "wrela_sr_admit_test_{tag}_{}_{}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let cas = CasStore::new(dir.join(".cas"));
    (dir, cas)
}

fn u32_leb(mut n: u32) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let b = (n & 0x7f) as u8;
        n >>= 7;
        if n != 0 {
            out.push(b | 0x80);
        } else {
            out.push(b);
            return out;
        }
    }
}

fn wasm_section(sec_id: u8, payload: &[u8]) -> Vec<u8> {
    let mut out = vec![sec_id];
    out.extend(u32_leb(payload.len() as u32));
    out.extend_from_slice(payload);
    out
}

fn wasm_str(s: &str) -> Vec<u8> {
    let mut out = u32_leb(s.len() as u32);
    out.extend_from_slice(s.as_bytes());
    out
}

fn mk_valid_shared_regions_wasm(pages: u32) -> Vec<u8> {
    let mut imp_payload = vec![1u8]; // 1 import
    imp_payload.extend(wasm_str("env"));
    imp_payload.extend(wasm_str("memory"));
    imp_payload.push(0x02); // memory
    imp_payload.push(0x03); // shared + max
    imp_payload.extend(u32_leb(pages));
    imp_payload.extend(u32_leb(pages));

    let mut out = WASM_BINARY_HEADER.to_vec();
    out.extend(wasm_section(2, &imp_payload));
    out
}

fn mk_valid_private_wasm(pages: u32) -> Vec<u8> {
    let mut mem_payload = vec![1u8, 0x01]; // 1 memory, bounded non-shared
    mem_payload.extend(u32_leb(pages));
    mem_payload.extend(u32_leb(pages));
    let mut out = WASM_BINARY_HEADER.to_vec();
    out.extend(wasm_section(5, &mem_payload));
    out
}

#[test]
fn registered_shared_regions_targets_and_memory_mode_separation() {
    assert_eq!(MemoryMode::parse("private").unwrap(), MemoryMode::Private);
    assert_eq!(
        MemoryMode::parse("shared_regions").unwrap(),
        MemoryMode::SharedRegions
    );
    assert_eq!(
        MemoryMode::from_canon(CanonMemoryMode::SharedRegions).unwrap(),
        MemoryMode::SharedRegions
    );
    assert!(MemoryMode::parse("shared_regions_unknown").is_err());

    let priv_scalar = TargetDescriptor::for_registered_target("wasm_int").unwrap();
    let priv_simd = TargetDescriptor::for_registered_target("wasm_simd128").unwrap();
    let sr_scalar = TargetDescriptor::for_registered_target("wasm_shared_regions").unwrap();
    let sr_simd = TargetDescriptor::for_registered_target("wasm_shared_regions_simd128").unwrap();

    assert_eq!(priv_scalar.memory_mode, MemoryMode::Private);
    assert_eq!(priv_simd.memory_mode, MemoryMode::Private);
    assert_eq!(sr_scalar.memory_mode, MemoryMode::SharedRegions);
    assert_eq!(sr_simd.memory_mode, MemoryMode::SharedRegions);

    assert_eq!(
        sr_scalar.validate_registered_target().unwrap(),
        RegisteredTargetKind::WasmSharedRegionsScalar
    );
    assert_eq!(
        sr_simd.validate_registered_target().unwrap(),
        RegisteredTargetKind::WasmSharedRegionsSimd
    );
    assert_eq!(sr_scalar.max_mem_bytes, WASM_SHARED_REGIONS_MEM_BYTES);
    assert_eq!(sr_simd.max_mem_bytes, WASM_SHARED_REGIONS_MEM_BYTES);
    assert_eq!(sr_scalar.required_engine_features, vec!["shared_regions"]);
    assert_eq!(
        sr_simd.required_engine_features,
        vec!["shared_regions", "simd128"]
    );

    // All 4 Wasm target IDs are cryptographically distinct.
    let ids: BTreeSet<_> = [
        priv_scalar.target_id(),
        priv_simd.target_id(),
        sr_scalar.target_id(),
        sr_simd.target_id(),
    ]
    .into_iter()
    .collect();
    assert_eq!(ids.len(), 4);
}

#[test]
fn private_profile_strictly_refuses_shared_imports_and_l3_refuses_wrong_imports() {
    let l3_bin = mk_valid_shared_regions_wasm(WASM_SHARED_REGIONS_DEFAULT_PAGES);
    let priv_bin = mk_valid_private_wasm(36);

    // Private G2 profiles accept private binary and strictly reject shared-memory imports!
    let t_priv = TargetDescriptor::wasm_int_default();
    let t_priv_simd = TargetDescriptor::wasm_simd128_default();
    t_priv.validate_raw_artifact(&priv_bin).unwrap();
    t_priv_simd.validate_raw_artifact(&priv_bin).unwrap();
    let err_priv = t_priv.validate_raw_artifact(&l3_bin).unwrap_err();
    assert!(
        err_priv.contains("import") || err_priv.contains("shared"),
        "private profile must reject shared import, got: {err_priv}"
    );
    assert!(t_priv_simd.validate_raw_artifact(&l3_bin).is_err());

    // Private profile also rejects internal memory with shared flag (0x03).
    let mut bad_priv_shared_mem = WASM_BINARY_HEADER.to_vec();
    let mut mem_p = vec![1u8, 0x03];
    mem_p.extend(u32_leb(36));
    mem_p.extend(u32_leb(36));
    bad_priv_shared_mem.extend(wasm_section(5, &mem_p));
    assert!(validate_private_wasm_binary_sections(&bad_priv_shared_mem).is_err());

    // Level 3 profiles accept valid env.memory shared binary and reject private/internal memory!
    let t_l3 = TargetDescriptor::wasm_shared_regions_default();
    let t_l3_simd = TargetDescriptor::wasm_shared_regions_simd128_default();
    t_l3.validate_raw_artifact(&l3_bin).unwrap();
    t_l3_simd.validate_raw_artifact(&l3_bin).unwrap();
    assert!(t_l3.validate_raw_artifact(&priv_bin).is_err());

    // Wrong import name rejected.
    let mut wrong_imp = vec![1u8];
    wrong_imp.extend(wasm_str("wasi_snapshot_preview1"));
    wrong_imp.extend(wasm_str("memory"));
    wrong_imp.extend([0x02, 0x03]);
    wrong_imp.extend(u32_leb(1024));
    wrong_imp.extend(u32_leb(1024));
    let mut bad_mod = WASM_BINARY_HEADER.to_vec();
    bad_mod.extend(wasm_section(2, &wrong_imp));
    assert!(validate_shared_regions_wasm_binary_sections(&bad_mod).is_err());

    // Unequal min != max pages rejected.
    let mut unequal_imp = vec![1u8];
    unequal_imp.extend(wasm_str("env"));
    unequal_imp.extend(wasm_str("memory"));
    unequal_imp.extend([0x02, 0x03]);
    unequal_imp.extend(u32_leb(512));
    unequal_imp.extend(u32_leb(1024));
    let mut bad_unequal = WASM_BINARY_HEADER.to_vec();
    bad_unequal.extend(wasm_section(2, &unequal_imp));
    assert!(validate_shared_regions_wasm_binary_sections(&bad_unequal).is_err());

    // Exact shared page binding: matching pages pass, mismatched pages fail closed.
    let ok_1024 = mk_valid_shared_regions_wasm(WASM_SHARED_REGIONS_DEFAULT_PAGES);
    assert_eq!(
        validate_shared_regions_wasm_binary_sections(&ok_1024).unwrap(),
        1024
    );
    assert!(validate_shared_regions_wasm_binary_pages(&ok_1024, 1024).is_ok());
    assert!(validate_shared_regions_wasm_binary_pages(&ok_1024, 512).is_err());
}

#[test]
fn shared_regions_execution_plan_contract_and_auto_fallback_vs_mandatory_refusal() {
    let (dir, cas) = temp_cas("auto_vs_mandatory");
    let bid = BehaviorId::new(sha256(b"matrix_behavior_test"));
    let did_priv = DeployId::new(sha256(b"deploy_priv"));
    let did_l3 = DeployId::new(sha256(b"deploy_l3"));
    let kid = CoreKernelId::new(sha256(b"kernel_id_test"));
    let cone_priv = TargetConeId::new(sha256(b"cone_priv"));
    let cone_l3 = TargetConeId::new(sha256(b"cone_l3"));

    let priv_bytes = mk_valid_private_wasm(36);
    let l3_bytes = mk_valid_shared_regions_wasm(WASM_SHARED_REGIONS_DEFAULT_PAGES);
    let priv_sha = sha256(&priv_bytes);
    let l3_sha = sha256(&l3_bytes);
    let t_priv = TargetDescriptor::wasm_int_default();
    let t_l3 = TargetDescriptor::wasm_shared_regions_default();

    let contract = SharedRegionsContract::canonical(WASM_SHARED_REGIONS_DEFAULT_PAGES);
    contract.validate().unwrap();
    let l3_plan = ExecutionPlanDescriptor::shared_regions_for_target(
        &t_l3,
        l3_sha,
        Vec::new(),
        1,
        4,
        0,
        0,
        ParallelBudgetBounds {
            max_total_work: 1000,
            max_span: 1000,
            max_aggregate_memory_bytes: contract.shared_mem_bytes(),
            max_total_messages: 8,
            max_cross_partition_effects: 0,
        },
        contract.clone(),
    );
    assert_eq!(l3_plan.kind, EXEC_PLAN_KIND_SHARED_REGIONS);
    assert_eq!(l3_plan.mode().unwrap(), ExecutionPlanMode::SharedRegions);
    l3_plan
        .validate_checked(t_l3.target_id(), l3_sha, &t_l3)
        .unwrap();
    assert_eq!(
        ExecutionPlanDescriptor::from_json(&l3_plan.to_json()).unwrap(),
        l3_plan
    );

    // Wrong plan on private target fails closed!
    assert!(
        l3_plan
            .validate_checked(t_priv.target_id(), priv_sha, &t_priv)
            .is_err()
    );

    let l3_mods = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
        "WrelaTargets.Isa.WasmSeqTarget".to_string(),
        "WrelaTargets.Isa.WasmSimd".to_string(),
        "WrelaTargets.Isa.WasmSimdTarget".to_string(),
        "WrelaTargets.Isa.WasmSharedRegions".to_string(),
        "WrelaTargets.Isa.WasmSharedRegionsTarget".to_string(),
    ];
    assert!(has_required_wasm_shared_regions_target_modules(&l3_mods));

    let cost = CostBound::from_linear(10, 10, 2, 2, 1, 1, 0, 0);
    let r_priv = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_priv),
            t_priv.clone(),
            priv_sha,
            priv_bytes.len() as u64,
            0,
            kid,
            cone_priv,
            vec![
                "WrelaTargets.Isa.Wasm".into(),
                "WrelaTargets.Isa.WasmTarget".into(),
            ],
            "root".into(),
            true,
            None,
            None,
            None,
            None,
            Vec::new(),
            cost,
            0,
            64,
            CompositionStyle::Standalone,
            NicheKey {
                control_style: ControlStyle::Branching,
                isa_profile: IsaProfile::WasmInt,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::Standalone,
                composition_style: CompositionStyle::Standalone,
            },
            MIN_PARANOID_KERNELS as u64,
            MIN_PARANOID_KERNELS as u64,
            vec![
                "k1".into(),
                "k2".into(),
                "k3".into(),
                "k4".into(),
                "k5".into(),
                "k6".into(),
            ],
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    let r_l3 = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_l3),
            t_l3.clone(),
            l3_sha,
            l3_bytes.len() as u64,
            0,
            kid,
            cone_l3,
            l3_mods,
            "root".into(),
            true,
            None,
            None,
            None,
            None,
            Vec::new(),
            cost,
            0,
            64,
            CompositionStyle::Standalone,
            NicheKey {
                control_style: ControlStyle::Branching,
                isa_profile: IsaProfile::WasmSharedRegions,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::Standalone,
                composition_style: CompositionStyle::Standalone,
            },
            MIN_PARANOID_KERNELS as u64,
            MIN_PARANOID_KERNELS as u64,
            vec![
                "k1".into(),
                "k2".into(),
                "k3".into(),
                "k4".into(),
                "k5".into(),
                "k6".into(),
            ],
            None,
            None,
            None,
        )
        .with_execution_plan(l3_plan),
        ReceiptTelemetry::now(1),
    );

    r_priv.body.validate_for_admission().unwrap();
    r_l3.body.validate_for_admission().unwrap();

    // Verify CandidateIndex stores both private & shared_regions scopes cleanly.
    let mut idx = CandidateIndex::new(bid);
    let e_priv = r_priv
        .body
        .to_candidate_index_entry(r_priv.receipt_id)
        .unwrap();
    let e_l3 = r_l3.body.to_candidate_index_entry(r_l3.receipt_id).unwrap();
    idx.insert_candidate(e_priv.clone());
    idx.insert_candidate(e_l3.clone());
    idx.set_active(&e_priv);
    idx.set_active(&e_l3);
    assert_eq!(idx.active_scopes.len(), 2);

    // Host capabilities WITHOUT shared_regions reject L3 candidate and permit private candidate!
    let priv_only_host = HostCapabilities::wasm_private_default();
    assert!(
        wrela_admit::cas::HostCapabilityProbe::check_candidate(
            &priv_only_host,
            &t_priv,
            r_priv.body.execution_plan.as_ref().unwrap(),
            &r_priv.body,
        )
        .is_ok()
    );
    let err = wrela_admit::cas::HostCapabilityProbe::check_candidate(
        &priv_only_host,
        &t_l3,
        r_l3.body.execution_plan.as_ref().unwrap(),
        &r_l3.body,
    )
    .unwrap_err();
    assert!(
        err.contains("shared_regions"),
        "expected shared_regions host rejection, got: {err}"
    );

    // Host capabilities WITH shared_regions accept L3 candidate!
    let l3_host = HostCapabilities::wasm_shared_regions_default();
    wrela_admit::cas::HostCapabilityProbe::check_candidate(
        &l3_host,
        &t_l3,
        r_l3.body.execution_plan.as_ref().unwrap(),
        &r_l3.body,
    )
    .unwrap();

    // Filter policy: "auto" accepts both private & shared_regions; "shared_regions" filters strictly!
    let c_auto = SelectionConstraints {
        memory_mode: Some("auto".into()),
        ..SelectionConstraints::default()
    };
    wrela_admit::cas::filter_index_entry(&e_priv, &c_auto, kid).unwrap();
    wrela_admit::cas::filter_index_entry(&e_l3, &c_auto, kid).unwrap();

    let c_l3 = SelectionConstraints {
        memory_mode: Some("shared_regions".into()),
        ..SelectionConstraints::default()
    };
    assert!(wrela_admit::cas::filter_index_entry(&e_priv, &c_l3, kid).is_err());
    wrela_admit::cas::filter_index_entry(&e_l3, &c_l3, kid).unwrap();

    let _ = cas;
    let _ = fs::remove_dir_all(&dir);
}

fn mk_shared_regions_wasm_with_body(pages: u32, body: &[u8]) -> Vec<u8> {
    let mut imp_payload = vec![1u8];
    imp_payload.extend(wasm_str("env"));
    imp_payload.extend(wasm_str("memory"));
    imp_payload.extend([0x02, 0x03]);
    imp_payload.extend(u32_leb(pages));
    imp_payload.extend(u32_leb(pages));

    // Type 0: () -> i64
    let type_payload = vec![1u8, 0x60, 0x00, 0x01, 0x7e];
    let func_payload = vec![1u8, 0x00];
    let mut exp_payload = vec![1u8];
    exp_payload.extend(wasm_str("run_slice"));
    exp_payload.extend([0x00, 0x00]);
    let mut code_payload = vec![1u8];
    code_payload.extend(u32_leb(body.len() as u32));
    code_payload.extend_from_slice(body);

    let mut out = WASM_BINARY_HEADER.to_vec();
    out.extend(wasm_section(1, &type_payload));
    out.extend(wasm_section(2, &imp_payload));
    out.extend(wasm_section(3, &func_payload));
    out.extend(wasm_section(7, &exp_payload));
    out.extend(wasm_section(10, &code_payload));
    out
}

#[test]
fn shared_regions_code_section_screening_and_no_immediate_false_positives() {
    let t_scalar = TargetDescriptor::wasm_shared_regions_default();
    let t_simd = TargetDescriptor::wasm_shared_regions_simd128_default();

    // 1. i32.const 254 (encoded as [0x41, 0xFE, 0x01] -> contains literal byte 0xFE!)
    //    MUST NOT false-positive as guest atomic prefix 0xFE!
    let i32_const_fe_body = [0x00, 0x41, 0xfe, 0x01, 0xad, 0x0b];
    let i32_const_fe_mod = mk_shared_regions_wasm_with_body(1024, &i32_const_fe_body);
    t_scalar.validate_raw_artifact(&i32_const_fe_mod).unwrap();
    t_simd.validate_raw_artifact(&i32_const_fe_mod).unwrap();

    // 2. v128.const containing literal 0xFE and 0xFD bytes:
    //    REJECTED in scalar wasm_shared_regions, ACCEPTED in wasm_shared_regions_simd128!
    let mut v128_const_fe_body = vec![0x00, 0xfd, 0x0c];
    v128_const_fe_body.extend([
        0xfe, 0xfd, 0xfe, 0xfd, 0x40, 0x11, 0x00, 0xfe, 0, 0, 0, 0, 0, 0, 0, 0,
    ]);
    v128_const_fe_body.extend([0x1a, 0x42, 0x00, 0x0b]); // drop; i64.const 0; end
    let v128_const_fe_mod = mk_shared_regions_wasm_with_body(1024, &v128_const_fe_body);
    t_simd.validate_raw_artifact(&v128_const_fe_mod).unwrap();
    let err_simd_in_scalar = t_scalar
        .validate_raw_artifact(&v128_const_fe_mod)
        .unwrap_err();
    assert!(
        err_simd_in_scalar.contains("scalar profile forbids SIMD"),
        "expected scalar SIMD rejection, got: {err_simd_in_scalar}"
    );
    assert!(
        validate_shared_regions_wasm_binary_sections_for_profile(&v128_const_fe_mod, false)
            .is_err()
    );

    // 3. Guest atomic opcode 0xFE: REJECTED in BOTH scalar & SIMD shared_regions profiles!
    let atomic_body = [0x00, 0x41, 0x00, 0xfe, 0x10, 0x02, 0x00, 0xad, 0x0b];
    let atomic_mod = mk_shared_regions_wasm_with_body(1024, &atomic_body);
    let err_atom_s = t_scalar.validate_raw_artifact(&atomic_mod).unwrap_err();
    let err_atom_v = t_simd.validate_raw_artifact(&atomic_mod).unwrap_err();
    assert!(
        err_atom_s.contains("guest atomic opcode prefix 0xfe"),
        "got: {err_atom_s}"
    );
    assert!(
        err_atom_v.contains("guest atomic opcode prefix 0xfe"),
        "got: {err_atom_v}"
    );

    // 4. Relaxed-SIMD opcode 0xFD 0x100 ([0xFD, 0x80, 0x02]): REJECTED in BOTH profiles!
    let mut relaxed_body = vec![0x00, 0xfd, 0x0c];
    relaxed_body.extend([0u8; 16]);
    relaxed_body.extend([0xfd, 0x0c]);
    relaxed_body.extend([0u8; 16]);
    relaxed_body.extend([0xfd, 0x80, 0x02, 0x1a, 0x42, 0x00, 0x0b]);
    let relaxed_mod = mk_shared_regions_wasm_with_body(1024, &relaxed_body);
    let err_rel_s = t_scalar.validate_raw_artifact(&relaxed_mod).unwrap_err();
    let err_rel_v = t_simd.validate_raw_artifact(&relaxed_mod).unwrap_err();
    assert!(
        err_rel_s.contains("scalar profile forbids SIMD"),
        "got: {err_rel_s}"
    );
    assert!(
        err_rel_v.contains("relaxed-SIMD opcode 0xfd 0x100"),
        "got: {err_rel_v}"
    );

    // Direct relaxed-SIMD opcode without prior v128.const hits relaxed-SIMD error on BOTH profiles!
    let direct_relaxed_mod =
        mk_shared_regions_wasm_with_body(1024, &[0x00, 0xfd, 0x80, 0x02, 0x0b]);
    assert!(
        t_scalar
            .validate_raw_artifact(&direct_relaxed_mod)
            .unwrap_err()
            .contains("relaxed-SIMD opcode 0xfd 0x100")
    );
    assert!(
        t_simd
            .validate_raw_artifact(&direct_relaxed_mod)
            .unwrap_err()
            .contains("relaxed-SIMD opcode 0xfd 0x100")
    );
}

#[test]
fn shared_regions_targets_reject_explicit_conflicting_plan_kind() {
    let t_scalar = TargetDescriptor::wasm_shared_regions_default();
    let t_simd = TargetDescriptor::wasm_shared_regions_simd128_default();
    for target in [&t_scalar, &t_simd] {
        assert_eq!(target.validate_requested_plan_kind(None).unwrap(), None);
        assert_eq!(
            target
                .validate_requested_plan_kind(Some("shared_regions"))
                .unwrap(),
            Some(ExecutionPlanMode::SharedRegions)
        );
        for conflicting in ["serial", "split_join", "independent", "partitioned"] {
            let err = target
                .validate_requested_plan_kind(Some(conflicting))
                .unwrap_err();
            assert!(
                err.contains("requires execution plan kind 'shared_regions'")
                    && err.contains(conflicting),
                "expected explicit conflicting --plan-kind error for {conflicting}, got: {err}"
            );
        }
        assert!(
            target
                .validate_requested_plan_kind(Some("bogus_plan"))
                .is_err()
        );
    }
}
