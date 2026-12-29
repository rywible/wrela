//! Tier 0A unit tests for `wasm_simd128` target registration, target-cone binding,
//! capability-aware candidate selection (`select_candidate` with `simd128` enabled vs
//! disabled for scalar fallback vs mandatory refusal), and cross-profile rejection.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::*;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static SIMD_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = SIMD_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_wasm_simd_admit_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn six_kernels() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

fn put_obj(store: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&store.object_path(d), bytes).unwrap();
    d
}

fn put_export(store: &CasStore, raw: &[u8]) -> Digest {
    let d = CasStore::uncompressed_export_digest(raw).unwrap();
    let enc = CasStore::encode_export_for_storage(raw).unwrap();
    atomic_write(&store.object_path(d), &enc).unwrap();
    d
}

fn put_receipt(store: &CasStore, r: &AdmissionReceipt) -> Digest {
    let canon = r.body.canonical_json_bytes();
    put_obj(store, &canon);
    atomic_write(
        &store.receipt_path(r.receipt_id),
        r.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    r.receipt_id
}

fn write_head(
    store: &CasStore,
    slot: &HeadSlot,
    target: Digest,
    prev: Option<Digest>,
    kid: CoreKernelId,
    cone: TargetConeId,
    reason: &str,
) -> Digest {
    let rec = InstallRecord {
        schema_version: 1,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest: target,
        prev_record_digest: prev,
        core_kernel_id: kid,
        target_cone_id: cone,
        reason: reason.into(),
    };
    let rd = put_obj(store, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &store.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    rd
}

#[test]
fn wasm_simd128_target_descriptor_and_profile_separation() {
    let scalar = TargetDescriptor::for_registered_target("wasm_int").unwrap();
    let simd = TargetDescriptor::for_registered_target("wasm_simd128").unwrap();
    let adapter = TargetDescriptor::wasm_frame_adapter();
    let rv64 = TargetDescriptor::rv64im_default();

    assert_eq!(simd.target_arch, "wasm32");
    assert_eq!(simd.isa_profile, "wasm_simd128");
    assert_eq!(simd.mem_profile, "wasm_standard");
    assert_eq!(simd.artifact_format, ARTIFACT_FORMAT_WASM_MODULE_BYTES);
    assert_eq!(simd.guest_abi, "wasm_private_frame");
    assert_eq!(simd.memory_mode, MemoryMode::Private);
    assert_eq!(simd.required_engine_features, vec!["simd128".to_string()]);
    assert_eq!(simd.obs_model, WASM_SIMD_OBS_MODEL);
    assert_eq!(simd.cost_model, WASM_SIMD_COST_MODEL);
    assert!(simd.is_wasm());
    assert!(simd.is_wasm_simd());
    assert!(!simd.is_wasm_adapter());
    assert!(!scalar.is_wasm_simd());
    assert_eq!(
        simd.validate_registered_target().unwrap(),
        RegisteredTargetKind::WasmSimdPrivate
    );
    assert!(simd.validate_registered().is_err());
    assert!(simd.validate_registered_adapter().is_err());
    assert_eq!(TargetDescriptor::from_json(&simd.to_json()).unwrap(), simd);

    assert_ne!(simd.target_id(), scalar.target_id());
    assert_ne!(simd.target_id(), adapter.target_id());
    assert_ne!(simd.target_id(), rv64.target_id());
    assert_eq!(
        IsaProfile::parse("wasm_simd128").unwrap(),
        IsaProfile::WasmSimd128
    );
    assert_eq!(IsaProfile::WasmSimd128.as_str(), "wasm_simd128");
}

#[test]
fn wasm_simd128_cone_binding_rejects_scalar_only_cone() {
    let scalar_only = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
    ];
    let missing_seq = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
        "WrelaTargets.Isa.WasmSimd".to_string(),
        "WrelaTargets.Isa.WasmSimdTarget".to_string(),
    ];
    let full_simd = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
        "WrelaTargets.Isa.WasmSeqTarget".to_string(),
        "WrelaTargets.Isa.WasmSimd".to_string(),
        "WrelaTargets.Isa.WasmSimdTarget".to_string(),
    ];
    assert!(has_required_wasm_target_modules(&scalar_only));
    assert!(!has_required_wasm_simd_target_modules(&scalar_only));
    assert!(!has_required_wasm_simd_target_modules(&missing_seq));
    assert!(has_required_wasm_simd_target_modules(&full_simd));

    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let scalar_cone = target_cone_identity_digest(&root, &scalar_only).unwrap();
    let simd_cone = target_cone_identity_digest(&root, &full_simd).unwrap();
    assert_ne!(scalar_cone, simd_cone);

    let simd_td = TargetDescriptor::wasm_simd128_default();
    let raw_bytes = [
        WASM_BINARY_HEADER.as_slice(),
        &[0x01, 0x04, 0x01, 0x60, 0x00, 0x00],
    ]
    .concat();
    let art_d = sha256(&raw_bytes);
    let bid = BehaviorId::new(sha256(b"dot_product_u16_cone_test"));
    let did = DeployId::new(sha256(b"dot_product_u16_simd_deploy"));
    let cost = CostBound::from_linear(20, 40, 2, 10, 4, 8, 0, 0);

    // Receipt claiming wasm_simd128 with only scalar target modules MUST fail admission validation!
    let bad_body = ReceiptBody::executable(
        ReceiptKind::AppAdmission,
        Some(bid),
        Some(did),
        simd_td.clone(),
        art_d,
        raw_bytes.len() as u64,
        0,
        kid,
        scalar_cone,
        scalar_only.clone(),
        "root".into(),
        true,
        Some(sha256(b"spec")),
        Some(sha256(b"ch")),
        Some(sha256(b"sol")),
        Some(sha256(b"sol_src")),
        Vec::new(),
        cost,
        0,
        64,
        CompositionStyle::Standalone,
        classify_wasm_simd_niche(&raw_bytes, false, CompositionStyle::Standalone),
        6,
        6,
        six_kernels(),
        Some("canonical_only".into()),
        Some(1),
        None,
    );
    let err = bad_body
        .validate_for_admission()
        .expect_err("wasm_simd128 receipt without WasmSimd/WasmSimdTarget cone MUST fail closed");
    assert!(
        err.contains("WrelaTargets.Isa.WasmSimdTarget"),
        "got: {err}"
    );

    // Receipt with full SIMD cone validates cleanly!
    let mut ok_body = bad_body;
    ok_body.target_cone_id = simd_cone;
    ok_body.target_modules = full_simd;
    ok_body.validate_for_admission().unwrap();
}

#[test]
fn select_candidate_simd_enabled_vs_disabled_fallback_and_mandatory_refusal() {
    let root = repo_root();
    let tmp = temp_dir("select_caps");
    let store = CasStore::new(tmp.join("cas"));
    fs::create_dir_all(store.objects_dir()).unwrap();
    fs::create_dir_all(store.receipts_dir()).unwrap();
    fs::create_dir_all(store.heads_dir()).unwrap();

    let kid = core_kernel_identity_digest(&root).unwrap();
    let scalar_mods = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
        "WrelaTargets.Isa.WasmSeqTarget".to_string(),
    ];
    let simd_mods = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
        "WrelaTargets.Isa.WasmSeqTarget".to_string(),
        "WrelaTargets.Isa.WasmSimd".to_string(),
        "WrelaTargets.Isa.WasmSimdTarget".to_string(),
    ];
    let scalar_cone = target_cone_identity_digest(&root, &scalar_mods).unwrap();
    let simd_cone = target_cone_identity_digest(&root, &simd_mods).unwrap();
    assert_ne!(scalar_cone, simd_cone);

    // Same BehaviorId shared by BOTH scalar (wasm_int) and vector (wasm_simd128)!
    let bid = BehaviorId::new(sha256(b"shared_dot_product_u16_behavior"));
    let scalar_td = TargetDescriptor::wasm_int_default();
    let simd_td = TargetDescriptor::wasm_simd128_default();

    let scalar_wasm = [
        WASM_BINARY_HEADER.as_slice(),
        &[0x01, 0x04, 0x01, 0x60, 0x00, 0x00],
        &[0x05, 0x04, 0x01, 0x01, 0x01, 0x01],
    ]
    .concat();
    let simd_wasm = [
        WASM_BINARY_HEADER.as_slice(),
        &[0x01, 0x06, 0x01, 0x60, 0x01, 0x7f, 0x01, 0x7f],
        &[0x05, 0x04, 0x01, 0x01, 0x01, 0x01],
    ]
    .concat();
    let scalar_art = put_obj(&store, &scalar_wasm);
    let simd_art = put_obj(&store, &simd_wasm);
    let ch_d = put_export(&store, b"{\"in\":1}\n");
    let sol_d = put_export(&store, b"{\"in\":2}\n");
    let spec_s_d = put_obj(&store, b"spec_scalar");
    let spec_v_d = put_obj(&store, b"spec_simd");

    let scalar_body = ReceiptBody::executable(
        ReceiptKind::AppAdmission,
        Some(bid),
        Some(DeployId::new(sha256(b"dep_scalar"))),
        scalar_td.clone(),
        scalar_art,
        scalar_wasm.len() as u64,
        0,
        kid,
        scalar_cone,
        scalar_mods,
        "root".into(),
        true,
        Some(spec_s_d),
        Some(ch_d),
        Some(sol_d),
        Some(sha256(b"sol_s_src")),
        Vec::new(),
        CostBound::from_linear(25, 40, 2, 10, 4, 8, 1, 0),
        0,
        64,
        CompositionStyle::Standalone,
        classify_wasm_niche(&scalar_wasm, false, CompositionStyle::Standalone),
        6,
        6,
        six_kernels(),
        Some("canonical_only".into()),
        Some(1),
        None,
    );
    let simd_body = ReceiptBody::executable(
        ReceiptKind::AppAdmission,
        Some(bid),
        Some(DeployId::new(sha256(b"dep_simd"))),
        simd_td.clone(),
        simd_art,
        simd_wasm.len() as u64,
        0,
        kid,
        simd_cone,
        simd_mods,
        "root".into(),
        true,
        Some(spec_v_d),
        Some(ch_d),
        Some(sol_d),
        Some(sha256(b"sol_v_src")),
        Vec::new(),
        CostBound::from_linear(20, 40, 2, 10, 2, 8, 0, 0),
        0,
        64,
        CompositionStyle::Standalone,
        classify_wasm_simd_niche(&simd_wasm, false, CompositionStyle::Standalone),
        6,
        6,
        six_kernels(),
        Some("canonical_only".into()),
        Some(1),
        None,
    );

    let r_scalar = AdmissionReceipt::new(scalar_body, ReceiptTelemetry::now(1));
    let r_simd = AdmissionReceipt::new(simd_body, ReceiptTelemetry::now(1));
    let rid_scalar = put_receipt(&store, &r_scalar);
    let rid_simd = put_receipt(&store, &r_simd);

    let mut idx = CandidateIndex::new(bid);
    let e_scalar = r_scalar.body.to_candidate_index_entry(rid_scalar).unwrap();
    let e_simd = r_simd.body.to_candidate_index_entry(rid_simd).unwrap();
    idx.insert_candidate(e_scalar.clone());
    idx.set_active(&e_scalar);
    idx.insert_candidate(e_simd.clone());
    idx.set_active(&e_simd);
    let idx_d = put_obj(&store, &idx.to_json().to_canonical_string().into_bytes());
    write_head(
        &store,
        &HeadSlot::Candidates(bid),
        idx_d,
        None,
        kid,
        simd_cone,
        "install scalar + simd128 candidates under identical BehaviorId",
    );
    let mut arch = MapElitesArchive::new();
    arch.record(
        r_scalar.body.niche,
        r_scalar.body.to_candidate_metrics(rid_scalar),
    );
    arch.record(
        r_simd.body.niche,
        r_simd.body.to_candidate_metrics(rid_simd),
    );
    let arch_d = put_obj(&store, &arch.to_json().to_canonical_string().into_bytes());
    write_head(
        &store,
        &HeadSlot::Archive(bid),
        arch_d,
        None,
        kid,
        TargetConeId::empty(),
        "scalar + simd128 archive",
    );
    assert!(store.check_recovery_invariant().is_ok());

    // 1. Host WITH simd128 capability: BOTH candidates are compatible!
    let host_with_simd = HostCapabilities::wasm_simd_default();
    let sel_both = store
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_arch: Some("wasm32".into()),
                ..SelectionConstraints::default()
            },
            Some(&host_with_simd),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_both.evaluated_count, 2);
    assert_eq!(sel_both.compatible_count, 2);
    assert!(sel_both.rejected.is_empty());

    // Explicit wasm_simd128 request on SIMD-capable host selects rid_simd.
    let sel_simd = store
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_simd128".into()),
                ..SelectionConstraints::default()
            },
            Some(&host_with_simd),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_simd.selected.receipt_id, rid_simd);
    assert_eq!(sel_simd.selected.isa_profile, "wasm_simd128");

    // 2. Host WITHOUT simd128 capability (-W simd=n) + scalar fallback permitted:
    //    rejects wasm_simd128 with HostCapabilityRejected and selects verified scalar wasm_int!
    let host_no_simd = HostCapabilities::wasm_private_default();
    let sel_fallback = store
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_arch: Some("wasm32".into()),
                ..SelectionConstraints::default()
            },
            Some(&host_no_simd),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_fallback.selected.receipt_id, rid_scalar);
    assert_eq!(sel_fallback.selected.isa_profile, "wasm_int");
    assert_eq!(sel_fallback.compatible_count, 1);
    assert_eq!(sel_fallback.rejected.len(), 1);
    assert_eq!(sel_fallback.rejected[0].receipt_id, rid_simd);
    assert!(matches!(
        sel_fallback.rejected[0].reason,
        RejectionReason::HostCapabilityRejected(_)
    ));

    // Same via CLI-style `SelectionConstraints.supported_features = Some({})`!
    let sel_cli_fallback = store
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_arch: Some("wasm32".into()),
                supported_features: Some(BTreeSet::new()),
                ..SelectionConstraints::default()
            },
            None,
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_cli_fallback.selected.receipt_id, rid_scalar);
    assert_eq!(sel_cli_fallback.selected.isa_profile, "wasm_int");
    assert_eq!(sel_cli_fallback.rejected.len(), 1);
    assert!(matches!(
        sel_cli_fallback.rejected[0].reason,
        RejectionReason::MissingIsaFeature(_)
    ));

    // 3. Host WITHOUT simd128 capability + MANDATORY wasm_simd128 profile:
    //    MUST FAIL CLOSED with clear incompatibility diagnostic (ZERO fallback!).
    let err_mandatory = store
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_simd128".into()),
                ..SelectionConstraints::default()
            },
            Some(&host_no_simd),
            kid,
            Some(&root),
        )
        .expect_err("mandatory wasm_simd128 on non-SIMD host MUST fail closed");
    let msg = err_mandatory.to_string();
    assert!(
        msg.contains("simd128"),
        "expected clear simd128 incompatibility diagnostic, got: {msg}"
    );
    match err_mandatory {
        CasError::SelectionFailed { rejected, .. } => {
            assert!(
                rejected.iter().any(|r| {
                    r.receipt_id == rid_simd
                        && matches!(&r.reason, RejectionReason::HostCapabilityRejected(s) if s.contains("simd128"))
                }),
                "expected HostCapabilityRejected mentioning simd128 for rid_simd, got: {rejected:?}"
            );
        }
        other => panic!("expected SelectionFailed, got: {other:?}"),
    }

    let err_cli_mandatory = store
        .select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_simd128".into()),
                supported_features: Some(BTreeSet::new()),
                ..SelectionConstraints::default()
            },
            None,
            kid,
            Some(&root),
        )
        .expect_err("mandatory wasm_simd128 with empty supported_features MUST fail closed");
    assert!(
        err_cli_mandatory.to_string().contains("simd128"),
        "expected simd128 missing-feature diagnostic, got: {err_cli_mandatory}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
