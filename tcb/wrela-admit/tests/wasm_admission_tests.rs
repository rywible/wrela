//! Comprehensive Tier 0A tests for `wasm_int` private-ABI target registration,
//! restricted `wasm_frame_adapter` separation, raw `.wasm` generic CAS loading,
//! multi-target RV64 + Wasm coexistence under ONE `BehaviorId`, live 6/6 sandboxed
//! admission, fail-closed negative rejections, and authenticated Wasm `.olean` /
//! `target_cone_id` tamper isolation.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::canon_roundtrip::{
    CANON_CHECKER_VERSION, CanonBehavior, CanonBinOp, CanonDeploy, CanonExpr, CanonMemoryMode,
    CanonParam, CanonPure, CanonStepBudget, CanonTiePolicy, CanonType, compute_behavior_id,
    compute_deploy_id, encode_beh_tlv, encode_dep_tlv,
};
use wrela_admit::cas::*;
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static WASM_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = WASM_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_wasm_admit_{tag}_{}_{}",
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
fn wasm_int_target_descriptor_and_restricted_adapter_profile_isolation() {
    let wasm = TargetDescriptor::for_registered_target("wasm_int").unwrap();
    assert_eq!(wasm.target_arch, "wasm32");
    assert_eq!(wasm.isa_profile, "wasm_int");
    assert_eq!(wasm.mem_profile, "wasm_standard");
    assert_eq!(wasm.artifact_format, ARTIFACT_FORMAT_WASM_MODULE_BYTES);
    assert_eq!(wasm.guest_abi, "wasm_private_frame");
    assert_eq!(wasm.memory_mode, MemoryMode::Private);
    assert!(wasm.required_engine_features.is_empty());
    assert_eq!(wasm.obs_model, WASM_OBS_MODEL);
    assert_eq!(wasm.cost_model, WASM_COST_MODEL);
    assert!(wasm.is_wasm());
    assert!(!wasm.is_wasm_adapter());
    assert_eq!(
        wasm.validate_registered_target().unwrap(),
        RegisteredTargetKind::WasmPrivate
    );
    assert!(wasm.validate_registered().is_err());
    assert_eq!(TargetDescriptor::from_json(&wasm.to_json()).unwrap(), wasm);

    let rv64 = TargetDescriptor::rv64im_default();
    assert_ne!(wasm.target_id(), rv64.target_id());

    // Restricted adapter profile MUST NOT be obtainable via application target lookup.
    let err = TargetDescriptor::for_registered_target("wasm_frame_adapter")
        .expect_err("wasm_frame_adapter must be rejected for application specs");
    assert!(err.contains("restricted"));

    let adapter = TargetDescriptor::wasm_frame_adapter();
    assert_eq!(adapter.target_arch, "wasm32");
    assert_eq!(adapter.isa_profile, "wasm_frame_adapter");
    assert_eq!(adapter.artifact_format, ARTIFACT_FORMAT_WASM_MODULE_BYTES);
    assert!(adapter.is_wasm());
    assert!(adapter.is_wasm_adapter());
    assert_ne!(adapter.target_id(), wasm.target_id());
    assert!(adapter.validate_registered_adapter().is_ok());
    assert!(
        adapter.validate_registered_target().is_err(),
        "adapter profile must NEVER pass application target validation"
    );
    assert!(
        wasm.validate_registered_adapter().is_err(),
        "wasm_int app profile must NEVER pass adapter validation"
    );
}

#[test]
fn cas_coexistence_raw_wasm_load_adapter_verify_and_target_cone_tamper_isolation() {
    let root = repo_root();
    let dir = temp_dir("coexistence_and_cone");
    let cas = CasStore::new(dir.join(".cas"));
    let kid = core_kernel_identity_digest(&root).unwrap();

    let smoke_bytes =
        fs::read(root.join("cas_seed/targets/wasm/smoke/smoke_add_u64.wasm")).unwrap();
    let adapter_bytes =
        fs::read(root.join("cas_seed/targets/wasm/adapter/frame_adapter.wasm")).unwrap();
    let rv64_words = [0x00c5_8533u32, 0x0000_0593, 0x0000_8067];
    let rv64_bytes = encode_program_bytes(&rv64_words);

    let wasm_mods = vec![
        "WrelaTargets.Isa.Wasm".to_string(),
        "WrelaTargets.Isa.WasmTarget".to_string(),
    ];
    let wasm_cone = target_cone_identity_digest(&root, &wasm_mods).unwrap();
    assert!(!wasm_cone.is_empty());

    let bid = BehaviorId::new(sha256(b"shared_add_u64_behavior"));
    let did_rv64 = DeployId::new(sha256(b"deploy_rv64"));
    let did_wasm = DeployId::new(sha256(b"deploy_wasm"));

    let spec_rv = b"rv64_spec";
    let spec_wa = b"wasm_spec";
    let ch_exp = b"{\"ch\":1}\n";
    let pf_exp = b"{\"pf\":1}\n";

    let rv_receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_rv64),
            TargetDescriptor::rv64im_default(),
            put_obj(&cas, &rv64_bytes),
            rv64_bytes.len() as u64,
            0,
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            Some(put_obj(&cas, spec_rv)),
            Some(put_export(&cas, ch_exp)),
            Some(put_export(&cas, pf_exp)),
            None,
            Vec::new(),
            CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(&rv64_words, false, CompositionStyle::Standalone),
            6,
            6,
            six_kernels(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );

    let wasm_receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AppAdmission,
            Some(bid),
            Some(did_wasm),
            TargetDescriptor::wasm_int_default(),
            put_obj(&cas, &smoke_bytes),
            smoke_bytes.len() as u64,
            0,
            kid,
            wasm_cone,
            wasm_mods.clone(),
            "root".into(),
            true,
            Some(put_obj(&cas, spec_wa)),
            Some(put_export(&cas, ch_exp)),
            Some(put_export(&cas, pf_exp)),
            None,
            Vec::new(),
            CostBound::from_linear(0, 11, 0, 3, 0, 2, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_niche(&smoke_bytes, false, CompositionStyle::Standalone),
            6,
            6,
            six_kernels(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );

    let adapter_digest = put_obj(&cas, &adapter_bytes);
    let adapter_receipt = AdmissionReceipt::new(
        ReceiptBody::executable(
            ReceiptKind::AdapterAdmission,
            None,
            None,
            TargetDescriptor::wasm_frame_adapter(),
            adapter_digest,
            adapter_bytes.len() as u64,
            0,
            kid,
            wasm_cone,
            wasm_mods.clone(),
            "root".into(),
            true,
            None,
            Some(put_export(&cas, ch_exp)),
            Some(put_export(&cas, pf_exp)),
            None,
            Vec::new(),
            CostBound::zero(),
            1,
            1,
            CompositionStyle::Standalone,
            classify_wasm_adapter_niche(&adapter_bytes),
            6,
            6,
            six_kernels(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );

    let rv_rid = put_receipt(&cas, &rv_receipt);
    let wa_rid = put_receipt(&cas, &wasm_receipt);
    let adp_rid = put_receipt(&cas, &adapter_receipt);

    // Index BOTH RV64 and Wasm receipts under the SAME BehaviorId.
    let mut idx = CandidateIndex::new(bid);
    let rv_e = rv_receipt.body.to_candidate_index_entry(rv_rid).unwrap();
    let wa_e = wasm_receipt.body.to_candidate_index_entry(wa_rid).unwrap();
    idx.insert_candidate(rv_e.clone());
    idx.set_active(&rv_e);
    idx.insert_candidate(wa_e.clone());
    idx.set_active(&wa_e);
    let idx_d = put_obj(&cas, &idx.to_json().to_canonical_string().into_bytes());
    write_head(
        &cas,
        &HeadSlot::Candidates(bid),
        idx_d,
        None,
        kid,
        wasm_cone,
        "dual rv64 + wasm index",
    );
    let mut arch = MapElitesArchive::new();
    arch.record(
        rv_receipt.body.niche,
        rv_receipt.body.to_candidate_metrics(rv_rid),
    );
    arch.record(
        wasm_receipt.body.niche,
        wasm_receipt.body.to_candidate_metrics(wa_rid),
    );
    let arch_d = put_obj(&cas, &arch.to_json().to_canonical_string().into_bytes());
    write_head(
        &cas,
        &HeadSlot::Archive(bid),
        arch_d,
        None,
        kid,
        TargetConeId::empty(),
        "dual archive",
    );
    write_head(
        &cas,
        &HeadSlot::Adapter(adapter_digest),
        adp_rid,
        None,
        kid,
        wasm_cone,
        "fixed adapter",
    );

    assert!(cas.check_recovery_invariant().is_ok());

    // 1. load_verified_executable loads exact raw .wasm bytes for wasm_int AND RV64 bytes for rv64im!
    let (loaded_wasm, wasm_td, wasm_body) = cas
        .load_verified_executable(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(loaded_wasm, smoke_bytes);
    assert_eq!(wasm_td.isa_profile, "wasm_int");
    assert_eq!(wasm_body.memory_mode, MemoryMode::Private);
    assert_eq!(wasm_body.target_cone_id, wasm_cone);

    let (loaded_rv, rv_td, rv_body) = cas
        .load_verified_executable(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im".into()),
                ..Default::default()
            },
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(loaded_rv, rv64_bytes);
    assert_eq!(rv_td.isa_profile, "rv64im");
    assert!(rv_body.target_cone_id.is_empty());

    // 2. Host capability probes isolate RV64 vs Wasm cleanly.
    let sel_w = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            Some(&HostCapabilities::wasm_private_default()),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_w.selected.receipt_id, wa_rid);

    let sel_r = cas
        .select_candidate(
            bid,
            &SelectionConstraints::default(),
            Some(&HostCapabilities::rv64_default()),
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(sel_r.selected.receipt_id, rv_rid);

    // 2b. Compile-time-safe VerifiedPayload accessors & resolve_verified_app_binary coexistence:
    //     wasm_int was inserted & promoted active LAST on the SAME BehaviorId, yet
    //     resolve_verified_app_binary MUST select the compatible RV64 receipt (never Wasm!).
    let resolved_rv = cas
        .resolve_verified_app_binary(bid, None, kid, Some(&root))
        .expect("resolve_verified_app_binary must filter to compatible rv64im receipt");
    assert_eq!(resolved_rv.receipt.receipt_id, rv_rid);
    assert!(!resolved_rv.is_wasm());
    assert_eq!(resolved_rv.rv64_words().unwrap(), &rv64_words);
    assert_eq!(
        resolved_rv.rv64_profile().unwrap(),
        wrela_admit::elf::Rv64ElfProfile::Standard64k
    );
    assert!(
        resolved_rv.wasm_bytes().is_err(),
        "RV64 executable must fail closed on wasm_bytes()"
    );

    let loaded_wasm_exec = cas
        .select_and_load_verified_executable(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&root),
        )
        .unwrap();
    assert!(loaded_wasm_exec.is_wasm());
    assert_eq!(
        loaded_wasm_exec.wasm_bytes().unwrap(),
        smoke_bytes.as_slice()
    );
    assert!(
        loaded_wasm_exec.rv64_words().is_err(),
        "Wasm executable must fail closed on rv64_words()"
    );
    assert!(
        loaded_wasm_exec.rv64_profile().is_err(),
        "Wasm executable must fail closed on rv64_profile()"
    );

    // 2c. When ONLY a wasm_int receipt exists under a BehaviorId, resolve_verified_app_binary
    //     MUST fail closed with a clean compatibility error (never returning empty RV64 words!).
    let wasm_only_bid = BehaviorId::new(sha256(b"wasm_only_behavior"));
    let mut wasm_only_body = wasm_receipt.body.clone();
    wasm_only_body.behavior_id = Some(wasm_only_bid);
    let wasm_only_rcpt = AdmissionReceipt::new(wasm_only_body, ReceiptTelemetry::now(1));
    let wasm_only_rid = put_receipt(&cas, &wasm_only_rcpt);
    let mut wasm_only_idx = CandidateIndex::new(wasm_only_bid);
    let wasm_only_e = wasm_only_rcpt
        .body
        .to_candidate_index_entry(wasm_only_rid)
        .unwrap();
    wasm_only_idx.insert_candidate(wasm_only_e.clone());
    wasm_only_idx.set_active(&wasm_only_e);
    let wasm_only_idx_d = put_obj(
        &cas,
        &wasm_only_idx.to_json().to_canonical_string().into_bytes(),
    );
    write_head(
        &cas,
        &HeadSlot::Candidates(wasm_only_bid),
        wasm_only_idx_d,
        None,
        kid,
        wasm_cone,
        "wasm only index",
    );
    let mut wasm_only_arch = MapElitesArchive::new();
    wasm_only_arch.record(
        wasm_only_rcpt.body.niche,
        wasm_only_rcpt.body.to_candidate_metrics(wasm_only_rid),
    );
    let wasm_only_arch_d = put_obj(
        &cas,
        &wasm_only_arch.to_json().to_canonical_string().into_bytes(),
    );
    write_head(
        &cas,
        &HeadSlot::Archive(wasm_only_bid),
        wasm_only_arch_d,
        None,
        kid,
        TargetConeId::empty(),
        "wasm only archive",
    );
    let wasm_only_err = cas
        .resolve_verified_app_binary(wasm_only_bid, None, kid, Some(&root))
        .expect_err("resolve_verified_app_binary MUST fail closed when only wasm_int exists");
    assert!(
        matches!(wasm_only_err, CasError::SelectionFailed { .. }),
        "expected SelectionFailed compatibility error, got: {wasm_only_err}"
    );
    assert!(
        wasm_only_err.to_string().contains("wasm32")
            || wasm_only_err.to_string().contains("host does not support"),
        "unexpected compatibility error message: {wasm_only_err}"
    );

    // 2d. target_modules missing WrelaTargets.Isa.Wasm MUST be rejected fail-closed!
    let mut missing_wasm_mod = wasm_receipt.body.clone();
    missing_wasm_mod.target_modules = vec!["WrelaTargets.Isa.WasmTarget".to_string()];
    assert!(
        missing_wasm_mod.validate_for_admission().is_err(),
        "Wasm receipt missing WrelaTargets.Isa.Wasm in target_modules must fail validation"
    );

    // 3. Separate adapter verification succeeds for exact digest and fails closed for wrong digest.
    let verified_adp = cas
        .verify_adapter_head(adapter_digest, kid, Some(&root))
        .unwrap();
    assert_eq!(verified_adp.artifact_bytes, adapter_bytes);
    assert_eq!(verified_adp.target.isa_profile, "wasm_frame_adapter");
    assert!(
        cas.verify_adapter_head(sha256(b"wrong_adapter"), kid, Some(&root))
            .is_err()
    );

    // 4. Target-cone tamper isolation: clone lean/targets into temp root and mutate 1 byte of WasmTarget.lean.
    //    Wasm app + adapter receipts MUST FAIL CLOSED, while the RV64 receipt for the SAME BehaviorId stays 100% VALID!
    let tampered_root = dir.join("tampered_root");
    let tgt_dir = tampered_root.join("lean/targets/WrelaTargets/Isa");
    fs::create_dir_all(&tgt_dir).unwrap();
    fs::copy(
        root.join("lean/targets/WrelaTargets/Isa/Wasm.lean"),
        tgt_dir.join("Wasm.lean"),
    )
    .unwrap();
    let mut mutated =
        fs::read_to_string(root.join("lean/targets/WrelaTargets/Isa/WasmTarget.lean")).unwrap();
    mutated.push_str("\n-- tampered byte\n");
    fs::write(tgt_dir.join("WasmTarget.lean"), mutated).unwrap();

    let wasm_err = cas
        .load_verified_executable(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
            kid,
            Some(&tampered_root),
        )
        .expect_err("tampered WasmTarget cone MUST fail closed for wasm_int receipt");
    assert!(
        matches!(wasm_err, CasError::SelectionFailed { .. }),
        "expected SelectionFailed (TargetConeIdMismatch), got: {wasm_err}"
    );
    let adp_err = cas
        .verify_adapter_head(adapter_digest, kid, Some(&tampered_root))
        .expect_err("tampered WasmTarget cone MUST fail closed for adapter receipt");
    assert!(matches!(adp_err, CasError::TargetConeIdMismatch { .. }));

    // RV64 receipt under the EXACT SAME BehaviorId remains 100% valid & loadable!
    let (still_rv, _, _) = cas
        .load_verified_executable(
            bid,
            &SelectionConstraints {
                target_name: Some("rv64im".into()),
                ..Default::default()
            },
            kid,
            Some(&tampered_root),
        )
        .expect("RV64 receipt MUST remain 100% valid when Wasm target cone changes");
    assert_eq!(still_rv, rv64_bytes);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn live_six_kernel_wasm_smoke_adapter_coexistence_and_negative_gates() {
    let root = repo_root();
    let dir = temp_dir("live_six_kernel_wasm");
    let cas_dir = dir.join(".cas");
    let admit_bin = env!("CARGO_BIN_EXE_wrela-admit");
    let defaults = fs::read(root.join("wrela/defaults.wrela")).unwrap();

    let smoke_dir = root.join("cas_seed/targets/wasm/smoke");
    let adapter_dir = root.join("cas_seed/targets/wasm/adapter");
    let smoke_wasm = smoke_dir.join("smoke_add_u64.wasm");
    let smoke_spec = smoke_dir.join("smoke_add_u64.wrela");
    let smoke_ch = smoke_dir.join("smoke_add_u64_challenge.lean");
    let smoke_sol = smoke_dir.join("smoke_add_u64_solution.lean");
    let adapter_wasm = adapter_dir.join("frame_adapter.wasm");
    let adapter_sol = adapter_dir.join("frame_adapter_solution.lean");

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
        max_mem_bytes: WASM_STANDARD_MEM_BYTES,
        memory_mode: CanonMemoryMode::Private,
        extra_constraints: Vec::new(),
    };
    let beh_tlv = encode_beh_tlv(&beh);
    let dep_tlv = encode_dep_tlv(&dep);
    let bid = compute_behavior_id(&defaults, &beh_tlv, &[]);
    let did = compute_deploy_id(bid, &dep_tlv);

    let beh_p = dir.join("beh.tlv");
    let dep_p = dir.join("dep.tlv");
    fs::write(&beh_p, &beh_tlv).unwrap();
    fs::write(&dep_p, &dep_tlv).unwrap();

    let cost_csv = CostBound::from_linear(0, 11, 0, 3, 0, 2, 0, 0).to_csv();

    // 1. Live 6/6 sandboxed `wrela-admit admit --target wasm_int` for smoke_add_u64.wasm!
    let out = Command::new(admit_bin)
        .args([
            "admit",
            "--spec",
            smoke_spec.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            smoke_wasm.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--cost",
            &cost_csv,
            "--challenge-lean",
            smoke_ch.to_str().unwrap(),
            "--solution-lean",
            smoke_sol.to_str().unwrap(),
            "--behavior-id",
            &bid.to_hex(),
            "--deploy-id",
            &did.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "live 6/6 wasm_int smoke admission failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let sj = parse_json(std::str::from_utf8(&out.stdout).unwrap()).unwrap();
    let smoke_rid = sj.req_str("receipt_id").unwrap().to_string();
    let verdict = sj.req_object("verdict").unwrap();
    assert_eq!(verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(verdict.req_u64("kernels_total").unwrap(), 6);
    assert!(verdict.req_bool("sandboxed").unwrap());
    assert_eq!(sj.req_str("isa_profile").unwrap(), "wasm_int");
    assert_eq!(sj.req_str("artifact_format").unwrap(), "wasm_module_bytes");
    assert_eq!(sj.req_str("memory_mode").unwrap(), "private");
    let cone_hex = sj.req_str("target_cone_id").unwrap();
    assert_ne!(cone_hex, TargetConeId::empty().to_hex());

    // 2. Live 6/6 sandboxed `wrela-admit admit-adapter` for frame_adapter.wasm!
    let adp_out = Command::new(admit_bin)
        .args([
            "admit-adapter",
            "--bin",
            adapter_wasm.to_str().unwrap(),
            "--solution-lean",
            adapter_sol.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        adp_out.status.success(),
        "live 6/6 adapter admission failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&adp_out.stdout),
        String::from_utf8_lossy(&adp_out.stderr)
    );
    let aj = parse_json(std::str::from_utf8(&adp_out.stdout).unwrap()).unwrap();
    let adp_verdict = aj.req_object("verdict").unwrap();
    assert_eq!(adp_verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(adp_verdict.req_u64("kernels_total").unwrap(), 6);
    assert!(adp_verdict.req_bool("sandboxed").unwrap());
    assert_eq!(aj.req_str("isa_profile").unwrap(), "wasm_frame_adapter");
    assert_eq!(aj.req_str("target_cone_id").unwrap(), cone_hex);

    // 3. Negative gates (ZERO CAS leaks into a fresh negative CAS dir):
    //    (a) Requesting wasm_frame_adapter as an app target MUST fail closed.
    let neg_cas = dir.join(".cas_neg");
    let bad_prof = Command::new(admit_bin)
        .args([
            "admit",
            "--spec",
            smoke_spec.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            smoke_wasm.to_str().unwrap(),
            "--target",
            "wasm_frame_adapter",
            "--cost",
            &cost_csv,
            "--challenge-lean",
            smoke_ch.to_str().unwrap(),
            "--solution-lean",
            smoke_sol.to_str().unwrap(),
            "--behavior-id",
            &bid.to_hex(),
            "--deploy-id",
            &did.to_hex(),
            "--cas",
            neg_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_prof.status.success());
    assert!(!neg_cas.exists());

    //    (b) Tampered .wasm artifact bytes MUST fail closed with 0 CAS leaks!
    let mut bad_bytes = fs::read(&smoke_wasm).unwrap();
    *bad_bytes.last_mut().unwrap() ^= 0x01;
    let bad_wasm_p = dir.join("tampered.wasm");
    fs::write(&bad_wasm_p, &bad_bytes).unwrap();
    let bad_art = Command::new(admit_bin)
        .args([
            "admit",
            "--spec",
            smoke_spec.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            bad_wasm_p.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--cost",
            &cost_csv,
            "--challenge-lean",
            smoke_ch.to_str().unwrap(),
            "--solution-lean",
            smoke_sol.to_str().unwrap(),
            "--behavior-id",
            &bid.to_hex(),
            "--deploy-id",
            &did.to_hex(),
            "--cas",
            neg_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_art.status.success());
    assert!(!neg_cas.exists());

    //    (c) Tampered adapter bytes MUST fail closed with 0 CAS leaks!
    let mut bad_adp = fs::read(&adapter_wasm).unwrap();
    *bad_adp.last_mut().unwrap() ^= 0x01;
    let bad_adp_p = dir.join("tampered_adapter.wasm");
    fs::write(&bad_adp_p, &bad_adp).unwrap();
    let bad_adp_res = Command::new(admit_bin)
        .args([
            "admit-adapter",
            "--bin",
            bad_adp_p.to_str().unwrap(),
            "--solution-lean",
            adapter_sol.to_str().unwrap(),
            "--cas",
            neg_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_adp_res.status.success());
    assert!(!neg_cas.exists());

    //    (d) LIVE ADVERSARIAL REGRESSION #1: Mismatched canonical spec (`sub_u64` instead of `add_u64`)
    //        MUST fail closed with 0 CAS leaks!
    let sub_beh = CanonBehavior::Pure(CanonPure {
        name: "sub_u64".into(),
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
            op: CanonBinOp::Ge,
            lhs: Box::new(CanonExpr::Var("a".into())),
            rhs: Box::new(CanonExpr::Var("b".into())),
        },
        accept: CanonExpr::BoolLit(true),
        ensure: CanonExpr::BinOp {
            op: CanonBinOp::Eq,
            lhs: Box::new(CanonExpr::Var("result".into())),
            rhs: Box::new(CanonExpr::BinOp {
                op: CanonBinOp::Sub,
                lhs: Box::new(CanonExpr::Var("a".into())),
                rhs: Box::new(CanonExpr::Var("b".into())),
            }),
        },
        tie: CanonTiePolicy::Any,
    });
    let sub_spec_src = "canonical pure sub_u64(a: U64, b: U64) -> U64 {\n  dom (a >= b);\n  accept iff true;\n  ensure (result == (a - b));\n  tie any;\n}\ndeploy {\n  checker_version 1;\n  target wasm_int;\n  budget steps <= 0 / 1 * n + 0 * log2(n) + 0 * n ^ 2 + 64;\n  max_effects <= 0;\n  max_mem_bytes <= 2359296;\n  memory_mode private;\n}\n";
    let sub_beh_tlv = encode_beh_tlv(&sub_beh);
    let sub_bid = compute_behavior_id(&defaults, &sub_beh_tlv, &[]);
    let sub_did = compute_deploy_id(sub_bid, &dep_tlv);
    let sub_spec_p = dir.join("sub_u64.wrela");
    let sub_beh_p = dir.join("sub_beh.tlv");
    fs::write(&sub_spec_p, sub_spec_src).unwrap();
    fs::write(&sub_beh_p, &sub_beh_tlv).unwrap();
    let mismatch_res = Command::new(admit_bin)
        .args([
            "admit",
            "--spec",
            sub_spec_p.to_str().unwrap(),
            "--behavior-tlv",
            sub_beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            smoke_wasm.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--cost",
            &cost_csv,
            "--challenge-lean",
            smoke_ch.to_str().unwrap(),
            "--solution-lean",
            smoke_sol.to_str().unwrap(),
            "--behavior-id",
            &sub_bid.to_hex(),
            "--deploy-id",
            &sub_did.to_hex(),
            "--cas",
            neg_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !mismatch_res.status.success(),
        "mismatched sub_u64 spec MUST fail closed!"
    );
    assert!(!neg_cas.exists());

    //    (e) LIVE ADVERSARIAL REGRESSION #2: Forged disconnected Challenge.lean defining dummy
    //        `candidateSpec { ExpectedResult := True, SecretIsolationRequired := false }`
    //        MUST fail closed with 0 CAS leaks!
    let forged_ch = dir.join("forged_disconnected_challenge.lean");
    let forged_sol = dir.join("forged_disconnected_solution.lean");
    let forged_ch_src = format!(
        "{}\n\
def candidateSpec : WrelaTargets.Isa.WasmTarget.WasmPrivateBehavior :=\n\
  {{ InputDomain := fun _ _ _ => True, modeArg := fun _ _ => 0#32, inLenArg := fun _ _ => 0#32,\n\
    ExpectedResult := fun _ _ _ _ _ _ _ => True, SecretIsolationRequired := false }}\n",
        fs::read_to_string(&smoke_ch)
            .unwrap()
            .replace("TotalCorrectWasmCanon", "TotalCorrectWasmPrivate")
            .replace("WithinBudgetWasmCanon", "WithinBudgetWasmPrivate")
    );
    fs::write(&forged_ch, &forged_ch_src).unwrap();
    fs::write(&forged_sol, &forged_ch_src).unwrap();
    let forged_res = Command::new(admit_bin)
        .args([
            "admit",
            "--spec",
            smoke_spec.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            smoke_wasm.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--cost",
            &cost_csv,
            "--challenge-lean",
            forged_ch.to_str().unwrap(),
            "--solution-lean",
            forged_sol.to_str().unwrap(),
            "--behavior-id",
            &bid.to_hex(),
            "--deploy-id",
            &did.to_hex(),
            "--cas",
            neg_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !forged_res.status.success(),
        "forged disconnected candidateSpec Challenge.lean MUST fail closed!"
    );
    assert!(!neg_cas.exists());

    //    (f) LIVE ADVERSARIAL REGRESSION #3: Cheated `--cost 0,0,0,0,0,0,0,0` MUST fail closed with 0 CAS leaks!
    let zero_cost_csv = CostBound::from_linear(0, 0, 0, 0, 0, 0, 0, 0).to_csv();
    let zero_cost_ch = dir.join("zero_cost_challenge.lean");
    let zero_cost_ch_src = fs::read_to_string(&smoke_ch)
        .unwrap()
        .replace("constVal := 11", "constVal := 0")
        .replace("constVal := 3", "constVal := 0")
        .replace("constVal := 2", "constVal := 0");
    fs::write(&zero_cost_ch, &zero_cost_ch_src).unwrap();
    let zero_cost_res = Command::new(admit_bin)
        .args([
            "admit",
            "--spec",
            smoke_spec.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            smoke_wasm.to_str().unwrap(),
            "--target",
            "wasm_int",
            "--cost",
            &zero_cost_csv,
            "--challenge-lean",
            zero_cost_ch.to_str().unwrap(),
            "--solution-lean",
            smoke_sol.to_str().unwrap(),
            "--behavior-id",
            &bid.to_hex(),
            "--deploy-id",
            &did.to_hex(),
            "--cas",
            neg_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !zero_cost_res.status.success(),
        "cheated zero --cost 0,0,0,0,0,0,0,0 MUST fail closed!"
    );
    assert!(!neg_cas.exists());

    // 4. Verify live CAS loads the exact admitted raw bytes cleanly.
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();
    let (cas_smoke, _, _) = cas
        .load_verified_executable(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
            kid,
            Some(&root),
        )
        .unwrap();
    assert_eq!(cas_smoke, fs::read(&smoke_wasm).unwrap());
    let adp_d = Digest::from_hex(aj.req_str("adapter_sha256").unwrap()).unwrap();
    let verified_adp = cas.verify_adapter_head(adp_d, kid, Some(&root)).unwrap();
    assert_eq!(
        verified_adp.artifact_bytes,
        fs::read(&adapter_wasm).unwrap()
    );
    assert_eq!(
        cas.select_candidate(
            bid,
            &SelectionConstraints {
                target_name: Some("wasm_int".into()),
                ..Default::default()
            },
            None,
            kid,
            Some(&root),
        )
        .unwrap()
        .selected
        .receipt_id
        .to_hex(),
        smoke_rid
    );

    let _ = fs::remove_dir_all(&dir);
}
