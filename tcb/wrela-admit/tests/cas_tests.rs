use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::*;
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, target_cone_identity_digest};
use wrela_admit::sha256::{BehaviorId, DeployId, sha256};

static CAS_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas() -> (PathBuf, CasStore) {
    let seq = CAS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_admit_cas_test_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    let store = CasStore::new(&dir);
    (dir, store)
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

fn make_app_receipt(
    bid: BehaviorId,
    core_kernel_id: CoreKernelId,
    words: &[u32],
    cost: CostVec,
) -> (AdmissionReceipt, Vec<Vec<u8>>) {
    make_app_receipt_with_cone(
        bid,
        core_kernel_id,
        TargetConeId::empty(),
        Vec::new(),
        words,
        cost,
    )
}

fn make_app_receipt_with_cone(
    bid: BehaviorId,
    core_kernel_id: CoreKernelId,
    target_cone_id: TargetConeId,
    target_modules: Vec<String>,
    words: &[u32],
    cost: CostVec,
) -> (AdmissionReceipt, Vec<Vec<u8>>) {
    let bin_bytes = encode_program_bytes(words);
    let spec_bytes = b"spec demo {}".to_vec();
    let proof_bytes = b"{\"export\":1}".to_vec();
    let body = ReceiptBody {
        schema_version: 3,
        kind: ReceiptKind::AppAdmission,
        behavior_id: Some(bid),
        deploy_id: Some(DeployId::new(sha256(b"deploy"))),
        core_kernel_id,
        target_cone_id,
        target_modules,
        checker_mode: "root".to_string(),
        sandboxed: true,
        spec_digest: Some(sha256(&spec_bytes)),
        bin_digest: sha256(&bin_bytes),
        challenge_export_digest: None,
        proof_export_digest: Some(sha256(&proof_bytes)),
        solution_source_digest: None,
        stdlib_digest: None,
        cost_bound: CostBound::from_linear(0, cost.alu, 0, cost.mem, 0, cost.branch, 0, cost.mul_div),
        min_n: 1,
        representative_n: 1,
        representative_cost: cost,
        code_bytes: bin_bytes.len() as u64,
        composition_style: CompositionStyle::Standalone,
        niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
        kernels_ok: 6,
        kernels_total: 6,
        kernel_names: six_kernels(),
    };
    (
        AdmissionReceipt::new(body, ReceiptTelemetry::now(12)),
        vec![bin_bytes, spec_bytes, proof_bytes],
    )
}

fn admit_helper(
    store: &CasStore,
    receipt: &AdmissionReceipt,
    blobs: &[Vec<u8>],
    promote: bool,
    strict_5d: bool,
) -> Result<AppAdmissionOutcome, CasError> {
    let refs: Vec<&[u8]> = blobs.iter().map(Vec::as_slice).collect();
    store.admit_verified_app(receipt, &refs, promote, strict_5d)
}

#[test]
fn install_chain_tamper_detection_and_recovery_guard() {
    let (dir, store) = temp_cas();
    let kid = CoreKernelId::new(sha256(b"kernel_v1"));
    let bid = BehaviorId::new(sha256(b"behavior_1"));

    let (r1, b1) = make_app_receipt(
        bid,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
    );
    let out1 = admit_helper(&store, &r1, &b1, false, false).unwrap();
    assert!(out1.was_genesis);
    assert!(out1.promoted_head_record.is_some());

    let (r2, b2) = make_app_receipt(
        bid,
        kid,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
    );
    let out2 = admit_helper(&store, &r2, &b2, true, false).unwrap();
    assert!(!out2.was_genesis);
    let head2 = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
    let chain = store
        .verify_install_chain(&HeadSlot::App(bid), head2.record_digest)
        .unwrap();
    assert_eq!(chain.len(), 2);
    assert_eq!(chain[0].1.prev_record_digest, Some(chain[1].0));

    let exec = store.resolve_verified_app_binary(bid, None, kid, None).unwrap();
    assert_eq!(exec.words, vec![0x0020_0513, 0x0000_8067]);
    assert_eq!(exec.lineage_len, 2);

    let stale_kid = CoreKernelId::new(sha256(b"kernel_v2"));
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, stale_kid, None),
        Err(CasError::CoreKernelIdMismatch { .. })
    ));

    // Tampering with verified object, historical InstallRecord, or head fails closed.
    let bin_path = store.object_path(r2.body.bin_digest);
    let orig_bytes = fs::read(&bin_path).unwrap();
    fs::write(&bin_path, b"TAMPERED").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, None),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&bin_path, &orig_bytes).unwrap();

    let genesis_rec_path = store.object_path(chain[1].0);
    let orig_genesis = fs::read(&genesis_rec_path).unwrap();
    fs::write(&genesis_rec_path, b"{\"tampered\":true}").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, None),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&genesis_rec_path, &orig_genesis).unwrap();

    let head_path = store.head_path(&HeadSlot::App(bid));
    let orig_head = fs::read(&head_path).unwrap();
    fs::write(
        &head_path,
        format!("{{\"record_digest\":\"{}\",\"head_sha256\":\"{}\"}}", head2.record_digest, sha256(b"wrong")),
    )
    .unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, None),
        Err(CasError::CorruptHead { .. })
    ));
    fs::write(&head_path, &orig_head).unwrap();

    // Deleting head while receipts exist triggers RecoveryRequired fail-closed!
    fs::remove_file(store.head_path(&HeadSlot::App(bid))).unwrap();
    assert!(matches!(
        store.check_recovery_invariant(),
        Err(CasError::RecoveryRequired { .. })
    ));
    let (r3, b3) = make_app_receipt(
        bid,
        kid,
        &[0x0030_0513, 0x0000_8067],
        CostVec { alu: 6, mem: 4, branch: 2, mul_div: 0 },
    );
    assert!(matches!(
        admit_helper(&store, &r3, &b3, true, false),
        Err(CasError::RecoveryRequired { .. })
    ));

    store
        .recover_app_head(bid, r2.receipt_id, kid, None, "operator recovery", false)
        .unwrap();
    assert!(store.resolve_verified_app_binary(bid, None, kid, None).is_ok());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pure_verified_cas_layout_and_zstd_export_roundtrip_and_tamper() {
    let (dir, store) = temp_cas();
    store.ensure_verified_layout().unwrap();
    assert!(!dir.join("unverified").exists());
    assert!(!dir.join("verified").exists());
    assert!(dir.join("objects").is_dir());
    assert!(dir.join("receipts").is_dir());
    assert!(dir.join("heads/app").is_dir());

    let mut big_ndjson = String::new();
    for i in 0..400 {
        big_ndjson.push_str(&format!("{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"WrelaConst_{i}\"}}}}\n"));
    }
    let raw_bytes = big_ndjson.as_bytes();
    let raw_digest = sha256(raw_bytes);
    let encoded = CasStore::encode_export_for_storage(raw_bytes).unwrap();
    assert!(is_zstd_bytes(&encoded));
    assert_eq!(&encoded[..4], &ZSTD_MAGIC);
    assert!(encoded.len() < raw_bytes.len() / 2);

    let (stored_digest, _) = store.put_verified_export_object(raw_bytes).unwrap();
    assert_eq!(stored_digest, raw_digest);
    assert_eq!(store.get_verified_export_object(stored_digest).unwrap(), raw_bytes);

    let obj_path = store.object_path(stored_digest);
    let mut flipped = fs::read(&obj_path).unwrap();
    let last = flipped.len() - 1;
    flipped[last] ^= 0x01;
    fs::write(&obj_path, &flipped).unwrap();
    assert!(matches!(
        store.get_verified_export_object(stored_digest),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&obj_path, &encoded).unwrap();
    assert_eq!(store.get_verified_export_object(stored_digest).unwrap(), raw_bytes);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m5_m6_m7_m8_l4_atomicity_recover_guard_epoch_upgrade_quorum_and_strict5d() {
    let (dir, store) = temp_cas();
    let kid1 = CoreKernelId::new(sha256(b"kernel_epoch_1"));
    let kid2 = CoreKernelId::new(sha256(b"kernel_epoch_2"));
    let bid = BehaviorId::new(sha256(b"behavior_sec"));

    let (r1, b1) = make_app_receipt(
        bid,
        kid1,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r1, &b1, false, false).unwrap();

    // Rejected --promote writes zero dangling receipts/blobs.
    let (r_worse, b_worse) = make_app_receipt(
        bid,
        kid1,
        &[0x0090_0513, 0x0000_8067],
        CostVec { alu: 20, mem: 8, branch: 4, mul_div: 0 },
    );
    assert!(matches!(
        admit_helper(&store, &r_worse, &b_worse, true, false),
        Err(CasError::PromotionRejected { .. })
    ));
    assert!(!store.receipt_path(r_worse.receipt_id).exists());
    assert!(!store.object_path(r_worse.body.bin_digest).exists());

    // recover_app_head refuses silent rollback without force_rollback=true.
    let (r2, b2) = make_app_receipt(
        bid,
        kid1,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r2, &b2, true, false).unwrap();
    let err_healthy = store
        .recover_app_head(bid, r1.receipt_id, kid1, None, "sneaky", false)
        .expect_err("recover must refuse overwriting healthy head");
    assert!(err_healthy.to_string().contains("--force-rollback"));

    // Missing archive head cannot allow silent rollback of healthy app head either!
    fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();
    assert!(matches!(
        store.recover_app_head(bid, r1.receipt_id, kid1, None, "sneaky arch", false),
        Err(CasError::InvalidInput(ref m)) if m.contains("--force-rollback")
    ));
    store
        .recover_app_head(bid, r2.receipt_id, kid1, None, "rebuild archive", false)
        .unwrap();
    assert!(store.head_path(&HeadSlot::Archive(bid)).is_file());

    // Epoch upgrade across core_kernel_id is allowed.
    let (r_epoch2, b_epoch2) = make_app_receipt(
        bid,
        kid2,
        &[0x0030_0513, 0x0000_8067],
        CostVec { alu: 12, mem: 5, branch: 3, mul_div: 0 },
    );
    admit_helper(&store, &r_epoch2, &b_epoch2, true, false).unwrap();

    // Degraded kernel quorum (5/6) and sandboxed=false rejected fail-closed.
    let (mut r_bad_q, b_bad_q) = make_app_receipt(
        bid,
        kid2,
        &[0x0040_0513, 0x0000_8067],
        CostVec { alu: 1, mem: 0, branch: 0, mul_div: 0 },
    );
    r_bad_q.body.kernels_ok = 5;
    r_bad_q.receipt_id = r_bad_q.body.receipt_id();
    assert!(matches!(
        admit_helper(&store, &r_bad_q, &b_bad_q, false, false),
        Err(CasError::CorruptReceipt { .. })
    ));

    let (mut r_unsbx, b_unsbx) = make_app_receipt(
        bid,
        kid2,
        &[0x0050_0513, 0x0000_8067],
        CostVec { alu: 1, mem: 0, branch: 0, mul_div: 0 },
    );
    r_unsbx.body.sandboxed = false;
    r_unsbx.receipt_id = r_unsbx.body.receipt_id();
    assert!(matches!(
        admit_helper(&store, &r_unsbx, &b_unsbx, false, false),
        Err(CasError::CorruptReceipt { ref reason, .. }) if reason.contains("sandboxed=false")
    ));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_h3_bare_relative_atomic_write_subprocess_entry() {
    if std::env::var_os("WRELA_CAS_BARE_REL_ATOMIC_TEST").is_none() {
        return;
    }
    atomic_write(Path::new("bare_state.json"), b"{\"ok\":true}\n")
        .expect("atomic_write must succeed for bare relative filename");
}

#[test]
fn stdlib_dag_toctou_checker_lineage_and_compiler_transitive_trust() {
    let (dir, store) = temp_cas();
    let kid = CoreKernelId::new(sha256(b"kernel_dag_c1"));
    let bid = BehaviorId::new(sha256(b"bid_dag_c1"));

    // 1. Bare relative atomic_write in isolated child process.
    let rel_dir = dir.join("bare_rel_cwd");
    fs::create_dir_all(&rel_dir).unwrap();
    let status = Command::new(std::env::current_exe().unwrap())
        .current_dir(&rel_dir)
        .env("WRELA_CAS_BARE_REL_ATOMIC_TEST", "1")
        .args(["--exact", "audit_h3_bare_relative_atomic_write_subprocess_entry", "--nocapture"])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(fs::read_to_string(rel_dir.join("bare_state.json")).unwrap(), "{\"ok\":true}\n");

    // 2. Reserved stdlib name rejected; valid BaseLib + DerivedLib DAG + TOCTOU guard.
    assert!(matches!(
        store.install_verified_stdlib(
            StdlibModulePayload {
                module_name: "Init",
                source_bytes: b"theorem x : True := trivial\n",
                olean_bytes: b"fake",
                export_bytes: b"{}\n",
                const_names: vec!["Init.x".into()],
                deps: Vec::new(),
                library_size: 10,
            },
            vec![bid],
            "Init",
            100,
            50,
            50,
            six_kernels(),
            kid,
            TargetConeId::empty(),
            Vec::new(),
            None,
            false,
            None,
        ),
        Err(CasError::InvalidInput(ref m)) if m.contains("reserved module")
    ));

    let (rec1, rcpt1, man1) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "BaseLib",
                source_bytes: b"theorem base_thm : True := trivial\n",
                olean_bytes: b"BASE_OLEAN",
                export_bytes: b"{\"mod\":\"BaseLib\"}\n",
                const_names: vec!["BaseLib.base_thm".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            "BaseLib",
            200,
            100,
            100,
            six_kernels(),
            kid,
            TargetConeId::empty(),
            Vec::new(),
            None,
            false,
            None,
        )
        .unwrap();
    assert_eq!(man1.modules.len(), 1);
    assert!(store.receipt_path(rcpt1).is_file());

    // Stale expected_parent_record=None during --append fails closed (TOCTOU guard).
    assert!(
        store
            .install_verified_stdlib(
                StdlibModulePayload {
                    module_name: "DerivedLib",
                    source_bytes: b"theorem d : True := trivial\n",
                    olean_bytes: b"DER_OLEAN",
                    export_bytes: b"{}\n",
                    const_names: vec!["DerivedLib.d".into()],
                    deps: vec!["BaseLib".into()],
                    library_size: 10,
                },
                vec![bid],
                "DerivedLib",
                200,
                110,
                90,
                six_kernels(),
                kid,
                TargetConeId::empty(),
                Vec::new(),
                None,
                true,
                None,
            )
            .unwrap_err()
            .to_string()
            .contains("concurrent modification")
    );

    let (_rec2, _rcpt2, man2) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "DerivedLib",
                source_bytes: b"theorem d : True := trivial\n",
                olean_bytes: b"DER_OLEAN",
                export_bytes: b"{\"mod\":\"DerivedLib\"}\n",
                const_names: vec!["DerivedLib.d".into()],
                deps: vec!["BaseLib".into()],
                library_size: 10,
            },
            vec![bid],
            "DerivedLib",
            200,
            110,
            90,
            six_kernels(),
            kid,
            TargetConeId::empty(),
            Vec::new(),
            None,
            true,
            Some(rec1),
        )
        .unwrap();
    assert_eq!(man2.modules.len(), 2);

    // 3. Stage-2 compiler admission, transitive trust, upgrade C1->C2, tamper, recovery.
    let mk_comp = |words: &[u32], tag: &str| {
        let bin = encode_program_bytes(words);
        let ch = format!("{{\"ch\":\"{tag}\"}}\n").into_bytes();
        let pf = format!("{{\"pf\":\"{tag}\"}}\n").into_bytes();
        let rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::CompilerAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: kid,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: sha256(&bin),
                challenge_export_digest: Some(sha256(&ch)),
                proof_export_digest: Some(sha256(&pf)),
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 8, 0, 0, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 8, mem: 0, branch: 1, mul_div: 0 },
                code_bytes: bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
            },
            ReceiptTelemetry::now(1),
        );
        (rcpt, bin, ch, pf)
    };
    let (c1, c1_bin, c1_ch, c1_pf) = mk_comp(&[0x0010_0513, 0x0000_8067], "c1");
    store
        .admit_verified_compiler(&c1, &[&c1_bin, &c1_ch, &c1_pf], "verified Stage-2 'c1'")
        .unwrap();

    let app_words = [0x0020_0513u32, 0x0000_8067u32];
    let app_bin = encode_program_bytes(&app_words);
    let app_spec = b"spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 2 }\n";
    let app_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: Some(DeployId::new(sha256(b"dep"))),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: format!("compiler:{}", c1.body.bin_digest),
            sandboxed: true,
            spec_digest: Some(sha256(app_spec)),
            bin_digest: sha256(&app_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 4,
            representative_cost: CostVec { alu: 4, mem: 0, branch: 1, mul_div: 0 },
            code_bytes: app_bin.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&app_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
        },
        ReceiptTelemetry::now(1),
    );
    store.admit_verified_app(&app_rcpt, &[&app_bin, app_spec], false, false).unwrap();

    // Upgrade C1 -> C2 preserves historical App compiled by C1.
    let (c2, c2_bin, c2_ch, c2_pf) = mk_comp(&[0x0030_0513, 0x0000_8067], "c2");
    store
        .admit_verified_compiler(&c2, &[&c2_bin, &c2_ch, &c2_pf], "verified Stage-2 'c2'")
        .unwrap();
    assert!(store.resolve_verified_app_binary(bid, None, kid, None).is_ok());

    // Tampering C1 proof export fails closed on App resolution.
    let pf_path = store.object_path(sha256(&c1_pf));
    let orig_pf = fs::read(&pf_path).unwrap();
    fs::write(&pf_path, b"TAMPERED").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, None),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&pf_path, &orig_pf).unwrap();
    assert!(store.resolve_verified_app_binary(bid, None, kid, None).is_ok());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn target_cone_selective_invalidation_and_zstd_level_invariance_and_dummy_cone_guard() {
    let (dir, store) = temp_cas();
    let repo = dir.join("fake_repo");
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Isa")).unwrap();
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Domains")).unwrap();
    fs::write(repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"), "-- q v1\n").unwrap();
    fs::write(repo.join("lean/targets/WrelaTargets/Domains/SecHw.lean"), "-- s v1\n").unwrap();

    let kid = CoreKernelId::new(sha256(b"sel_kid"));
    let bid_rv64 = BehaviorId::new(sha256(b"bid_rv64"));
    let bid_q = BehaviorId::new(sha256(b"bid_q"));
    let bid_s = BehaviorId::new(sha256(b"bid_s"));
    let q_mods = vec!["WrelaTargets.Isa.Quantum".to_string()];
    let s_mods = vec!["WrelaTargets.Domains.SecHw".to_string()];
    let q_cone = target_cone_identity_digest(&repo, &q_mods).unwrap();
    let s_cone = target_cone_identity_digest(&repo, &s_mods).unwrap();

    let (r_rv, b_rv) = make_app_receipt(bid_rv64, kid, &[0x0010_0513, 0x0000_8067], CostVec { alu: 4, mem: 0, branch: 1, mul_div: 0 });
    let (r_q, b_q) = make_app_receipt_with_cone(bid_q, kid, q_cone, q_mods.clone(), &[0x0020_0513, 0x0000_8067], CostVec { alu: 6, mem: 0, branch: 1, mul_div: 0 });
    let (r_s, b_s) = make_app_receipt_with_cone(bid_s, kid, s_cone, s_mods, &[0x0030_0513, 0x0000_8067], CostVec { alu: 5, mem: 0, branch: 1, mul_div: 0 });
    admit_helper(&store, &r_rv, &b_rv, false, false).unwrap();
    admit_helper(&store, &r_q, &b_q, false, false).unwrap();
    admit_helper(&store, &r_s, &b_s, false, false).unwrap();

    // Dummy target cone cannot bypass monotone promotion of valid pure RV64 head.
    let (r_slow_q, b_slow_q) = make_app_receipt_with_cone(bid_rv64, kid, q_cone, q_mods, &[0x0040_0513, 0x0000_8067], CostVec { alu: 20, mem: 0, branch: 1, mul_div: 0 });
    let refs_sq: Vec<&[u8]> = b_slow_q.iter().map(Vec::as_slice).collect();
    assert!(matches!(
        store.admit_verified_app_with_repo_root(&r_slow_q, &refs_sq, true, false, Some(&repo)),
        Err(CasError::PromotionRejected { .. })
    ));

    // Edit Quantum.lean -> invalidates ONLY Quantum receipt!
    fs::write(repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"), "-- q v2\n").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid_q, None, kid, Some(&repo)),
        Err(CasError::TargetConeIdMismatch { .. })
    ));
    assert!(store.resolve_verified_app_binary(bid_rv64, None, kid, Some(&repo)).is_ok());
    assert!(store.resolve_verified_app_binary(bid_s, None, kid, Some(&repo)).is_ok());

    // Uncompressed export digest is identical across zstd levels -1, -3, -9.
    let raw = "{\"in\":0,\"str\":{\"pre\":0,\"str\":\"WrelaNode\"}}\n".repeat(100);
    let raw_b = raw.as_bytes();
    let zstd_bin = find_zstd_bin().unwrap();
    for lvl in ["-1", "-3", "-9"] {
        let mut child = Command::new(&zstd_bin)
            .args(["-q", lvl, "-c"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(raw_b).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        assert_eq!(CasStore::uncompressed_export_digest(&out.stdout).unwrap(), sha256(raw_b));
    }

    let _ = fs::remove_dir_all(&dir);
}
