use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_gate::cas::*;
use wrela_gate::elf::encode_program_bytes;
use wrela_gate::kernel_id::KernelId;
use wrela_gate::policy::{
    ArchiveInsertOutcome, CompositionStyle, DominanceVerdict, MdlReport, classify_rv64_niche,
};
use wrela_gate::zstd_codec::{ZSTD_MAGIC, is_zstd_bytes};
use wrela_spec::{BehaviorId, CostBound, CostVec, DeployId, sha256};

static CAS_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas() -> (PathBuf, CasStore) {
    let seq = CAS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_cas_test_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    let store = CasStore::new(&dir);
    (dir, store)
}

fn make_app_receipt(
    bid: BehaviorId,
    kernel_id: KernelId,
    words: &[u32],
    cost: CostVec,
) -> (AdmissionReceipt, Vec<Vec<u8>>) {
    let bin_bytes = encode_program_bytes(words);
    let spec_bytes = b"spec demo {}".to_vec();
    let proof_bytes = b"{\"export\":1}".to_vec();
    let bin_digest = sha256(&bin_bytes);
    let spec_digest = sha256(&spec_bytes);
    let proof_digest = sha256(&proof_bytes);
    let body = ReceiptBody {
        schema_version: 2,
        kind: ReceiptKind::AppAdmission,
        behavior_id: Some(bid),
        deploy_id: Some(DeployId::new(sha256(b"deploy"))),
        kernel_id,
        checker_mode: "root".to_string(),
        sandboxed: true,
        spec_digest: Some(spec_digest),
        bin_digest,
        challenge_export_digest: None,
        proof_export_digest: Some(proof_digest),
        solution_source_digest: None,
        stdlib_digest: None,
        cost_bound: CostBound::from_linear(
            0,
            cost.alu,
            0,
            cost.mem,
            0,
            cost.branch,
            0,
            cost.mul_div,
        ),
        min_n: 1,
        representative_n: 1,
        representative_cost: cost,
        code_bytes: bin_bytes.len() as u64,
        composition_style: CompositionStyle::Standalone,
        niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
        kernels_ok: 6,
        kernels_total: 6,
        kernel_names: vec![
            "Lean default".to_string(),
            "Lean paranoid".to_string(),
            "lean4lean".to_string(),
            "nanoda".to_string(),
            "con-leche".to_string(),
            "con-ron".to_string(),
        ],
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
fn install_chain_tamper_detection_recovery_guard_and_gc() {
    let (dir, store) = temp_cas();
    let kid = KernelId::new(sha256(b"kernel_v1"));
    let bid = BehaviorId::new(sha256(b"behavior_1"));

    // 1. Genesis admission creates verified head + archive head.
    let (r1, b1) = make_app_receipt(
        bid,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
    );
    let out1 = admit_helper(&store, &r1, &b1, false, false).unwrap();
    assert!(out1.was_genesis);
    assert!(out1.promoted_head_record.is_some());

    // 2. Monotone improvement promotes & links prev_record_digest.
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

    // 3. Verified binary resolution checks SHA-256, lineage, and kernel_id.
    let exec = store
        .resolve_verified_app_binary(bid, None, kid)
        .expect("verified resolution must succeed");
    assert_eq!(exec.words, vec![0x0020_0513, 0x0000_8067]);
    assert_eq!(exec.lineage_len, 2);

    // Stale kernel_id fails closed!
    let stale_kid = KernelId::new(sha256(b"kernel_v2"));
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, stale_kid),
        Err(CasError::KernelIdMismatch { .. })
    ));

    // 4. Orphan blob deleted by canonical blob-traced GC while live chain stays intact.
    let orphan = store.put_verified_object(b"unreferenced garbage blob").unwrap();
    let gc_rep = store.gc(false).unwrap();
    assert_eq!(gc_rep.deleted_objects, 1);
    assert_eq!(gc_rep.deleted_receipts, 0);
    assert!(gc_rep.live_objects >= 6);
    assert!(matches!(
        store.get_verified_object(orphan),
        Err(CasError::NotFound { .. })
    ));
    // Both r1 and r2 binaries stay alive through the prev_record_digest chain!
    assert!(store.get_verified_object(r1.body.bin_digest).is_ok());
    assert!(store.get_verified_object(r2.body.bin_digest).is_ok());

    // 5. Tampering with a verified object, head checksum, or historical InstallRecord fails closed.
    let bin_path = store.object_path(r2.body.bin_digest);
    let orig_bytes = fs::read(&bin_path).unwrap();
    fs::write(&bin_path, b"TAMPERED").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&bin_path, &orig_bytes).unwrap();

    // Tamper with historical genesis InstallRecord in the prev_record_digest chain.
    let genesis_rec_path = store.object_path(chain[1].0);
    let orig_genesis = fs::read(&genesis_rec_path).unwrap();
    fs::write(&genesis_rec_path, b"{\"tampered\":true}").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&genesis_rec_path, &orig_genesis).unwrap();

    // Tamper with head checksum.
    let head_path = store.head_path(&HeadSlot::App(bid));
    let orig_head = fs::read(&head_path).unwrap();
    fs::write(
        &head_path,
        format!(
            "{{\"record_digest\":\"{}\",\"head_sha256\":\"{}\"}}",
            head2.record_digest,
            sha256(b"wrong")
        ),
    )
    .unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid),
        Err(CasError::CorruptHead { .. })
    ));
    fs::write(&head_path, &orig_head).unwrap();

    // 6. Deleting verified app head while receipts exist triggers RecoveryRequired fail-closed!
    fs::remove_file(store.head_path(&HeadSlot::App(bid))).unwrap();
    assert!(matches!(
        store.gc(false),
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

    // Explicit recovery restores missing head cleanly without --force-rollback.
    store
        .recover_app_head(bid, r2.receipt_id, kid, "operator recovery", false)
        .unwrap();
    assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn pure_verified_cas_layout_and_zstd_export_roundtrip_and_tamper() {
    let (dir, store) = temp_cas();
    let kid = KernelId::new(sha256(b"kernel_pure_v3"));
    let bid = BehaviorId::new(sha256(b"behavior_pure_v3"));

    // 1. Flattened pure-verified `.cas/` layout has NO `.cas/unverified/` and NO nested `.cas/verified/`.
    assert_eq!(store.objects_dir(), dir.join("objects"));
    assert_eq!(store.receipts_dir(), dir.join("receipts"));
    assert_eq!(store.heads_dir(), dir.join("heads"));
    store.ensure_verified_layout().unwrap();
    assert!(!dir.join("unverified").exists());
    assert!(!dir.join("verified").exists());
    assert!(dir.join("objects").is_dir());
    assert!(dir.join("receipts").is_dir());
    assert!(dir.join("heads").join("app").is_dir());
    assert!(dir.join("heads").join("archive").is_dir());
    assert!(dir.join("heads").join("checker").is_dir());
    assert_eq!(store.head_path(&HeadSlot::Compiler), dir.join("heads").join("compiler"));
    assert_eq!(store.head_path(&HeadSlot::Stdlib), dir.join("heads").join("stdlib"));

    // 2. Export cone stored with zstd compression starts with ZSTD_MAGIC, passes SHA-256 over
    //    stored bytes, and transparently decompresses via `get_verified_export_object`.
    let mut big_ndjson = String::new();
    for i in 0..400 {
        big_ndjson.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"WrelaConst_{i}\"}}}}\n"
        ));
    }
    let raw_bytes = big_ndjson.as_bytes();
    let encoded = CasStore::encode_export_for_storage(raw_bytes).unwrap();
    let digest = sha256(&encoded);
    assert!(is_zstd_bytes(&encoded), "export storage must use zstd compression");
    assert_eq!(&encoded[..4], &ZSTD_MAGIC);
    assert!(
        encoded.len() < raw_bytes.len() / 2,
        "expected strong zstd compression ({} vs {})",
        encoded.len(),
        raw_bytes.len()
    );

    let (stored_digest, stored_bytes) = store.put_verified_export_object(raw_bytes).unwrap();
    assert_eq!(stored_digest, digest);
    assert_eq!(stored_bytes, encoded);
    let raw_on_disk = store.get_verified_object(stored_digest).unwrap();
    assert_eq!(raw_on_disk, encoded);
    let restored = store.get_verified_export_object(stored_digest).unwrap();
    assert_eq!(restored, raw_bytes);

    // 3. Tampering with 1 bit of the compressed object fails closed with CorruptObject BEFORE decode!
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

    // 4. Uncompressed raw NDJSON object also reads cleanly through `get_verified_export_object`.
    let raw_uncompressed = b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"raw\"}}\n";
    let raw_dig = store.put_verified_object(raw_uncompressed).unwrap();
    assert_eq!(store.get_verified_export_object(raw_dig).unwrap(), raw_uncompressed);

    // 5. Admit an app receipt referencing the zstd export cone; GC retains it cleanly!
    let (mut r1, mut b1) = make_app_receipt(
        bid,
        kid,
        &[0x0050_0513, 0x0000_8067],
        CostVec { alu: 4, mem: 0, branch: 1, mul_div: 0 },
    );
    r1.body.proof_export_digest = Some(stored_digest);
    r1.receipt_id = r1.body.receipt_id();
    b1[2] = encoded;
    admit_helper(&store, &r1, &b1, false, false).unwrap();

    let gc_rep = store.gc(false).unwrap();
    // Only the unreferenced `raw_dig` object is deleted; the zstd export object stays live!
    assert_eq!(gc_rep.deleted_objects, 1);
    assert_eq!(store.get_verified_export_object(stored_digest).unwrap(), raw_bytes);
    assert!(!dir.join("unverified").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn m5_m6_m7_m8_l4_gc_dangling_receipts_recover_guard_epoch_upgrade_and_quorum() {
    let (dir, store) = temp_cas();
    let kid1 = KernelId::new(sha256(b"kernel_epoch_1"));
    let kid2 = KernelId::new(sha256(b"kernel_epoch_2"));
    let bid = BehaviorId::new(sha256(b"behavior_sec"));

    // 1. Genesis under epoch 1 (all blobs written inside admit_verified_app under lock — M7).
    let (r1, b1) = make_app_receipt(
        bid,
        kid1,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 10, mem: 4, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r1, &b1, false, false).unwrap();

    // 2. M5 atomicity: rejected --promote leaves zero dangling receipts or blobs!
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

    // 3. M5 GC cleans unreferenced unpromoted dominated receipts (zero dangling receipts after gc).
    admit_helper(&store, &r_worse, &b_worse, false, false).unwrap();
    assert!(store.receipt_path(r_worse.receipt_id).exists());
    let gc_rep = store.gc(false).unwrap();
    assert_eq!(gc_rep.deleted_receipts, 1);
    assert!(!store.receipt_path(r_worse.receipt_id).exists());
    assert!(!store.object_path(r_worse.body.bin_digest).exists());
    // Every remaining receipt on disk has all its referenced objects intact.
    let remaining = store.list_verified_receipts().unwrap();
    assert_eq!(remaining.len(), 1);
    for rec in &remaining {
        for obj in rec.body.referenced_object_digests() {
            assert!(store.get_verified_object(obj).is_ok());
        }
    }

    // 4. M6 recover_app_head refuses overwriting healthy head without force_rollback=true.
    let (r2, b2) = make_app_receipt(
        bid,
        kid1,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r2, &b2, true, false).unwrap();
    let err_healthy = store
        .recover_app_head(bid, r1.receipt_id, kid1, "sneaky rollback", false)
        .expect_err("recover must refuse overwriting healthy head without force_rollback");
    assert!(err_healthy.to_string().contains("--force-rollback"));
    // With force_rollback=true, explicit rollback succeeds and links lineage.
    store
        .recover_app_head(bid, r1.receipt_id, kid1, "explicit rollback", true)
        .unwrap();
    assert_eq!(
        store
            .resolve_verified_app_binary(bid, None, kid1)
            .unwrap()
            .receipt
            .receipt_id,
        r1.receipt_id
    );

    // 5. M8 promote allows kernel_id epoch upgrade even with equal/non-dominating cost!
    let (r_epoch2, b_epoch2) = make_app_receipt(
        bid,
        kid2,
        &[0x0030_0513, 0x0000_8067],
        CostVec { alu: 12, mem: 5, branch: 3, mul_div: 0 },
    );
    admit_helper(&store, &r_epoch2, &b_epoch2, true, false)
        .expect("epoch upgrade across kernel_id must be allowed");
    assert_eq!(
        store
            .resolve_verified_app_binary(bid, None, kid2)
            .unwrap()
            .receipt
            .receipt_id,
        r_epoch2.receipt_id
    );

    // 6. L4: degraded kernel quorum (5/6 or 5/5) is rejected at admission AND resolution!
    let (mut r_bad_q, b_bad_q) = make_app_receipt(
        bid,
        kid2,
        &[0x0040_0513, 0x0000_8067],
        CostVec { alu: 1, mem: 0, branch: 0, mul_div: 0 },
    );
    r_bad_q.body.kernels_ok = 5;
    r_bad_q.body.kernels_total = 6;
    r_bad_q.receipt_id = r_bad_q.body.receipt_id();
    assert!(matches!(
        admit_helper(&store, &r_bad_q, &b_bad_q, false, false),
        Err(CasError::CorruptReceipt { .. })
    ));

    // 7. L4: archive lookup path re-verifies arch_rec.kernel_id == expected_kernel_id!
    let (r_pareto, b_pareto) = make_app_receipt(
        bid,
        kid2,
        &[0x0050_0513, 0x0000_0013, 0x0000_8067],
        CostVec { alu: 7, mem: 5, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r_pareto, &b_pareto, false, false).unwrap();
    assert_eq!(
        store
            .resolve_verified_app_binary(bid, Some(r_pareto.receipt_id), kid2)
            .unwrap()
            .receipt
            .receipt_id,
        r_pareto.receipt_id
    );
    assert!(matches!(
        store.resolve_verified_app_binary(bid, Some(r_pareto.receipt_id), kid1),
        Err(CasError::KernelIdMismatch { ref context, .. }) if context.contains("archive head")
    ));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn l9_cas_recover_promote_stdlib_defense_and_gc_epoch_retention() {
    let (dir, store) = temp_cas();
    let kid1 = KernelId::new(sha256(b"kernel_l9_v1"));
    let kid2 = KernelId::new(sha256(b"kernel_l9_v2"));
    let bid = BehaviorId::new(sha256(b"behavior_l9"));

    // 1. Defense-in-depth: install_verified_stdlib rejects reserved module names directly in CAS.
    let bad_mdl = MdlReport {
        lib_name: "Init".to_string(),
        lib_size: 10,
        before_total: 100,
        after_total: 50,
        saved_units: 50,
        spec_count: 2,
    };
    assert!(matches!(
        store.install_verified_stdlib(
            StdlibModulePayload {
                module_name: "Init",
                source_bytes: b"theorem x : True := trivial\n",
                olean_bytes: b"fake_olean",
                export_bytes: b"{}\n",
                const_names: vec!["Init.x".to_string()],
                deps: Vec::new(),
                library_size: 10,
            },
            vec![bid],
            &bad_mdl,
            vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
            kid1,
            false,
            None,
        ),
        Err(CasError::InvalidInput(ref m)) if m.contains("reserved module")
    ));

    // 2. Genesis under kid1, then admit a non-promoted dominated candidate under kid2.
    let (r1, b1) = make_app_receipt(
        bid,
        kid1,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 8, mem: 2, branch: 1, mul_div: 0 },
    );
    admit_helper(&store, &r1, &b1, false, false).unwrap();

    let (r_new_epoch, b_new_epoch) = make_app_receipt(
        bid,
        kid2,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 20, mem: 8, branch: 4, mul_div: 0 },
    );
    admit_helper(&store, &r_new_epoch, &b_new_epoch, false, false).unwrap();

    // GC MUST retain r_new_epoch (and all its objects) because its kernel_id != head_rec.kernel_id!
    let gc_rep = store.gc(false).unwrap();
    assert_eq!(gc_rep.deleted_receipts, 0);
    assert!(store.receipt_path(r_new_epoch.receipt_id).is_file());
    assert!(store.get_verified_object(r_new_epoch.receipt_id).is_ok());
    assert!(store.get_verified_object(r_new_epoch.body.bin_digest).is_ok());

    // 3. promote_verified_app checks objects/<receipt_id> matches canonical bytes.
    let rec_obj_path = store.object_path(r_new_epoch.receipt_id);
    let orig_rec_obj = fs::read(&rec_obj_path).unwrap();
    fs::remove_file(&rec_obj_path).unwrap();
    assert!(matches!(
        store.promote_verified_app(bid, r_new_epoch.receipt_id, kid2, false),
        Err(CasError::NotFound { .. })
    ));
    fs::write(&rec_obj_path, &orig_rec_obj).unwrap();

    // Now promote succeeds cleanly across the epoch boundary!
    store
        .promote_verified_app(bid, r_new_epoch.receipt_id, kid2, false)
        .expect("new-epoch receipt retained across GC must promote cleanly");

    // 4. recover_app_head restores missing objects/<receipt_id> via put_verified_receipt.
    fs::remove_file(store.head_path(&HeadSlot::App(bid))).unwrap();
    fs::remove_file(&rec_obj_path).unwrap();
    store
        .recover_app_head(bid, r_new_epoch.receipt_id, kid2, "restore missing obj", false)
        .expect("recover_app_head must restore canonical receipt object");
    assert_eq!(
        store.get_verified_object(r_new_epoch.receipt_id).unwrap(),
        r_new_epoch.body.canonical_json_bytes()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stage3_sandboxed_receipt_archive_stdlib_recovery_compiler_sha_and_strict5d_min_n() {
    let (dir, store) = temp_cas();
    let kid1 = KernelId::new(sha256(b"kernel_s3_v1"));
    let kid2 = KernelId::new(sha256(b"kernel_s3_v2"));
    let bid = BehaviorId::new(sha256(b"behavior_s3"));
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    // 1. ReceiptBody.sandboxed == false is rejected at admission AND on read!
    let (mut r_unsbx, b_unsbx) = make_app_receipt(
        bid,
        kid1,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 10, mem: 2, branch: 1, mul_div: 0 },
    );
    r_unsbx.body.sandboxed = false;
    r_unsbx.receipt_id = r_unsbx.body.receipt_id();
    assert!(matches!(
        admit_helper(&store, &r_unsbx, &b_unsbx, false, false),
        Err(CasError::CorruptReceipt { ref reason, .. }) if reason.contains("sandboxed=false")
    ));

    // 2. Admit baseline with affine cost (n in [1..1024]): alu = 5*n + 0, mem = 1*n, branch = 3*n.
    let (mut r_base, b_base) = make_app_receipt(
        bid,
        kid1,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 5120, mem: 1024, branch: 3072, mul_div: 0 },
    );
    r_base.body.cost_bound = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0);
    r_base.body.min_n = 1;
    r_base.body.representative_n = 1024;
    r_base.body.representative_cost = r_base.body.cost_bound.eval(1024);
    r_base.receipt_id = r_base.body.receipt_id();
    admit_helper(&store, &r_base, &b_base, false, false).unwrap();

    // Candidate with 3.2x n=1 ALU regression MUST BE REJECTED under --strict-5d!
    let (mut r_reg, b_reg) = make_app_receipt(
        bid,
        kid1,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 3085, mem: 1024, branch: 2048, mul_div: 0 },
    );
    r_reg.body.cost_bound = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0);
    r_reg.body.min_n = 1;
    r_reg.body.representative_n = 1024;
    r_reg.body.representative_cost = r_reg.body.cost_bound.eval(1024);
    r_reg.receipt_id = r_reg.body.receipt_id();
    assert!(matches!(
        admit_helper(&store, &r_reg, &b_reg, true, true),
        Err(CasError::PromotionRejected {
            verdict: DominanceVerdict::Incomparable,
            ..
        })
    ));

    // 3. Missing `heads/archive/<bid>` triggers RecoveryRequired on gc & resolve, and recover restores it!
    fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();
    assert!(matches!(
        store.gc(false),
        Err(CasError::RecoveryRequired { .. })
    ));
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid1),
        Err(CasError::RecoveryRequired { .. })
    ));
    store
        .recover_app_head(bid, r_base.receipt_id, kid1, "restore missing archive", false)
        .expect("recover_app_head must restore missing archive head without --force-rollback");
    assert!(store.head_path(&HeadSlot::Archive(bid)).is_file());
    assert!(store.gc(false).is_ok());

    // 4. Stdlib persists StdlibAdmission receipt, checks kernel_id, and triggers RecoveryRequired when missing!
    let mdl = MdlReport {
        lib_name: "GoodLib".to_string(),
        lib_size: 20,
        before_total: 200,
        after_total: 100,
        saved_units: 100,
        spec_count: 2,
    };
    let (_, stdlib_rcpt_id, _) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "GoodLib",
                source_bytes: b"theorem ok : True := trivial\n",
                olean_bytes: b"good_lib_olean_bytes",
                export_bytes: b"{\"export\":\"good_lib\"}\n",
                const_names: vec!["GoodLib.ok".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            &mdl,
            six_kernels,
            kid1,
            false,
            None,
        )
        .unwrap();
    assert!(store.receipt_path(stdlib_rcpt_id).is_file());
    assert!(store.verify_verified_stdlib(kid1).unwrap().is_some());
    assert!(matches!(
        store.verify_verified_stdlib(kid2),
        Err(CasError::KernelIdMismatch { .. })
    ));
    // GC retains the StdlibAdmission receipt while heads/stdlib is healthy.
    let gc_with_stdlib = store.gc(false).unwrap();
    assert_eq!(gc_with_stdlib.deleted_receipts, 0);
    assert!(store.receipt_path(stdlib_rcpt_id).is_file());

    // Deleting heads/stdlib triggers RecoveryRequired, and recover_stdlib_head restores it!
    fs::remove_file(store.head_path(&HeadSlot::Stdlib)).unwrap();
    assert!(matches!(
        store.gc(false),
        Err(CasError::RecoveryRequired { .. })
    ));
    store
        .recover_stdlib_head(stdlib_rcpt_id, kid1, "restore stdlib", false)
        .expect("recover_stdlib_head must restore missing stdlib head");
    assert!(store.verify_verified_stdlib(kid1).unwrap().is_some());
    assert!(store.gc(false).is_ok());

    // 5. Tampering with Stage-2 verified compiler blob fails SHA-256 check in resolve_active_compiler!
    let comp_words = [0x0000_0513u32, 0x0000_8067u32];
    let comp_bytes = encode_program_bytes(&comp_words);
    let comp_digest = sha256(&comp_bytes);
    let comp_ch = CasStore::encode_export_for_storage(b"{\"compiler_ch\":1}\n").unwrap();
    let comp_pf = CasStore::encode_export_for_storage(b"{\"compiler_pf\":1}\n").unwrap();
    let comp_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::CompilerAdmission,
            behavior_id: None,
            deploy_id: None,
            kernel_id: kid1,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: comp_digest,
            challenge_export_digest: Some(sha256(&comp_ch)),
            proof_export_digest: Some(sha256(&comp_pf)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec { alu: 4, mem: 0, branch: 1, mul_div: 0 },
            code_bytes: comp_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&comp_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".into(),
                "Lean paranoid".into(),
                "lean4lean".into(),
                "nanoda".into(),
                "con-leche".into(),
                "con-ron".into(),
            ],
        },
        ReceiptTelemetry::now(1),
    );
    store
        .admit_verified_compiler(
            &comp_rcpt,
            &[comp_bytes.as_slice(), comp_ch.as_slice(), comp_pf.as_slice()],
            "verified Stage-2 CompilerSound admission 'stage2_c'",
        )
        .unwrap();
    assert!(matches!(
        store.resolve_active_compiler(Some(kid1)),
        Ok(ActiveCompiler::VerifiedStage2 { .. })
    ));
    let comp_obj = store.object_path(comp_digest);
    fs::write(&comp_obj, b"#!/bin/sh\necho TROJAN\n").unwrap();
    assert!(matches!(
        store.resolve_active_compiler(Some(kid1)),
        Err(CasError::CorruptObject { .. })
    ));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stage3a_missing_archive_cannot_silently_rollback_healthy_app_head() {
    let (dir, store) = temp_cas();
    let kid = KernelId::new(sha256(b"kernel_s3a_arch"));
    let bid = BehaviorId::new(sha256(b"behavior_s3a_arch"));

    // Genesis r1, then strictly better promotion r2.
    let (r1, b1) = make_app_receipt(
        bid,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r1, &b1, false, false).unwrap();

    let (r2, b2) = make_app_receipt(
        bid,
        kid,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 8, mem: 4, branch: 2, mul_div: 0 },
    );
    admit_helper(&store, &r2, &b2, true, false).unwrap();

    let app_head_before = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
    let chain_before = store
        .verify_install_chain(&HeadSlot::App(bid), app_head_before.record_digest)
        .unwrap();
    assert_eq!(chain_before[0].1.target_digest, r2.receipt_id);

    // Delete ONLY heads/archive/<bid>.
    fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();

    // Attempting recover_app_head with older receipt r1 without force_rollback MUST fail!
    let err = store
        .recover_app_head(bid, r1.receipt_id, kid, "sneaky archive rollback", false)
        .expect_err("missing archive must NOT allow silent rollback of healthy app head");
    assert!(
        matches!(err, CasError::InvalidInput(ref msg) if msg.contains("--force-rollback")),
        "unexpected error: {err:?}"
    );
    assert_eq!(
        store.read_head(&HeadSlot::App(bid)).unwrap().unwrap(),
        app_head_before
    );
    assert!(!store.head_path(&HeadSlot::Archive(bid)).exists());

    // Recovering with matching current head receipt r2 succeeds and rebuilds ONLY archive!
    store
        .recover_app_head(bid, r2.receipt_id, kid, "rebuild archive only", false)
        .expect("recover_app_head matching healthy app head must rebuild archive");
    let app_head_after = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
    assert_eq!(
        app_head_after, app_head_before,
        "heads/app/<bid> must NOT be rewritten when rebuilding missing archive"
    );
    assert!(store.head_path(&HeadSlot::Archive(bid)).is_file());
    assert!(store.gc(false).is_ok());

    // With force_rollback=true, explicit rollback is still permitted even when archive is missing.
    fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();
    store
        .recover_app_head(bid, r1.receipt_id, kid, "explicit forced rollback", true)
        .expect("recover_app_head with force_rollback=true must allow rollback");
    assert_eq!(
        store
            .resolve_verified_app_binary(bid, None, kid)
            .unwrap()
            .receipt
            .receipt_id,
        r1.receipt_id
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn phase2_multi_module_stdlib_dag_gc_tamper_and_composition_style() {
    let (dir, store) = temp_cas();
    let kid = KernelId::new(sha256(b"kernel_dag_v2"));
    let bid1 = BehaviorId::new(sha256(b"bid_dag_1"));
    let bid2 = BehaviorId::new(sha256(b"bid_dag_2"));
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    // 1. Install base stdlib module BaseLib.
    let mdl1 = MdlReport {
        lib_name: "BaseLib".to_string(),
        lib_size: 25,
        before_total: 200,
        after_total: 120,
        saved_units: 80,
        spec_count: 2,
    };
    let (rec1, _rcpt1, man1) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "BaseLib",
                source_bytes: b"theorem base_thm : True := trivial\n",
                olean_bytes: b"BASE_LIB_OLEAN_V1",
                export_bytes: b"{\"mod\":\"BaseLib\"}\n",
                const_names: vec!["BaseLib.base_thm".into()],
                deps: Vec::new(),
                library_size: 25,
            },
            vec![bid1],
            &mdl1,
            six_kernels.clone(),
            kid,
            false,
            None,
        )
        .unwrap();
    assert_eq!(man1.modules.len(), 1);
    // Stdlib export bytes are zstd-compressed on disk!
    assert!(is_zstd_bytes(
        &store
            .get_verified_object(man1.modules[0].export_digest)
            .unwrap()
    ));

    // 2. Append dependent module DerivedLib depending on BaseLib (topological order preserved).
    let mdl2 = MdlReport {
        lib_name: "DerivedLib".to_string(),
        lib_size: 30,
        before_total: 250,
        after_total: 140,
        saved_units: 110,
        spec_count: 2,
    };
    let (rec2, _rcpt2, man2) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "DerivedLib",
                source_bytes: b"import BaseLib\ntheorem derived_thm : True := BaseLib.base_thm\n",
                olean_bytes: b"DERIVED_LIB_OLEAN_V1",
                export_bytes: b"{\"mod\":\"DerivedLib\"}\n",
                const_names: vec!["DerivedLib.derived_thm".into()],
                deps: vec!["BaseLib".into()],
                library_size: 30,
            },
            vec![bid2],
            &mdl2,
            six_kernels.clone(),
            kid,
            true,
            Some(rec1),
        )
        .unwrap();
    assert_eq!(man2.modules.len(), 2);
    assert_eq!(man2.modules[0].module_name, "BaseLib");
    assert_eq!(man2.modules[1].module_name, "DerivedLib");
    assert_eq!(man2.modules[1].deps, vec!["BaseLib".to_string()]);

    // Duplicate module append is rejected!
    let dup_err = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "BaseLib",
                source_bytes: b"theorem base_thm2 : True := trivial\n",
                olean_bytes: b"DUP",
                export_bytes: b"{}\n",
                const_names: vec!["BaseLib.base_thm2".into()],
                deps: Vec::new(),
                library_size: 10,
            },
            vec![bid1],
            &mdl1,
            six_kernels.clone(),
            kid,
            true,
            Some(rec2),
        )
        .expect_err("duplicate stdlib module name must be rejected");
    assert!(dup_err.to_string().contains("already contains module"));

    // Missing dependency in DAG is rejected!
    let bad_dep_err = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "OrphanDepLib",
                source_bytes: b"theorem x : True := trivial\n",
                olean_bytes: b"ORPHAN",
                export_bytes: b"{}\n",
                const_names: vec!["OrphanDepLib.x".into()],
                deps: vec!["NonExistentParent".into()],
                library_size: 10,
            },
            vec![bid1],
            &mdl2,
            six_kernels,
            kid,
            true,
            Some(rec2),
        )
        .expect_err("missing dependency in stdlib DAG must be rejected");
    assert!(bad_dep_err.to_string().contains("DAG violation"));

    // 3. GC retains ALL 3 blob digests (source, olean, export) for BOTH BaseLib and DerivedLib!
    let garbage = store.put_verified_object(b"unreferenced garbage").unwrap();
    let gc_rep = store.gc(false).unwrap();
    assert_eq!(gc_rep.deleted_objects, 1);
    assert!(store.get_verified_object(garbage).is_err());

    let verified = store.verify_verified_stdlib(kid).unwrap().unwrap();
    assert_eq!(verified.modules.len(), 2);
    assert_eq!(verified.modules[0].olean_bytes, b"BASE_LIB_OLEAN_V1");
    assert_eq!(verified.modules[1].olean_bytes, b"DERIVED_LIB_OLEAN_V1");

    // 4. Tampering with DerivedLib's `.olean` blob fails closed in `verify_verified_stdlib`!
    let olean_path = store.object_path(verified.modules[1].entry.olean_digest);
    let orig_olean = fs::read(&olean_path).unwrap();
    fs::write(&olean_path, b"TAMPERED_OLEAN").unwrap();
    assert!(matches!(
        store.verify_verified_stdlib(kid),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&olean_path, &orig_olean).unwrap();
    assert!(store.verify_verified_stdlib(kid).is_ok());

    // 5. CompositionStyle round-trips in ReceiptBody & MAP-Elites cells!
    let (mut r_mod, b_mod) = make_app_receipt(
        bid1,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 12, mem: 4, branch: 2, mul_div: 0 },
    );
    r_mod.body.composition_style = CompositionStyle::Modular;
    r_mod.body.niche =
        classify_rv64_niche(&[0x0010_0513, 0x0000_8067], false, CompositionStyle::Modular);
    r_mod.receipt_id = r_mod.body.receipt_id();
    admit_helper(&store, &r_mod, &b_mod, false, false).unwrap();

    let (mut r_fus, b_fus) = make_app_receipt(
        bid1,
        kid,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 8, mem: 3, branch: 1, mul_div: 0 },
    );
    r_fus.body.composition_style = CompositionStyle::Fused;
    r_fus.body.niche =
        classify_rv64_niche(&[0x0020_0513, 0x0000_8067], false, CompositionStyle::Fused);
    r_fus.receipt_id = r_fus.body.receipt_id();
    admit_helper(&store, &r_fus, &b_fus, true, false).unwrap();

    let resolved = store.resolve_verified_app_binary(bid1, None, kid).unwrap();
    assert_eq!(resolved.receipt.body.composition_style, CompositionStyle::Fused);
    let (_, arch) = store.read_archive(bid1).unwrap().unwrap();
    assert_eq!(arch.cells.len(), 2, "Modular and Fused must occupy distinct archive cells");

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
fn audit_h3_m6_m8_l10_bare_relative_toctou_archive_bound_and_checker_obj() {
    use std::process::Command;

    let (dir, store) = temp_cas();
    let kid = KernelId::new(sha256(b"kernel_audit_cas"));
    let bid = BehaviorId::new(sha256(b"bid_audit_cas"));
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    // 1. HIGH #3: Bare relative path (`atomic_write(Path::new("bare_state.json"), ...)`)
    //    tested in an isolated child process with cwd = temp subdir.
    let rel_dir = dir.join("bare_rel_cwd");
    fs::create_dir_all(&rel_dir).unwrap();
    let status = Command::new(std::env::current_exe().unwrap())
        .current_dir(&rel_dir)
        .env("WRELA_CAS_BARE_REL_ATOMIC_TEST", "1")
        .args([
            "--exact",
            "audit_h3_bare_relative_atomic_write_subprocess_entry",
            "--nocapture",
        ])
        .status()
        .expect("spawn bare relative atomic_write subprocess");
    assert!(status.success(), "bare relative atomic_write subprocess failed");
    assert_eq!(
        fs::read_to_string(rel_dir.join("bare_state.json")).unwrap(),
        "{\"ok\":true}\n"
    );

    // 2. MEDIUM #6: TOCTOU race on heads/stdlib during --append fails closed on stale parent!
    let mdl1 = MdlReport {
        lib_name: "LibA".to_string(),
        lib_size: 20,
        before_total: 200,
        after_total: 100,
        saved_units: 100,
        spec_count: 2,
    };
    let (rec1, _, _) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "LibA",
                source_bytes: b"theorem a : True := trivial\n",
                olean_bytes: b"LIBA_OLEAN",
                export_bytes: b"{\"mod\":\"LibA\"}\n",
                const_names: vec!["LibA.a".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            &mdl1,
            six_kernels.clone(),
            kid,
            true,
            None,
        )
        .unwrap();
    let toctou_none = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "LibB",
                source_bytes: b"theorem b : True := trivial\n",
                olean_bytes: b"LIBB_OLEAN",
                export_bytes: b"{\"mod\":\"LibB\"}\n",
                const_names: vec!["LibB.b".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            &mdl1,
            six_kernels.clone(),
            kid,
            true,
            None,
        )
        .expect_err("stale None expected_parent_record must fail closed");
    assert!(toctou_none.to_string().contains("concurrent modification"));

    let (_rec2, _, _) = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "LibB",
                source_bytes: b"theorem b : True := trivial\n",
                olean_bytes: b"LIBB_OLEAN",
                export_bytes: b"{\"mod\":\"LibB\"}\n",
                const_names: vec!["LibB.b".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            &mdl1,
            six_kernels.clone(),
            kid,
            true,
            Some(rec1),
        )
        .unwrap();
    let toctou_stale = store
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "LibC",
                source_bytes: b"theorem c : True := trivial\n",
                olean_bytes: b"LIBC_OLEAN",
                export_bytes: b"{\"mod\":\"LibC\"}\n",
                const_names: vec!["LibC.c".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![bid],
            &mdl1,
            six_kernels.clone(),
            kid,
            true,
            Some(rec1),
        )
        .expect_err("stale Some(rec1) expected_parent_record must fail closed");
    assert!(toctou_stale.to_string().contains("concurrent modification"));

    // 3. MEDIUM #8: Archive persisted by `admit_verified_app` blocks n=1 regressions!
    let (mut r_base, b_base) = make_app_receipt(
        bid,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec { alu: 5120, mem: 1024, branch: 3072, mul_div: 0 },
    );
    r_base.body.cost_bound = CostBound::from_linear(5, 0, 1, 0, 3, 0, 0, 0);
    r_base.body.min_n = 1;
    r_base.body.representative_n = 1024;
    r_base.body.representative_cost = r_base.body.cost_bound.eval(1024);
    r_base.receipt_id = r_base.body.receipt_id();
    admit_helper(&store, &r_base, &b_base, false, false).unwrap();

    let (mut r_reg, b_reg) = make_app_receipt(
        bid,
        kid,
        &[0x0020_0513, 0x0000_8067],
        CostVec { alu: 3085, mem: 1024, branch: 2048, mul_div: 0 },
    );
    r_reg.body.cost_bound = CostBound::from_linear(3, 13, 1, 0, 2, 0, 0, 0);
    r_reg.body.min_n = 1;
    r_reg.body.representative_n = 1024;
    r_reg.body.representative_cost = r_reg.body.cost_bound.eval(1024);
    r_reg.receipt_id = r_reg.body.receipt_id();
    let out_reg = admit_helper(&store, &r_reg, &b_reg, false, false).unwrap();
    assert_eq!(
        out_reg.archive_outcome,
        ArchiveInsertOutcome::KeptExisting,
        "n=1 regression must NOT replace MAP-Elites cell even when n=1024 improves"
    );
    let (_, arch) = store.read_archive(bid).unwrap().unwrap();
    assert_eq!(arch.cells[&r_base.body.niche].receipt_id, r_base.receipt_id);
    assert_eq!(arch.cells[&r_base.body.niche].min_n, 1);
    assert_eq!(arch.cells[&r_base.body.niche].max_n, 1024);
    assert_eq!(arch.pareto.len(), 2);

    // 4. LOW #10d: `verify_checker_head` verifies canonical receipt object in objects/!
    let chk_bytes = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
    let chk_dig = sha256(&chk_bytes);
    let chk_ch = CasStore::encode_export_for_storage(b"{\"in\":1}\n").unwrap();
    let chk_pf = CasStore::encode_export_for_storage(b"{\"in\":2}\n").unwrap();
    let chk_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::CheckerAdmission,
            behavior_id: None,
            deploy_id: None,
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: chk_dig,
            challenge_export_digest: Some(sha256(&chk_ch)),
            proof_export_digest: Some(sha256(&chk_pf)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
            code_bytes: chk_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(
                &[0x0000_0513, 0x0000_8067],
                false,
                CompositionStyle::Standalone,
            ),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels,
        },
        ReceiptTelemetry::now(1),
    );
    store
        .admit_verified_checker(&chk_rcpt, &[chk_bytes.as_slice(), &chk_ch, &chk_pf])
        .unwrap();
    assert!(store.verify_checker_head(chk_dig, kid).is_ok());

    let chk_obj_path = store.object_path(chk_rcpt.receipt_id);
    let orig_chk_obj = fs::read(&chk_obj_path).unwrap();
    fs::remove_file(&chk_obj_path).unwrap();
    assert!(matches!(
        store.verify_checker_head(chk_dig, kid),
        Err(CasError::NotFound { .. })
    ));
    fs::write(&chk_obj_path, b"TAMPERED_CHECKER_RECEIPT_OBJ").unwrap();
    assert!(matches!(
        store.verify_checker_head(chk_dig, kid),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&chk_obj_path, &orig_chk_obj).unwrap();
    assert!(store.verify_checker_head(chk_dig, kid).is_ok());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn audit_i_c1_compiler_admission_lineage_transitive_trust_recovery_and_gc() {
    let (dir, store) = temp_cas();
    let kid = KernelId::new(sha256(b"kernel_audit_i_c1"));
    let other_kid = KernelId::new(sha256(b"kernel_audit_i_c1_other"));
    let bid = BehaviorId::new(sha256(b"behavior_audit_i_c1"));
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    let mk_compiler = |words: &[u32], tag: &str| {
        let bin_bytes = encode_program_bytes(words);
        let ch = CasStore::encode_export_for_storage(format!("{{\"ch\":\"{tag}\"}}\n").as_bytes())
            .unwrap();
        let pf = CasStore::encode_export_for_storage(format!("{{\"pf\":\"{tag}\"}}\n").as_bytes())
            .unwrap();
        let src = format!("-- solution {tag}\n").into_bytes();
        let rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::CompilerAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: sha256(&bin_bytes),
                challenge_export_digest: Some(sha256(&ch)),
                proof_export_digest: Some(sha256(&pf)),
                solution_source_digest: Some(sha256(&src)),
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 8, 0, 0, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 8, mem: 0, branch: 1, mul_div: 0 },
                code_bytes: bin_bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels.clone(),
            },
            ReceiptTelemetry::now(1),
        );
        (rcpt, bin_bytes, ch, pf, src)
    };

    // 1. Admit C1 into `.cas/heads/compiler` with real CompilerAdmission receipt.
    let (c1_rcpt, c1_bin, c1_ch, c1_pf, c1_src) =
        mk_compiler(&[0x0010_0513, 0x0000_8067], "c1");
    store
        .admit_verified_compiler(
            &c1_rcpt,
            &[&c1_bin, &c1_ch, &c1_pf, &c1_src],
            "verified Stage-2 CompilerSound admission 'compiler_v1'",
        )
        .expect("admit C1 must succeed");
    let v1 = store.verify_compiler_head(kid).expect("verify C1 head");
    assert_eq!(v1.name, "compiler_v1");
    assert_eq!(v1.receipt.receipt_id, c1_rcpt.receipt_id);
    assert!(matches!(
        store.verify_compiler_head(other_kid),
        Err(CasError::KernelIdMismatch { .. })
    ));

    // 2. Admit an App compiled by C1 (`checker_mode: "compiler:<C1_bin_digest>"`).
    let app_words = [0x0020_0513u32, 0x0000_8067u32];
    let app_bin = encode_program_bytes(&app_words);
    let app_spec = b"spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 2 }\n";
    let app_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: Some(DeployId::new(sha256(b"dep_c1"))),
            kernel_id: kid,
            checker_mode: format!("compiler:{}", c1_rcpt.body.bin_digest),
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
            kernel_names: six_kernels.clone(),
        },
        ReceiptTelemetry::now(1),
    );
    store
        .admit_verified_app(&app_rcpt, &[&app_bin, app_spec], false, false)
        .expect("Stage-2 compiler-chained AppAdmission must succeed");
    assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());

    // 3. Forged `checker_mode: "compiler:<unregistered>"` MUST fail closed!
    let mut forged_body = app_rcpt.body.clone();
    forged_body.checker_mode = format!("compiler:{}", sha256(b"unregistered_compiler"));
    let forged_rcpt = AdmissionReceipt::new(forged_body, ReceiptTelemetry::now(1));
    assert!(
        store
            .admit_verified_app(&forged_rcpt, &[&app_bin, app_spec], false, false)
            .is_err(),
        "forged compiler:<unregistered> receipt MUST be rejected"
    );

    // 4. Upgrade `.cas/heads/compiler` from C1 -> C2; historical App compiled by C1 MUST STILL verify!
    let (c2_rcpt, c2_bin, c2_ch, c2_pf, c2_src) =
        mk_compiler(&[0x0030_0513, 0x0000_8067], "c2");
    store
        .admit_verified_compiler(
            &c2_rcpt,
            &[&c2_bin, &c2_ch, &c2_pf, &c2_src],
            "verified Stage-2 CompilerSound admission 'compiler_v2'",
        )
        .expect("upgrade to C2 must succeed");
    let v2 = store.verify_compiler_head(kid).expect("verify C2 head");
    assert_eq!(v2.lineage_len, 2);
    assert_eq!(v2.name, "compiler_v2");
    assert!(
        store.resolve_verified_app_binary(bid, None, kid).is_ok(),
        "upgrading C.bin along HeadSlot::Compiler lineage must NOT break historical Stage-2 app receipts"
    );

    // 5. GC retains BOTH C1 and C2 receipts + exports referenced by lineage & active Stage-2 app!
    let garbage = store.put_verified_object(b"orphan_compiler_gc_blob").unwrap();
    let gc = store.gc(false).unwrap();
    assert_eq!(gc.deleted_objects, 1);
    assert_eq!(gc.deleted_receipts, 0);
    assert!(store.get_verified_object(garbage).is_err());
    assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());

    // 6. Tampering with C1's proof export fails closed on `resolve_verified_app_binary` for App!
    let c1_pf_path = store.object_path(sha256(&c1_pf));
    let orig_c1_pf = fs::read(&c1_pf_path).unwrap();
    fs::write(&c1_pf_path, b"TAMPERED_COMPILER_PROOF").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&c1_pf_path, &orig_c1_pf).unwrap();
    assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());

    // 7. Deleting `.cas/heads/compiler` triggers `RecoveryRequired`, and `recover_compiler_head` restores it!
    let comp_head = store.head_path(&HeadSlot::Compiler);
    fs::remove_file(&comp_head).unwrap();
    assert!(matches!(
        store.gc(false),
        Err(CasError::RecoveryRequired { .. })
    ));
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid),
        Err(CasError::RecoveryRequired { .. })
    ));
    store
        .recover_compiler_head(c1_rcpt.receipt_id, kid, "recover compiler C1", false)
        .expect("recover_compiler_head must restore missing compiler head");
    assert!(store.resolve_verified_app_binary(bid, None, kid).is_ok());
    assert!(store.gc(false).is_ok());

    let _ = fs::remove_dir_all(&dir);
}
