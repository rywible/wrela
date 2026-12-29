//! Tier 2A `wrela-policy` tests covering `CasAdminExt` (GC, archive reads, stdlib/compiler/refutation
//! verification), statistical anti-Goodharting promotion gates, bounded zstd bomb defense, and
//! scratch / `.cas/` overlap guards.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CandidateIndex, CasError, CasStore, ChecksummedHead, CompositionStyle,
    ControlStyle, CostBound, CostVec, HeadSlot, InstallRecord, IsaProfile, MapElitesArchive,
    MemoryMode, NicheKey, PROOFLIB_MANIFEST_SCHEMA_KIND, PROOFLIB_MANIFEST_SCHEMA_VERSION,
    ProoflibManifest, ProoflibModuleEntry, ProoflibProvenance, ReceiptBody, ReceiptKind,
    ReceiptTelemetry, ReuseBucket, SizeBucket, TargetDescriptor, atomic_write, classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_policy::cas_admin::{ActiveCompiler, CasAdminExt};
use wrela_policy::policy::{
    BinomialEvalSample, ConfidenceLevel, OptimizationDirection, SprtVerdict, StatisticalGateConfig,
    StatisticalRejectionReason, evaluate_binomial_promotion, isqrt_ceil_u128, isqrt_floor_u128,
    ln_ratio_nano, wald_sprt_bernoulli,
};
use wrela_policy::scratch::{TempDirGuard, reject_path_overlapping_cas};
use wrela_policy::zstd_codec::{zstd_compress, zstd_decompress_bounded};
use wrela_spec::sha256 as spec_sha256;

static ADMIN_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_cas(tag: &str) -> (PathBuf, CasStore) {
    let seq = ADMIN_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_policy_admin_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    let store = CasStore::new(&d);
    (d, store)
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

fn make_app(
    bid: BehaviorId,
    kid: CoreKernelId,
    words: &[u32],
    alu: u64,
) -> (AdmissionReceipt, Vec<Vec<u8>>) {
    let bin = encode_program_bytes(words);
    let spec = b"spec s {}".to_vec();
    let proof = b"{\"export\":1}\n".to_vec();
    let body = ReceiptBody::executable_rv64(
        ReceiptKind::AppAdmission,
        Some(bid),
        Some(DeployId::new(sha256(b"deploy"))),
        TargetDescriptor::rv64im_default(),
        sha256(&bin),
        bin.len() as u64,
        0,
        kid,
        TargetConeId::empty(),
        Vec::new(),
        "root".into(),
        true,
        Some(sha256(&spec)),
        None,
        Some(sha256(&proof)),
        None,
        Vec::new(),
        CostBound::from_linear(0, alu, 0, 2, 0, 1, 0, 0),
        1,
        1,
        CompositionStyle::Standalone,
        classify_rv64_niche(words, false, CompositionStyle::Standalone),
        6,
        6,
        six_kernels(),
        None,
        None,
        None,
    );
    (
        AdmissionReceipt::new(body, ReceiptTelemetry::now(1)),
        vec![bin, spec, proof],
    )
}

fn fix_put_obj(store: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&store.object_path(d), bytes).unwrap();
    d
}
fn fix_put_export(store: &CasStore, raw: &[u8]) -> Digest {
    let d = CasStore::uncompressed_export_digest(raw).unwrap();
    let enc = CasStore::encode_export_for_storage(raw).unwrap();
    atomic_write(&store.object_path(d), &enc).unwrap();
    d
}
fn fix_put_receipt(store: &CasStore, r: &AdmissionReceipt) -> Digest {
    fix_put_obj(store, &r.body.canonical_json_bytes());
    atomic_write(
        &store.receipt_path(r.receipt_id),
        r.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    r.receipt_id
}
fn fix_write_head(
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
    let rd = fix_put_obj(store, &rec.to_json().to_canonical_string().into_bytes());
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
fn fix_admit_app(store: &CasStore, r: &AdmissionReceipt, blobs: &[&[u8]]) {
    let exps = r.body.export_object_digests();
    for &b in blobs {
        if exps.contains(&sha256(b)) {
            fix_put_export(store, b);
        } else {
            fix_put_obj(store, b);
        }
    }
    let rid = fix_put_receipt(store, r);
    let bid = r.body.behavior_id.unwrap();
    let arch_slot = HeadSlot::Archive(bid);
    let (prev_a, mut arch) = match store.read_head(&arch_slot).unwrap() {
        Some(h) => {
            let t = store
                .verify_install_chain(&arch_slot, h.record_digest)
                .unwrap()[0]
                .1
                .target_digest;
            (
                Some(h.record_digest),
                MapElitesArchive::from_json(&store.get_verified_json_object(t).unwrap()).unwrap(),
            )
        }
        None => (None, MapElitesArchive::new()),
    };
    arch.record(r.body.niche, r.body.to_candidate_metrics(rid));
    let ab = fix_put_obj(store, &arch.to_json().to_canonical_string().into_bytes());
    fix_write_head(
        store,
        &arch_slot,
        ab,
        prev_a,
        r.body.core_kernel_id,
        TargetConeId::empty(),
        "fixture archive",
    );
    let cand_slot = HeadSlot::Candidates(bid);
    if store.read_head(&cand_slot).unwrap().is_none() {
        let mut idx = CandidateIndex::new(bid);
        let entry = r.body.to_candidate_index_entry(rid).unwrap();
        idx.insert_candidate(entry.clone());
        idx.set_active(&entry);
        let ib = fix_put_obj(store, &idx.to_json().to_canonical_string().into_bytes());
        fix_write_head(
            store,
            &cand_slot,
            ib,
            None,
            r.body.core_kernel_id,
            r.body.target_cone_id,
            "fixture candidates",
        );
    }
}

#[test]
fn cas_admin_gc_epoch_retention_stdlib_compiler_refutation_and_recovery_guards() {
    let (dir, store) = temp_cas("gc");
    let kid1 = CoreKernelId::new(sha256(b"kid1"));
    let kid2 = CoreKernelId::new(sha256(b"kid2"));
    let bid = BehaviorId::new(sha256(b"bid1"));
    let bid_ref = BehaviorId::new(sha256(b"bid_ref"));

    // 1. App genesis + orphan blob + unpromoted dominated receipt + new-epoch receipt.
    let (r1, b1) = make_app(bid, kid1, &[0x0010_0513, 0x0000_8067], 10);
    let refs1: Vec<&[u8]> = b1.iter().map(Vec::as_slice).collect();
    fix_admit_app(&store, &r1, &refs1);

    let (r_worse, b_worse) = make_app(bid, kid1, &[0x0020_0513, 0x0000_8067], 25);
    let refs_w: Vec<&[u8]> = b_worse.iter().map(Vec::as_slice).collect();
    fix_admit_app(&store, &r_worse, &refs_w);

    let (r_epoch2, b_epoch2) = make_app(bid, kid2, &[0x0030_0513, 0x0000_8067], 30);
    let refs_e2: Vec<&[u8]> = b_epoch2.iter().map(Vec::as_slice).collect();
    fix_admit_app(&store, &r_epoch2, &refs_e2);

    let orphan = fix_put_obj(&store, b"orphan_garbage");
    let gc = store.gc(false).unwrap();
    assert!(gc.deleted_objects >= 1);
    assert_eq!(
        gc.deleted_receipts, 1,
        "only dominated same-epoch unpromoted receipt deleted"
    );
    assert!(store.get_verified_object(orphan).is_err());
    assert!(!store.receipt_path(r_worse.receipt_id).exists());
    assert!(
        store.receipt_path(r_epoch2.receipt_id).is_file(),
        "new-epoch receipt must be retained across GC"
    );
    assert!(store.read_archive(bid).unwrap().is_some());

    // 2. Prooflib verification + 1-byte .olean tamper + GC retention.
    let s_src = b"theorem ok : True := trivial\n";
    let s_ol = b"ADMIN_OLEAN_BYTES";
    let s_exp = b"{\"mod\":\"AdminLib\"}\n";
    let (sd, od, ed) = (
        fix_put_obj(&store, s_src),
        fix_put_obj(&store, s_ol),
        fix_put_export(&store, s_exp),
    );
    let man = ProoflibManifest {
        schema_version: PROOFLIB_MANIFEST_SCHEMA_VERSION,
        schema_kind: PROOFLIB_MANIFEST_SCHEMA_KIND.into(),
        modules: vec![ProoflibModuleEntry {
            module_name: "AdminLib".into(),
            source_digest: sd,
            olean_digest: od,
            export_digest: ed,
            const_names: vec!["AdminLib.ok".into()],
            deps: Vec::new(),
            library_size: 10,
            core_kernel_id: kid1,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
        }],
        core_kernel_id: kid1,
        target_cone_id: TargetConeId::empty(),
        target_modules: Vec::new(),
        provenance: ProoflibProvenance {
            label: "AdminLib".into(),
            spec_behavior_ids: vec![bid],
            mdl_before_total: 200,
            mdl_after_total: 100,
            mdl_saved_units: 100,
        },
    };
    let md = fix_put_obj(&store, &man.to_json().to_canonical_string().into_bytes());
    let std_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::ProoflibAdmission,
            behavior_id: None,
            deploy_id: None,
            target_id: None,
            target_descriptor: None,
            execution_plan_id: None,
            execution_plan: None,
            memory_mode: MemoryMode::Private,
            target_arch: String::new(),
            isa_profile: String::new(),
            mem_profile: String::new(),
            artifact_format: "lean_prooflib".into(),
            artifact_sha256: sd,
            artifact_len: s_src.len() as u64,
            core_kernel_id: kid1,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: None,
            challenge_export_digest: None,
            proof_export_digest: Some(ed),
            solution_source_digest: Some(sd),
            stdlib_digest: Some(md),
            prooflib_deps: Vec::new(),
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec::default(),
            composition_style: CompositionStyle::Standalone,
            niche: NicheKey {
                control_style: ControlStyle::Branchless,
                isa_profile: IsaProfile::Rv64I,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::StdlibBacked,
                composition_style: CompositionStyle::Standalone,
            },
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(0),
    );
    let stdlib_rid = fix_put_receipt(&store, &std_rcpt);
    fix_write_head(
        &store,
        &HeadSlot::Prooflib,
        stdlib_rid,
        None,
        kid1,
        TargetConeId::empty(),
        "fixture prooflib",
    );
    let verified_std = store.verify_verified_prooflib(kid1, None).unwrap().unwrap();
    assert_eq!(verified_std.modules.len(), 1);
    assert!(matches!(
        store.verify_verified_prooflib(kid2, None),
        Err(CasError::CoreKernelIdMismatch { .. })
    ));
    let op = store.object_path(verified_std.modules[0].entry.olean_digest);
    let orig_o = fs::read(&op).unwrap();
    fs::write(&op, b"TAMPERED_OLEAN").unwrap();
    assert!(matches!(
        store.verify_verified_prooflib(kid1, None),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&op, &orig_o).unwrap();
    assert!(store.gc(false).is_ok());
    assert!(store.receipt_path(stdlib_rid).is_file());

    // 3. Stage-2 compiler verification + resolve_active_compiler tamper check.
    let cbin = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
    let cch = b"{\"c_ch\":1}\n";
    let cpf = b"{\"c_pf\":1}\n";
    let comp_rcpt = AdmissionReceipt::new(
        ReceiptBody::executable_rv64(
            ReceiptKind::CompilerAdmission,
            None,
            None,
            TargetDescriptor::rv64im_default(),
            sha256(&cbin),
            cbin.len() as u64,
            0,
            kid1,
            TargetConeId::empty(),
            Vec::new(),
            "root".into(),
            true,
            None,
            Some(sha256(cch)),
            Some(sha256(cpf)),
            None,
            Vec::new(),
            CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
            1,
            1,
            CompositionStyle::Standalone,
            classify_rv64_niche(
                &[0x0000_0513, 0x0000_8067],
                false,
                CompositionStyle::Standalone,
            ),
            6,
            6,
            six_kernels(),
            None,
            None,
            None,
        ),
        ReceiptTelemetry::now(1),
    );
    fix_put_obj(&store, &cbin);
    fix_put_export(&store, cch);
    fix_put_export(&store, cpf);
    let crid = fix_put_receipt(&store, &comp_rcpt);
    fix_write_head(
        &store,
        &HeadSlot::Compiler,
        crid,
        None,
        kid1,
        TargetConeId::empty(),
        "verified Stage-2 'c_admin'",
    );
    assert_eq!(store.verify_compiler_head(kid1).unwrap().name, "c_admin");
    assert!(matches!(
        store.resolve_active_compiler(Some(kid1)),
        Ok(ActiveCompiler::VerifiedStage2 { .. })
    ));

    // 4. Refutation head verification + GC retention + missing head RecoveryRequired.
    let ref_spec = b"spec impossible {}";
    let ref_ch = b"{\"ref_ch\":1}\n";
    let ref_pf = b"{\"ref_pf\":1}\n";
    let ref_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::RefutationAdmission,
            behavior_id: Some(bid_ref),
            deploy_id: Some(DeployId::new(sha256(b"ref_dep"))),
            target_id: None,
            target_descriptor: None,
            execution_plan_id: None,
            execution_plan: None,
            memory_mode: MemoryMode::Private,
            target_arch: String::new(),
            isa_profile: String::new(),
            mem_profile: String::new(),
            artifact_format: "spec_source".into(),
            artifact_sha256: sha256(ref_spec),
            artifact_len: ref_spec.len() as u64,
            core_kernel_id: kid1,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: Some(sha256(ref_spec)),
            challenge_export_digest: Some(sha256(ref_ch)),
            proof_export_digest: Some(sha256(ref_pf)),
            solution_source_digest: None,
            stdlib_digest: None,
            prooflib_deps: Vec::new(),
            cost_bound: CostBound::zero(),
            min_n: 0,
            representative_n: 0,
            representative_cost: CostVec {
                alu: 0,
                mem: 0,
                branch: 0,
                mul_div: 0,
            },
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&[], false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_put_obj(&store, ref_spec);
    fix_put_export(&store, ref_ch);
    fix_put_export(&store, ref_pf);
    let rrid = fix_put_receipt(&store, &ref_rcpt);
    fix_write_head(
        &store,
        &HeadSlot::Refutation(bid_ref),
        rrid,
        None,
        kid1,
        TargetConeId::empty(),
        "impossible",
    );
    assert!(
        store
            .verify_refutation_head(bid_ref, Some(kid1), None)
            .is_ok()
    );
    assert!(store.gc(false).is_ok());

    fs::remove_file(store.head_path(&HeadSlot::Refutation(bid_ref))).unwrap();
    assert!(matches!(
        store.gc(false),
        Err(CasError::RecoveryRequired { .. })
    ));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn statistical_gates_zstd_bomb_cap_and_scratch_cas_overlap_guards() {
    // 1. Float-free anti-Goodharting statistical promotion gates.
    assert_eq!(isqrt_floor_u128(15), 3);
    assert_eq!(isqrt_ceil_u128(15), 4);
    assert!((ln_ratio_nano(2, 1).unwrap() - 693_147_181).abs() <= 2);

    let bin_cfg = StatisticalGateConfig::new(
        OptimizationDirection::Maximize,
        ConfidenceLevel::Confidence99,
        100,
    );
    let cand_good = BinomialEvalSample {
        held_out_successes: 184,
        held_out_trials: 200,
        held_out_dataset_digest: Some(spec_sha256(b"held_out_eval_set")),
        train_successes: Some(190),
        train_trials: Some(200),
        train_dataset_digest: Some(spec_sha256(b"train_split_set")),
    };
    let base_good = BinomialEvalSample {
        held_out_successes: 140,
        held_out_trials: 200,
        held_out_dataset_digest: Some(spec_sha256(b"held_out_eval_set")),
        train_successes: Some(144),
        train_trials: Some(200),
        train_dataset_digest: Some(spec_sha256(b"train_split_set")),
    };
    let dec_accept = evaluate_binomial_promotion(&cand_good, &base_good, &bin_cfg).unwrap();
    assert!(dec_accept.accepted);
    assert_eq!(dec_accept.sprt.unwrap().verdict, SprtVerdict::AcceptH1);

    let dec_small = evaluate_binomial_promotion(
        &BinomialEvalSample::held_out_only(9, 10),
        &BinomialEvalSample::held_out_only(7, 10),
        &bin_cfg,
    )
    .unwrap();
    assert!(!dec_small.accepted);
    assert!(matches!(
        dec_small.rejection,
        Some(StatisticalRejectionReason::InsufficientHeldOutSamples { .. })
    ));
    assert_eq!(
        wald_sprt_bernoulli(9, 10, 700_000, 800_000, 10_000, 10_000)
            .unwrap()
            .verdict,
        SprtVerdict::ContinueSampling
    );

    // 2. Bounded zstd decompression bomb cap rejects payload expanding past cap.
    let raw_1mb = vec![b'A'; 1024 * 1024];
    let zst = zstd_compress(&raw_1mb).unwrap();
    assert!(zst.len() < 4096);
    assert!(zstd_decompress_bounded(&zst, 64 * 1024).is_err());
    assert_eq!(
        zstd_decompress_bounded(&zst, 2 * 1024 * 1024)
            .unwrap()
            .len(),
        raw_1mb.len()
    );

    // 3. TempDirGuard cleans up on Drop and reject_path_overlapping_cas blocks .cas/ overlap.
    let (cas_dir, _) = temp_cas("overlap");
    fs::create_dir_all(&cas_dir).unwrap();
    assert!(
        reject_path_overlapping_cas(&cas_dir.join("scratch"), "scratch", &cas_dir, true).is_err()
    );
    let scratch_path;
    {
        let guard = TempDirGuard::create_in_scratch(
            &cas_dir.parent().unwrap().join("wrela_scratch_test"),
            "g",
            &cas_dir,
        )
        .unwrap();
        scratch_path = guard.path().to_path_buf();
        assert!(scratch_path.is_dir());
    }
    assert!(!scratch_path.exists());
    let _ = fs::remove_dir_all(&cas_dir);
}
