use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::*;
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::kernel_id::{
    CoreKernelId, TargetConeId, core_kernel_identity_digest, target_cone_identity_digest,
};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static CAS_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_cas() -> (PathBuf, CasStore) {
    let seq = CAS_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_admit_cas_test_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    (dir.clone(), CasStore::new(&dir))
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

// Test-only raw CAS fixture writers (wrela_admit::cas is strictly read-only!).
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
    let canon = r.body.canonical_json_bytes();
    fix_put_obj(store, &canon);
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

fn fix_admit_app(
    store: &CasStore,
    r: &AdmissionReceipt,
    blobs: &[Vec<u8>],
    update_app_head: bool,
) -> Digest {
    let exports = r.body.export_object_digests();
    for b in blobs {
        let d = sha256(b);
        if exports.contains(&d) {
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
    let app_slot = HeadSlot::App(bid);
    let prev = store.read_head(&app_slot).unwrap().map(|h| h.record_digest);
    match prev {
        Some(p) if !update_app_head => p,
        prev_opt => fix_write_head(
            store,
            &app_slot,
            rid,
            prev_opt,
            r.body.core_kernel_id,
            r.body.target_cone_id,
            "fixture app",
        ),
    }
}

fn fix_admit_compiler(
    store: &CasStore,
    r: &AdmissionReceipt,
    bin: &[u8],
    ch: &[u8],
    pf: &[u8],
    reason: &str,
) -> Digest {
    fix_put_obj(store, bin);
    fix_put_export(store, ch);
    fix_put_export(store, pf);
    let rid = fix_put_receipt(store, r);
    let prev = store
        .read_head(&HeadSlot::Compiler)
        .unwrap()
        .map(|h| h.record_digest);
    fix_write_head(
        store,
        &HeadSlot::Compiler,
        rid,
        prev,
        r.body.core_kernel_id,
        r.body.target_cone_id,
        reason,
    )
}

fn make_app_receipt(
    bid: BehaviorId,
    kid: CoreKernelId,
    words: &[u32],
    cost: CostVec,
) -> (AdmissionReceipt, Vec<Vec<u8>>) {
    make_app_receipt_with_cone(bid, kid, TargetConeId::empty(), Vec::new(), words, cost)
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
        schema_version: 1,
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
        kernel_names: six_kernels(),
        source_authority: None,
        checker_version: None,
        authored_provenance: None,
    };
    (
        AdmissionReceipt::new(body, ReceiptTelemetry::now(12)),
        vec![bin_bytes, spec_bytes, proof_bytes],
    )
}

#[test]
fn install_chain_tamper_detection_and_recovery_guard_via_wrela_admit() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let (dir, store) = temp_cas();
    let bid = BehaviorId::new(sha256(b"behavior_1"));

    let (r1, b1) = make_app_receipt(
        bid,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec {
            alu: 10,
            mem: 4,
            branch: 2,
            mul_div: 0,
        },
    );
    fix_admit_app(&store, &r1, &b1, true);

    let (r2, b2) = make_app_receipt(
        bid,
        kid,
        &[0x0020_0513, 0x0000_8067],
        CostVec {
            alu: 8,
            mem: 4,
            branch: 2,
            mul_div: 0,
        },
    );
    fix_admit_app(&store, &r2, &b2, false);

    // Promote r2 via the live Tier 0A `wrela-admit promote` binary!
    let prom_out = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args([
            "promote",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &r2.receipt_id.to_hex(),
            "--cas",
            dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        prom_out.status.success(),
        "promote failed: {}",
        String::from_utf8_lossy(&prom_out.stderr)
    );

    let head2 = store.read_head(&HeadSlot::App(bid)).unwrap().unwrap();
    let chain = store
        .verify_install_chain(&HeadSlot::App(bid), head2.record_digest)
        .unwrap();
    assert_eq!(chain.len(), 2);
    assert_eq!(chain[0].1.prev_record_digest, Some(chain[1].0));

    let exec = store
        .resolve_verified_app_binary(bid, None, kid, Some(&root))
        .unwrap();
    assert_eq!(exec.words, vec![0x0020_0513, 0x0000_8067]);
    assert_eq!(exec.lineage_len, 2);

    let stale_kid = CoreKernelId::new(sha256(b"kernel_other"));
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, stale_kid, None),
        Err(CasError::CoreKernelIdMismatch { .. })
    ));

    // Tampering with verified object, historical InstallRecord, or head fails closed.
    let bin_path = store.object_path(r2.body.bin_digest);
    let orig_bytes = fs::read(&bin_path).unwrap();
    fs::write(&bin_path, b"TAMPERED").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, Some(&root)),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&bin_path, &orig_bytes).unwrap();

    let genesis_rec_path = store.object_path(chain[1].0);
    let orig_genesis = fs::read(&genesis_rec_path).unwrap();
    fs::write(&genesis_rec_path, b"{\"tampered\":true}").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, Some(&root)),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&genesis_rec_path, &orig_genesis).unwrap();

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
        store.resolve_verified_app_binary(bid, None, kid, Some(&root)),
        Err(CasError::CorruptHead { .. })
    ));
    fs::write(&head_path, &orig_head).unwrap();

    // `wrela-admit recover` refuses silent rollback of healthy head without --force-rollback!
    let sneaky = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args([
            "recover",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &r1.receipt_id.to_hex(),
            "--cas",
            dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!sneaky.status.success());
    assert!(String::from_utf8_lossy(&sneaky.stderr).contains("--force-rollback"));

    // Deleting archive head still refuses rollback of healthy app head without --force-rollback!
    fs::remove_file(store.head_path(&HeadSlot::Archive(bid))).unwrap();
    let sneaky_arch = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args([
            "recover",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &r1.receipt_id.to_hex(),
            "--cas",
            dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!sneaky_arch.status.success());
    assert!(String::from_utf8_lossy(&sneaky_arch.stderr).contains("--force-rollback"));

    // Deleting app head triggers RecoveryRequired, restored cleanly by `wrela-admit recover`.
    fs::remove_file(store.head_path(&HeadSlot::App(bid))).unwrap();
    assert!(matches!(
        store.check_recovery_invariant(),
        Err(CasError::RecoveryRequired { .. })
    ));
    let rec_out = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args([
            "recover",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &r2.receipt_id.to_hex(),
            "--cas",
            dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        rec_out.status.success(),
        "recover failed: {}",
        String::from_utf8_lossy(&rec_out.stderr)
    );
    assert!(
        store
            .resolve_verified_app_binary(bid, None, kid, Some(&root))
            .is_ok()
    );

    // Worse candidate promotion MUST fail closed via `wrela-admit promote`!
    let (r_worse, b_worse) = make_app_receipt(
        bid,
        kid,
        &[0x0090_0513, 0x0000_8067],
        CostVec {
            alu: 20,
            mem: 8,
            branch: 4,
            mul_div: 0,
        },
    );
    fix_admit_app(&store, &r_worse, &b_worse, false);
    let bad_prom = Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args([
            "promote",
            "--behavior-id",
            &bid.to_hex(),
            "--receipt",
            &r_worse.receipt_id.to_hex(),
            "--cas",
            dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !bad_prom.status.success(),
        "dominated candidate must fail promotion"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn zstd_export_roundtrip_and_tamper_and_bounded_cap() {
    let (dir, store) = temp_cas();
    let mut big_ndjson = String::new();
    for i in 0..400 {
        big_ndjson.push_str(&format!(
            "{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"WrelaConst_{i}\"}}}}\n"
        ));
    }
    let raw_bytes = big_ndjson.as_bytes();
    let raw_digest = sha256(raw_bytes);
    let encoded = CasStore::encode_export_for_storage(raw_bytes).unwrap();
    assert!(is_zstd_bytes(&encoded));
    assert_eq!(&encoded[..4], &ZSTD_MAGIC);
    assert!(encoded.len() < raw_bytes.len() / 2);

    let stored_digest = fix_put_export(&store, raw_bytes);
    assert_eq!(stored_digest, raw_digest);
    assert_eq!(
        store.get_verified_export_object(stored_digest).unwrap(),
        raw_bytes
    );
    assert!(zstd_decompress_bounded(&encoded, 128).is_err());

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
    assert_eq!(
        store.get_verified_export_object(stored_digest).unwrap(),
        raw_bytes
    );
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
fn bare_rel_atomic_write_stdlib_validation_and_compiler_transitive_trust() {
    let (dir, store) = temp_cas();
    let kid = CoreKernelId::new(sha256(b"kernel_dag_c1"));
    let bid = BehaviorId::new(sha256(b"bid_dag_c1"));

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
        .unwrap();
    assert!(status.success());
    assert_eq!(
        fs::read_to_string(rel_dir.join("bare_state.json")).unwrap(),
        "{\"ok\":true}\n"
    );

    assert!(
        validate_stdlib_module_name("Init")
            .unwrap_err()
            .contains("reserved module")
    );
    assert!(validate_stdlib_module_name("../evil").is_err());

    let mk_comp = |words: &[u32], tag: &str| {
        let bin = encode_program_bytes(words);
        let ch = format!("{{\"ch\":\"{tag}\"}}\n").into_bytes();
        let pf = format!("{{\"pf\":\"{tag}\"}}\n").into_bytes();
        let rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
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
                representative_cost: CostVec {
                    alu: 8,
                    mem: 0,
                    branch: 1,
                    mul_div: 0,
                },
                code_bytes: bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(1),
        );
        (rcpt, bin, ch, pf)
    };
    let (c1, c1_bin, c1_ch, c1_pf) = mk_comp(&[0x0010_0513, 0x0000_8067], "c1");
    fix_admit_compiler(
        &store,
        &c1,
        &c1_bin,
        &c1_ch,
        &c1_pf,
        "verified Stage-2 'c1'",
    );

    let app_words = [0x0020_0513u32, 0x0000_8067u32];
    let app_bin = encode_program_bytes(&app_words);
    let app_spec = b"spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 2 }\n".to_vec();
    let app_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: Some(DeployId::new(sha256(b"dep"))),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: format!("compiler:{}", c1.body.bin_digest),
            sandboxed: true,
            spec_digest: Some(sha256(&app_spec)),
            bin_digest: sha256(&app_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 4,
            representative_cost: CostVec {
                alu: 4,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: app_bin.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&app_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_app(&store, &app_rcpt, &[app_bin, app_spec], true);

    let (c2, c2_bin, c2_ch, c2_pf) = mk_comp(&[0x0030_0513, 0x0000_8067], "c2");
    fix_admit_compiler(
        &store,
        &c2,
        &c2_bin,
        &c2_ch,
        &c2_pf,
        "verified Stage-2 'c2'",
    );
    assert!(
        store
            .resolve_verified_app_binary(bid, None, kid, None)
            .is_ok()
    );

    let pf_path = store.object_path(sha256(&c1_pf));
    let orig_pf = fs::read(&pf_path).unwrap();
    fs::write(&pf_path, b"TAMPERED").unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid, None, kid, None),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&pf_path, &orig_pf).unwrap();
    assert!(
        store
            .resolve_verified_app_binary(bid, None, kid, None)
            .is_ok()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn target_cone_selective_invalidation_and_zstd_level_invariance() {
    let (dir, store) = temp_cas();
    let repo = dir.join("fake_repo");
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Isa")).unwrap();
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Domains")).unwrap();
    fs::write(
        repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"),
        "-- q initial\n",
    )
    .unwrap();
    fs::write(
        repo.join("lean/targets/WrelaTargets/Domains/SecHw.lean"),
        "-- s initial\n",
    )
    .unwrap();

    let kid = CoreKernelId::new(sha256(b"sel_kid"));
    let (bid_rv64, bid_q, bid_s) = (
        BehaviorId::new(sha256(b"bid_rv64")),
        BehaviorId::new(sha256(b"bid_q")),
        BehaviorId::new(sha256(b"bid_s")),
    );
    let (q_mods, s_mods) = (
        vec!["WrelaTargets.Isa.Quantum".to_string()],
        vec!["WrelaTargets.Domains.SecHw".to_string()],
    );
    let (q_cone, s_cone) = (
        target_cone_identity_digest(&repo, &q_mods).unwrap(),
        target_cone_identity_digest(&repo, &s_mods).unwrap(),
    );

    let (r_rv, b_rv) = make_app_receipt(
        bid_rv64,
        kid,
        &[0x0010_0513, 0x0000_8067],
        CostVec {
            alu: 4,
            mem: 0,
            branch: 1,
            mul_div: 0,
        },
    );
    let (r_q, b_q) = make_app_receipt_with_cone(
        bid_q,
        kid,
        q_cone,
        q_mods,
        &[0x0020_0513, 0x0000_8067],
        CostVec {
            alu: 6,
            mem: 0,
            branch: 1,
            mul_div: 0,
        },
    );
    let (r_s, b_s) = make_app_receipt_with_cone(
        bid_s,
        kid,
        s_cone,
        s_mods,
        &[0x0030_0513, 0x0000_8067],
        CostVec {
            alu: 5,
            mem: 0,
            branch: 1,
            mul_div: 0,
        },
    );
    fix_admit_app(&store, &r_rv, &b_rv, true);
    fix_admit_app(&store, &r_q, &b_q, true);
    fix_admit_app(&store, &r_s, &b_s, true);

    fs::write(
        repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"),
        "-- q edited\n",
    )
    .unwrap();
    assert!(matches!(
        store.resolve_verified_app_binary(bid_q, None, kid, Some(&repo)),
        Err(CasError::TargetConeIdMismatch { .. })
    ));
    assert!(
        store
            .resolve_verified_app_binary(bid_rv64, None, kid, Some(&repo))
            .is_ok()
    );
    assert!(
        store
            .resolve_verified_app_binary(bid_s, None, kid, Some(&repo))
            .is_ok()
    );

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
        assert_eq!(
            CasStore::uncompressed_export_digest(&out.stdout).unwrap(),
            sha256(raw_b)
        );
    }

    let _ = fs::remove_dir_all(&dir);
}
