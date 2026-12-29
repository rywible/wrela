//! Tier 0A PX-10 integration & adversarial tests for split `SpecStdlibManifest`
//! (`.cas/heads/stdlib`) vs `ProoflibManifest` (`.cas/heads/prooflib`), locked
//! crash-recoverable migration (`wrela-admit migrate-stdlib-heads`), official `std.*`
//! namespace policy, transitive import closure resolution, and anti-aliasing guards.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::cas::*;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{BehaviorId, Digest, sha256};

static PX10_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn admit_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela-admit"))
}

fn fresh_dir(tag: &str) -> PathBuf {
    let seq = PX10_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_px10_admit_test_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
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

/// Seeds a populated legacy proof store (`InstallKind::Stdlib`, `ReceiptKind::StdlibAdmission`)
/// at `.cas/heads/stdlib` with 2 modules in its `StdlibManifest` DAG.
fn seed_legacy_proof_head(cas: &CasStore, kid: CoreKernelId) -> (Digest, Digest, Digest) {
    let src1 = b"namespace LegacyModA\ntheorem ok_a : True := trivial\nend LegacyModA\n";
    let ol1 = b"LEGACY_A_OLEAN";
    let exp1 = b"{\"mod\":\"LegacyModA\"}\n";
    let (sd1, od1, ed1) = (
        fix_put_obj(cas, src1),
        fix_put_obj(cas, ol1),
        fix_put_export(cas, exp1),
    );
    let src2 =
        b"import LegacyModA\nnamespace LegacyModB\ntheorem ok_b : True := LegacyModA.ok_a\nend LegacyModB\n";
    let ol2 = b"LEGACY_B_OLEAN";
    let exp2 = b"{\"mod\":\"LegacyModB\"}\n";
    let (sd2, od2, ed2) = (
        fix_put_obj(cas, src2),
        fix_put_obj(cas, ol2),
        fix_put_export(cas, exp2),
    );
    let man = StdlibManifest {
        schema_version: 2,
        modules: vec![
            StdlibModuleEntry {
                module_name: "LegacyModA".into(),
                source_digest: sd1,
                olean_digest: od1,
                export_digest: ed1,
                const_names: vec!["LegacyModA.ok_a".into()],
                deps: Vec::new(),
                library_size: 14,
            },
            StdlibModuleEntry {
                module_name: "LegacyModB".into(),
                source_digest: sd2,
                olean_digest: od2,
                export_digest: ed2,
                const_names: vec!["LegacyModB.ok_b".into()],
                deps: vec!["LegacyModA".into()],
                library_size: 18,
            },
        ],
        spec_behavior_ids: vec![BehaviorId::new(sha256(b"px10_legacy_spec"))],
        mdl_before_total: 300,
        mdl_after_total: 160,
        mdl_saved_units: 140,
    };
    let md = fix_put_obj(cas, &man.to_json().to_canonical_string().into_bytes());
    let rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::StdlibAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: sd2,
            challenge_export_digest: None,
            proof_export_digest: Some(ed2),
            solution_source_digest: Some(sd2),
            stdlib_digest: Some(md),
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec::default(),
            code_bytes: src2.len() as u64,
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
    let rid = fix_put_receipt(cas, &rcpt);
    let rec = InstallRecord {
        schema_version: 2,
        kind: InstallKind::Stdlib,
        slot: "stdlib".into(),
        target_digest: rid,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: "legacy proof head".into(),
    };
    let rd = fix_put_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(&HeadSlot::Stdlib),
        ChecksummedHead::new("stdlib", rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    (rd, rid, md)
}

#[test]
fn px10_spec_stdlib_official_namespace_user_packages_cycles_tamper_and_timing() {
    let root = repo_root();
    let tmp = fresh_dir("spec_stdlib_policy");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // Prepare official publisher key + policy outside .cas/.
    let official_key = b"wrela-official-test-signing-key-v1-secret-material";
    let key_path = tmp.join("official.key");
    fs::write(&key_path, official_key).unwrap();
    let policy = OfficialPublisherPolicy {
        schema_version: 1,
        publisher_id: "wrela-official-test".into(),
        authorized_key_sha256s: vec![sha256(official_key)],
    };
    let policy_path = tmp.join("official_policy.json");
    fs::write(&policy_path, policy.to_json().to_pretty_string()).unwrap();

    let wrong_key_path = tmp.join("forged.key");
    fs::write(&wrong_key_path, b"attacker-forged-key").unwrap();

    // 1. Unauthorized official `std.*` install (no key) -> REJECTED!
    let out_no_key = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--manifest-dir",
            root.join("stdlib").to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!out_no_key.status.success());
    assert!(
        String::from_utf8_lossy(&out_no_key.stderr).contains("UnauthorizedNamespace"),
        "expected UnauthorizedNamespace, got: {}",
        String::from_utf8_lossy(&out_no_key.stderr)
    );

    // 2. Forged key for official `std.*` -> REJECTED!
    let out_forged = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--manifest-dir",
            root.join("stdlib").to_str().unwrap(),
            "--official-policy",
            policy_path.to_str().unwrap(),
            "--official-publisher-key",
            wrong_key_path.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!out_forged.status.success());
    assert!(String::from_utf8_lossy(&out_forged.stderr).contains("UnauthorizedNamespace"));

    // 3. Authorized official `stdlib/` install -> SUCCEEDS!
    let out_ok = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--manifest-dir",
            root.join("stdlib").to_str().unwrap(),
            "--official-policy",
            policy_path.to_str().unwrap(),
            "--official-publisher-key",
            key_path.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out_ok.status.success(),
        "authorized official stdlib install failed: {}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let inst_json = parse_json(&String::from_utf8_lossy(&out_ok.stdout)).unwrap();
    assert_eq!(inst_json.req_str("head_slot").unwrap(), "stdlib");
    assert_eq!(
        inst_json.req_str("schema_kind").unwrap(),
        SPEC_STDLIB_MANIFEST_SCHEMA_KIND
    );
    assert_eq!(inst_json.req_u64("package_count").unwrap(), 6);
    let parent_rd = inst_json
        .req_str("install_record_digest")
        .unwrap()
        .to_string();

    // 4. Cold & warm deterministic transitive import-closure resolution timing!
    let t_cold = Instant::now();
    let cold = cas
        .resolve_spec_stdlib_import_closure(&["std.physics", "std.postgres"], Some(kid))
        .expect("cold transitive resolution must succeed");
    let cold_us = t_cold.elapsed().as_micros();
    let t_warm = Instant::now();
    let warm = cas
        .resolve_spec_stdlib_import_closure(&["std.postgres", "std.physics"], Some(kid))
        .expect("warm transitive resolution must succeed");
    let warm_us = t_warm.elapsed().as_micros();
    // Order-independent requested list yields identical topological output and closure digest!
    let names: Vec<&str> = cold
        .packages
        .iter()
        .map(|p| p.entry.package_name.as_str())
        .collect();
    assert_eq!(names, vec!["std", "std.physics", "std.postgres"]);
    assert_eq!(cold.closure_semantic_digest, warm.closure_semantic_digest);
    eprintln!(
        "[PX-10 timing] transitive spec closure (3 pkgs): cold={}us (internal={}us), warm={}us (internal={}us)",
        cold_us, cold.elapsed_us, warm_us, warm.elapsed_us
    );

    // 5. Unverified/missing import MUST fail closed!
    assert!(matches!(
        cas.resolve_spec_stdlib_import_closure(&["std.nonexistent"], Some(kid)),
        Err(CasError::NotFound { .. })
    ));

    // 6. User-published non-official package depending on `std` allowed WITHOUT official key!
    //    Also verify claiming `--claim-official-namespace` on non-`std.*` is REJECTED!
    let user_src = tmp.join("acme_ledger.wrela");
    fs::write(
        &user_src,
        "# user comment\nvocab AcmeLedger {\n  label \"v1 label\"\n  def fee(x : U64) -> U64 = x + 1\n}\n",
    )
    .unwrap();
    let spoof_out = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--package",
            "acme.ledger",
            "--version",
            "1.0.0",
            "--source",
            user_src.to_str().unwrap(),
            "--dep",
            "std",
            "--claim-official-namespace",
            "--append",
            "--expected-parent-record",
            &parent_rd,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!spoof_out.status.success());
    assert!(String::from_utf8_lossy(&spoof_out.stderr).contains("UnauthorizedNamespace"));

    let user_ok = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--package",
            "acme.ledger",
            "--version",
            "1.0.0",
            "--source",
            user_src.to_str().unwrap(),
            "--dep",
            "std",
            "--append",
            "--expected-parent-record",
            &parent_rd,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        user_ok.status.success(),
        "user package append failed: {}",
        String::from_utf8_lossy(&user_ok.stderr)
    );
    let user_json = parse_json(&String::from_utf8_lossy(&user_ok.stdout)).unwrap();
    let parent_rd2 = user_json
        .req_str("install_record_digest")
        .unwrap()
        .to_string();

    // Unrelated package addition MUST NOT change `std.physics` + `std.postgres` closure_semantic_digest!
    let after_user = cas
        .resolve_spec_stdlib_import_closure(&["std.physics", "std.postgres"], Some(kid))
        .unwrap();
    assert_eq!(
        after_user.closure_semantic_digest, cold.closure_semantic_digest,
        "unrelated package edit must never change closure_semantic_digest"
    );

    // Comment/whitespace/label-only edit on `acme.ledger` preserves `semantic_digest` while changing `raw_source_digest`!
    let acme_before = cas
        .resolve_spec_stdlib_import_closure(&["acme.ledger"], Some(kid))
        .unwrap();
    let user_src_reformatted = tmp.join("acme_ledger_v2.wrela");
    fs::write(
        &user_src_reformatted,
        "# completely different comment!\n\nvocab AcmeLedger { label \"edited human label\" def fee(x:U64)->U64=x+1 }\n",
    )
    .unwrap();
    let user_reformat = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--package",
            "acme.ledger",
            "--version",
            "1.0.1",
            "--source",
            user_src_reformatted.to_str().unwrap(),
            "--dep",
            "std",
            "--append",
            "--expected-parent-record",
            &parent_rd2,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(user_reformat.status.success());
    let acme_after = cas
        .resolve_spec_stdlib_import_closure(&["acme.ledger"], Some(kid))
        .unwrap();
    assert_ne!(
        acme_before.packages[1].entry.raw_source_digest,
        acme_after.packages[1].entry.raw_source_digest
    );
    assert_eq!(
        acme_before.packages[1].entry.semantic_digest, acme_after.packages[1].entry.semantic_digest,
        "comment/whitespace/label edits must preserve semantic_digest"
    );
    assert_eq!(
        acme_before.closure_semantic_digest,
        acme_after.closure_semantic_digest
    );

    // 7. Stale parent rejection on --append!
    let stale_out = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--package",
            "acme.stale",
            "--version",
            "1.0.0",
            "--source",
            user_src.to_str().unwrap(),
            "--append",
            "--expected-parent-record",
            &parent_rd, // stale!
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!stale_out.status.success());
    assert!(String::from_utf8_lossy(&stale_out.stderr).contains("stale parent"));

    // 8. Cyclic dependency rejection in batch manifest!
    let cyc_dir = tmp.join("cyclic_pkg");
    fs::create_dir_all(&cyc_dir).unwrap();
    fs::write(cyc_dir.join("a.wrela"), "vocab A { def a() -> U64 = 1 }").unwrap();
    fs::write(cyc_dir.join("b.wrela"), "vocab B { def b() -> U64 = 2 }").unwrap();
    fs::write(
        cyc_dir.join("manifest.json"),
        r#"{
          "packages": [
            {"package_name": "cyc.a", "version": "1.0.0", "source_path": "a.wrela", "deps": ["cyc.b"]},
            {"package_name": "cyc.b", "version": "1.0.0", "source_path": "b.wrela", "deps": ["cyc.a"]}
          ]
        }"#,
    )
    .unwrap();
    let cyc_out = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--manifest-dir",
            cyc_dir.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!cyc_out.status.success());
    assert!(String::from_utf8_lossy(&cyc_out.stderr).contains("cyclic"));

    // 9. Tampered dependency object in `.cas/objects/` MUST fail closure resolution!
    let std_obj = cas.object_path(acme_after.packages[0].entry.raw_source_digest);
    let orig_std_bytes = fs::read(&std_obj).unwrap();
    fs::write(&std_obj, b"TAMPERED_DEPENDENCY_SOURCE").unwrap();
    assert!(matches!(
        cas.resolve_spec_stdlib_import_closure(&["acme.ledger"], Some(kid)),
        Err(CasError::CorruptObject { .. })
    ));
    fs::write(&std_obj, &orig_std_bytes).unwrap();
    assert!(
        cas.resolve_spec_stdlib_import_closure(&["acme.ledger"], Some(kid))
            .is_ok()
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn px10_live_binary_migration_recovery_mixed_heads_and_anti_aliasing() {
    let root = repo_root();
    let tmp = fresh_dir("live_migration");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 1. Populated legacy store at `.cas/heads/stdlib`: refused before migration!
    let (leg_rd, leg_rid, leg_md) = seed_legacy_proof_head(&cas, kid);
    assert!(matches!(
        cas.verify_spec_stdlib_head(Some(kid)),
        Err(CasError::MigrationRequired { .. })
    ));
    assert!(matches!(
        cas.verify_prooflib_head(Some(kid), Some(&root)),
        Err(CasError::MigrationRequired { .. })
    ));

    // Trying to install curated spec stdlib BEFORE migration MUST fail closed with MigrationRequired!
    let user_src = tmp.join("acme.wrela");
    fs::write(&user_src, "vocab Acme { def x() -> U64 = 1 }").unwrap();
    let blocked = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--package",
            "acme.blocked",
            "--version",
            "1.0.0",
            "--source",
            user_src.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("MigrationRequired"));

    // 2. Run live `wrela-admit migrate-stdlib-heads` -> migrates cleanly with preserved history!
    let mig_out = Command::new(admit_bin())
        .args([
            "migrate-stdlib-heads",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        mig_out.status.success(),
        "migrate-stdlib-heads failed: {}",
        String::from_utf8_lossy(&mig_out.stderr)
    );
    let mj = parse_json(&String::from_utf8_lossy(&mig_out.stdout)).unwrap();
    assert_eq!(mj.req_str("status").unwrap(), "migrated");
    assert!(mj.req_bool("migrated").unwrap());
    assert_eq!(
        mj.req_str("legacy_head_record_digest").unwrap(),
        leg_rd.to_hex()
    );
    assert_eq!(mj.req_str("legacy_receipt_id").unwrap(), leg_rid.to_hex());
    assert_eq!(
        mj.req_str("legacy_manifest_digest").unwrap(),
        leg_md.to_hex()
    );
    assert_eq!(mj.req_u64("module_count").unwrap(), 2);
    assert_eq!(mj.req_u64("lineage_len").unwrap(), 2);

    // 3. After migration, curated spec stdlib can be installed cleanly at `.cas/heads/stdlib`
    //    WITHOUT interfering with `.cas/heads/prooflib`!
    let ok_user = Command::new(admit_bin())
        .args([
            "install-spec-stdlib",
            "--package",
            "acme.clean",
            "--version",
            "1.0.0",
            "--source",
            user_src.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(ok_user.status.success());
    assert!(cas.verify_spec_stdlib_head(Some(kid)).unwrap().is_some());
    assert!(
        cas.verify_prooflib_head(Some(kid), Some(&root))
            .unwrap()
            .is_some()
    );
    cas.check_recovery_invariant().unwrap();

    // 4. `recover-stdlib` MUST refuse a legacy `StdlibAdmission` receipt!
    fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();
    let bad_rec = Command::new(admit_bin())
        .args([
            "recover-stdlib",
            "--receipt",
            &leg_rid.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!bad_rec.status.success());
    assert!(String::from_utf8_lossy(&bad_rec.stderr).contains("MixedHeadKind"));

    // 5. Mixed dual-head store (legacy `heads/stdlib` AND active `heads/prooflib` with no journal) -> MixedHeadKind!
    atomic_write(
        &cas.head_path(&HeadSlot::Stdlib),
        ChecksummedHead::new("stdlib", leg_rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    assert!(matches!(
        cas.verify_prooflib_head(Some(kid), Some(&root)),
        Err(CasError::MixedHeadKind { .. })
    ));
    let mix_out = Command::new(admit_bin())
        .args([
            "migrate-stdlib-heads",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(!mix_out.status.success());
    assert!(String::from_utf8_lossy(&mix_out.stderr).contains("MixedHeadKind"));

    let _ = fs::remove_dir_all(&tmp);
}
