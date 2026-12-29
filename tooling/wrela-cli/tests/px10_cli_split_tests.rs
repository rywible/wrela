//! Tier 2A CLI end-to-end tests for PX-10: split curated `stdlib` (`.cas/heads/stdlib`) vs
//! open `prooflib` (`.cas/heads/prooflib`), locked crash-recoverable `wrela migrate-stdlib-heads`,
//! curated `stdlib/*.wrela` syntax & typechecking, official namespace policy, `wrela gc`,
//! and prooflib updates preserving prior admitted app receipts.

mod common;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use common::{
    fix_admit_app, fix_install_legacy_stdlib, fix_install_prooflib, fix_put_obj, fix_put_receipt,
    fix_write_head,
};
use wrela_admit::cas::{
    AdmissionReceipt, CasError, CasStore, ChecksummedHead, CompositionStyle, ControlStyle,
    CostBound, CostVec, HeadSlot, IsaProfile, MigrationPhase, NicheKey, OfficialPublisherPolicy,
    PROOFLIB_MANIFEST_SCHEMA_KIND, ReceiptBody, ReceiptKind, ReceiptTelemetry, ReuseBucket,
    SPEC_STDLIB_CHECKER_MODE, SPEC_STDLIB_MANIFEST_SCHEMA_KIND, SizeBucket, SpecStdlibManifest,
    SpecStdlibPackageEntry, SpecStdlibProvenance, StdlibMigrationJournal, atomic_write,
    compute_spec_package_semantic_digest,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{BehaviorId, sha256};
use wrela_policy::cas_admin::CasAdminExt;
use wrela_spec::check_file_on_disk;

static CLI_PX10_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn wrela_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela"))
}

fn fresh_dir(tag: &str) -> PathBuf {
    let seq = CLI_PX10_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_px10_cli_test_{tag}_{}_{}",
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

#[test]
fn px10_curated_stdlib_files_all_parse_and_typecheck_cleanly() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let stdlib_dir = root.join("stdlib");
    let manifest_raw = fs::read_to_string(stdlib_dir.join("manifest.json")).unwrap();
    let manifest = parse_json(&manifest_raw).expect("stdlib/manifest.json must be valid JSON");
    let pkgs = manifest.req_array("packages").unwrap();
    assert_eq!(pkgs.len(), 6, "expected 6 curated official stdlib packages");

    for pkg in pkgs {
        let pkg_name = pkg.req_str("package_name").unwrap();
        let rel = pkg.req_str("source_path").unwrap();
        let path = stdlib_dir.join(rel);
        assert!(
            path.is_file(),
            "missing curated stdlib file {}",
            path.display()
        );
        let checked = check_file_on_disk(&path, &defaults).unwrap_or_else(|e| {
            panic!(
                "curated official package '{pkg_name}' ({}) failed wrela-spec check: {e}",
                path.display()
            )
        });
        assert!(
            !checked.name().is_empty(),
            "checked stdlib package '{pkg_name}' must have a non-empty name"
        );
    }

    // Legacy `specs/vocabs/vocab_*.wrela` MUST remain intact until PX-16!
    for f in [
        "vocab_postgres.wrela",
        "vocab_rabbitmq.wrela",
        "vocab_physics.wrela",
    ] {
        assert!(
            root.join("specs/vocabs").join(f).is_file(),
            "existing specs/vocabs/{f} must remain untouched"
        );
    }
}

#[test]
fn px10_cli_legacy_refusal_migration_curated_stdlib_install_resolve_and_prooflib_isolation() {
    let root = repo_root();
    let tmp = fresh_dir("cli_e2e");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 1. Seed a legacy proof head at `.cas/heads/stdlib`.
    let (leg_rd, leg_rid, _) = fix_install_legacy_stdlib(
        &cas,
        "LegacyHelper",
        b"namespace LegacyHelper\ntheorem helper : True := trivial\nend LegacyHelper\n",
        b"LEGACY_HELPER_OLEAN",
        b"{\"mod\":\"LegacyHelper\"}\n",
        vec!["LegacyHelper.helper".into()],
        Vec::new(),
        15,
        vec![BehaviorId::new(sha256(b"bid_legacy"))],
        100,
        50,
        50,
        six_kernels(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );

    // 2. `wrela stdlib`, `wrela prooflib`, `wrela gc` MUST fail closed with MigrationRequired!
    for sub in ["stdlib", "prooflib", "gc"] {
        let out = Command::new(wrela_bin())
            .args([
                sub,
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "wrela {sub} MUST fail closed on unmigrated legacy heads/stdlib"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("MigrationRequired"),
            "wrela {sub} stderr should report MigrationRequired: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // `wrela capabilities --json` reports `stdlib_migration_required: true` cleanly.
    let cap_pre = Command::new(wrela_bin())
        .args([
            "capabilities",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(cap_pre.status.success());
    let cap_pre_j = parse_json(&String::from_utf8_lossy(&cap_pre.stdout)).unwrap();
    assert!(cap_pre_j.req_bool("stdlib_migration_required").unwrap());

    // 3. Migrate via `wrela migrate-stdlib-heads --json`!
    let mig = Command::new(wrela_bin())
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
        mig.status.success(),
        "wrela migrate-stdlib-heads failed: {}",
        String::from_utf8_lossy(&mig.stderr)
    );
    let mig_j = parse_json(&String::from_utf8_lossy(&mig.stdout)).unwrap();
    assert_eq!(mig_j.req_str("status").unwrap(), "migrated");
    assert_eq!(
        mig_j.req_str("legacy_head_record_digest").unwrap(),
        leg_rd.to_hex()
    );
    assert_eq!(
        mig_j.req_str("legacy_receipt_id").unwrap(),
        leg_rid.to_hex()
    );

    // 4. `wrela prooflib --json` now reports the migrated prooflib DAG, while `wrela stdlib --json`
    //    reports installed=false (ZERO aliasing!).
    let pf_out = Command::new(wrela_bin())
        .args([
            "prooflib",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(pf_out.status.success());
    let pf_j = parse_json(&String::from_utf8_lossy(&pf_out.stdout)).unwrap();
    assert!(pf_j.req_bool("installed").unwrap());
    assert_eq!(pf_j.req_str("head_slot").unwrap(), "prooflib");
    assert_eq!(
        pf_j.req_str("schema_kind").unwrap(),
        PROOFLIB_MANIFEST_SCHEMA_KIND
    );
    assert!(pf_j.req_bool("migrated_from_legacy").unwrap());
    assert_eq!(pf_j.req_u64("module_count").unwrap(), 1);
    let pf_rcpt_hex = pf_j.req_str("receipt_id").unwrap().to_string();

    let std_empty = Command::new(wrela_bin())
        .args([
            "stdlib",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(std_empty.status.success());
    let std_empty_j = parse_json(&String::from_utf8_lossy(&std_empty.stdout)).unwrap();
    assert!(!std_empty_j.req_bool("installed").unwrap());
    assert_eq!(std_empty_j.req_str("head_slot").unwrap(), "stdlib");

    // 5. Install official `stdlib/` via `wrela stdlib install --from-dir stdlib/` with authorized key+policy!
    let key_bytes = b"cli-e2e-official-publisher-key";
    let key_path = tmp.join("pub.key");
    fs::write(&key_path, key_bytes).unwrap();
    let policy = OfficialPublisherPolicy {
        schema_version: 1,
        publisher_id: "wrela-official-e2e".into(),
        authorized_key_sha256s: vec![sha256(key_bytes)],
    };
    let policy_path = tmp.join("pub_policy.json");
    fs::write(&policy_path, policy.to_json().to_pretty_string()).unwrap();

    let inst = Command::new(wrela_bin())
        .args([
            "stdlib",
            "install",
            "--from-dir",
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
        inst.status.success(),
        "wrela stdlib install failed: {}",
        String::from_utf8_lossy(&inst.stderr)
    );
    let inst_j = parse_json(&String::from_utf8_lossy(&inst.stdout)).unwrap();
    assert_eq!(inst_j.req_u64("package_count").unwrap(), 6);
    assert_eq!(
        inst_j.req_str("schema_kind").unwrap(),
        SPEC_STDLIB_MANIFEST_SCHEMA_KIND
    );
    let spec_std_rcpt_hex = inst_j.req_str("receipt_id").unwrap().to_string();

    // 6. `wrela stdlib resolve --package std.physics --json` resolves `[std, std.physics]`.
    let res = Command::new(wrela_bin())
        .args([
            "stdlib",
            "resolve",
            "--package",
            "std.physics",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(res.status.success());
    let res_j = parse_json(&String::from_utf8_lossy(&res.stdout)).unwrap();
    assert_eq!(res_j.req_u64("package_count").unwrap(), 2);
    let resolved_names: Vec<&str> = res_j
        .req_array("packages")
        .unwrap()
        .iter()
        .map(|p| p.req_str("package_name").unwrap())
        .collect();
    assert_eq!(resolved_names, vec!["std", "std.physics"]);

    // 7. Admit an app referencing migrated prooflib receipt, then update `.cas/heads/prooflib`,
    //    run `wrela gc`, and verify prior app receipt remains 100% valid!
    let bid = BehaviorId::new(sha256(b"cli_app_bid"));
    let bin = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
    let spec_b = b"spec dummy {}".to_vec();
    let ch_b = b"{\"ch\":1}\n".to_vec();
    let pf_b = b"{\"pf\":1}\n".to_vec();
    let app_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: Some(sha256(&spec_b)),
            bin_digest: sha256(&bin),
            challenge_export_digest: Some(sha256(&ch_b)),
            proof_export_digest: Some(sha256(&pf_b)),
            solution_source_digest: None,
            stdlib_digest: Some(wrela_admit::sha256::Digest::from_hex(&pf_rcpt_hex).unwrap()),
            cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 0, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec {
                alu: 2,
                mem: 0,
                branch: 0,
                mul_div: 0,
            },
            code_bytes: bin.len() as u64,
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
    fix_admit_app(&cas, &app_rcpt, &[&spec_b, &bin, &ch_b, &pf_b]);

    // Replace `.cas/heads/prooflib` with a newer prooflib module.
    let (_, new_pf_rid) = fix_install_prooflib(
        &cas,
        "NewerProofLib",
        b"namespace NewerProofLib\ntheorem z : True := trivial\nend NewerProofLib\n",
        b"NEWER_OLEAN",
        b"{\"mod\":\"NewerProofLib\"}\n",
        vec!["NewerProofLib.z".into()],
        Vec::new(),
        10,
        Vec::new(),
        100,
        50,
        50,
        six_kernels(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );

    // Run real `wrela gc --cas` -> MUST succeed and keep prior app + both heads valid!
    let gc_out = Command::new(wrela_bin())
        .args([
            "gc",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        gc_out.status.success(),
        "wrela gc failed after prooflib update: {}",
        String::from_utf8_lossy(&gc_out.stderr)
    );
    let resolved_app = cas
        .resolve_verified_app_binary(bid, Some(app_rcpt.receipt_id), kid, Some(&root))
        .expect("prior app receipt MUST stay 100% valid after prooflib update + gc");
    assert_eq!(resolved_app.receipt.receipt_id, app_rcpt.receipt_id);

    // 8. Test missing head recovery for BOTH `recover-prooflib` AND `recover-stdlib`!
    fs::remove_file(cas.head_path(&HeadSlot::Prooflib)).unwrap();
    assert!(matches!(
        cas.check_recovery_invariant(),
        Err(CasError::RecoveryRequired { .. })
    ));
    let rec_pf = Command::new(wrela_bin())
        .args([
            "recover-prooflib",
            "--receipt",
            &new_pf_rid.to_hex(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(rec_pf.status.success());

    fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();
    assert!(matches!(
        cas.check_recovery_invariant(),
        Err(CasError::RecoveryRequired { .. })
    ));
    let rec_std = Command::new(wrela_bin())
        .args([
            "recover-stdlib",
            "--receipt",
            &spec_std_rcpt_hex,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(rec_std.status.success());
    assert!(cas.read_verified_spec_stdlib().unwrap().is_some());
    assert!(cas.read_verified_prooflib().unwrap().is_some());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn px10_cli_ls_fails_closed_on_pending_journal_and_mixed_heads_while_inspect_works_and_gc_protects_orphans()
 {
    let root = repo_root();
    let tmp = fresh_dir("ls_and_gc_guards");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();
    let sample_spec = root.join("specs/algorithms/sum_to_n.wrela");

    // 1. Seed a legacy proof store and test Phase 3 (`LegacyRetired`) & Phase 4 (`Completed`) journals
    //    where `.cas/heads/stdlib` is ALREADY absent!
    let (leg_rd, leg_rid, leg_md) = fix_install_legacy_stdlib(
        &cas,
        "LegacyLsMod",
        b"namespace LegacyLsMod\ntheorem ok : True := trivial\nend LegacyLsMod\n",
        b"LEGACY_LS_OLEAN",
        b"{\"mod\":\"LegacyLsMod\"}\n",
        vec!["LegacyLsMod.ok".into()],
        Vec::new(),
        12,
        vec![BehaviorId::new(sha256(b"ls_legacy_bid"))],
        100,
        50,
        50,
        six_kernels(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );

    // Unmigrated legacy store: BOTH `wrela ls` and `wrela ls --spec <app>` MUST fail with MigrationRequired!
    for extra in [vec![], vec!["--spec", sample_spec.to_str().unwrap()]] {
        let mut args = vec![
            "ls",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ];
        args.extend(extra);
        let out = Command::new(wrela_bin()).args(&args).output().unwrap();
        assert!(!out.status.success(), "wrela ls must fail on legacy store");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("MigrationRequired"),
            "expected MigrationRequired, got: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Defense-in-Depth #8: `load_stdlib_modules_for_proof` with explicit `--prooflib` MUST propagate
    // MigrationRequired (NOT swallow it)!
    let oob_dir = tmp.join("oob_prooflib");
    fs::create_dir_all(&oob_dir).unwrap();
    fs::write(
        oob_dir.join("OobMod.lean"),
        "namespace OobMod\ntheorem t : True := trivial\nend OobMod\n",
    )
    .unwrap();
    let oob_err =
        wrela_cli::load_stdlib_modules_for_proof(Some(oob_dir.to_str().unwrap()), &cas, &root, kid)
            .err()
            .expect("--prooflib MUST NOT swallow MigrationRequired");
    assert!(
        oob_err.contains("MigrationRequired"),
        "expected MigrationRequired from load_stdlib_modules_for_proof, got: {oob_err}"
    );

    // Migrate cleanly first so we have a valid prooflib head + digests.
    let mig = Command::new(wrela_bin())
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
    assert!(mig.status.success());
    let pf = cas.read_verified_prooflib().unwrap().unwrap();

    // Inject Phase 3 (`LegacyRetired`) and Phase 4 (`Completed`) pending migration journals:
    // BOTH `wrela ls` and `wrela ls --spec <app>` MUST fail closed with MigrationRequired!
    for phase in [MigrationPhase::LegacyRetired, MigrationPhase::Completed] {
        let j = StdlibMigrationJournal::new(
            phase,
            leg_rd,
            leg_rid,
            leg_md,
            pf.manifest_digest,
            pf.receipt_id,
            pf.record_digest,
            kid,
            TargetConeId::empty(),
            1000,
            1001,
        );
        atomic_write(
            &cas.migration_journal_path(),
            j.to_json().to_pretty_string().as_bytes(),
        )
        .unwrap();

        for extra in [vec![], vec!["--spec", sample_spec.to_str().unwrap()]] {
            let mut args = vec![
                "ls",
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
                "--json",
            ];
            args.extend(extra);
            let out = Command::new(wrela_bin()).args(&args).output().unwrap();
            assert!(
                !out.status.success(),
                "wrela ls must fail on pending {} journal",
                phase.as_str()
            );
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("MigrationRequired"),
                "expected MigrationRequired for phase {}, got: {}",
                phase.as_str(),
                String::from_utf8_lossy(&out.stderr)
            );
        }
        // `wrela inspect prooflib` stays forensic-friendly for rescue!
        let insp = Command::new(wrela_bin())
            .args([
                "inspect",
                "prooflib",
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            insp.status.success(),
            "wrela inspect prooflib should remain forensic-friendly: {}",
            String::from_utf8_lossy(&insp.stderr)
        );
        fs::remove_file(cas.migration_journal_path()).unwrap();
    }

    // Mixed dual-head store (legacy `heads/stdlib` + active `heads/prooflib`, no journal):
    // BOTH `wrela ls` and `wrela ls --spec <app>` MUST fail closed with MixedHeadKind!
    atomic_write(
        &cas.head_path(&HeadSlot::Stdlib),
        ChecksummedHead::new("stdlib", leg_rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    for extra in [vec![], vec!["--spec", sample_spec.to_str().unwrap()]] {
        let mut args = vec![
            "ls",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ];
        args.extend(extra);
        let out = Command::new(wrela_bin()).args(&args).output().unwrap();
        assert!(
            !out.status.success(),
            "wrela ls must fail on mixed dual-head store"
        );
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("MixedHeadKind"),
            "expected MixedHeadKind, got: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    // `load_stdlib_modules_for_proof` with `--prooflib` MUST ALSO propagate MixedHeadKind!
    let mix_oob =
        wrela_cli::load_stdlib_modules_for_proof(Some(oob_dir.to_str().unwrap()), &cas, &root, kid)
            .err()
            .expect("--prooflib MUST NOT swallow MixedHeadKind");
    assert!(
        mix_oob.contains("MixedHeadKind"),
        "expected MixedHeadKind, got: {mix_oob}"
    );
    // `wrela inspect prooflib` still works forensically!
    let insp_mix = Command::new(wrela_bin())
        .args([
            "inspect",
            "prooflib",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(insp_mix.status.success());

    // Blocking #2 live `gc()` regression: orphaned legacy `StdlibAdmission` receipt, NO `heads/prooflib`,
    // manually seeded curated `heads/stdlib` -> `gc(false)` MUST fail closed with `RecoveryRequired`
    // and MUST NOT delete the legacy manifest/module blobs!
    let tmp_gc = fresh_dir("gc_orphan_legacy_guard");
    let cas_gc = CasStore::new(tmp_gc.join(".cas"));
    let (_gc_leg_rd, gc_leg_rid, gc_leg_md) = fix_install_legacy_stdlib(
        &cas_gc,
        "LegacyKeepMe",
        b"namespace LegacyKeepMe\ntheorem keep : True := trivial\nend LegacyKeepMe\n",
        b"KEEP_ME_OLEAN",
        b"{\"mod\":\"LegacyKeepMe\"}\n",
        vec!["LegacyKeepMe.keep".into()],
        Vec::new(),
        10,
        vec![BehaviorId::new(sha256(b"gc_keep_bid"))],
        100,
        50,
        50,
        six_kernels(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );
    fs::remove_file(cas_gc.head_path(&HeadSlot::Stdlib)).unwrap();

    // Manually seed a curated SpecStdlib head at `.cas/heads/stdlib`.
    let raw = b"vocab CuratedSeed { def k() -> U64 = 1 }";
    let raw_d = fix_put_obj(&cas_gc, raw);
    let sem_d = compute_spec_package_semantic_digest(raw, &[]).unwrap();
    let cur_man = SpecStdlibManifest::new(vec![SpecStdlibPackageEntry {
        package_name: "acme.seed".into(),
        version: "1.0.0".into(),
        official_namespace: false,
        raw_source_digest: raw_d,
        semantic_digest: sem_d,
        deps: Vec::new(),
        provenance: SpecStdlibProvenance {
            author: "a".into(),
            origin: "o".into(),
            published_unix_secs: 1,
            official_auth: None,
        },
    }])
    .unwrap();
    let cur_md = fix_put_obj(
        &cas_gc,
        &cur_man.to_json().to_canonical_string().into_bytes(),
    );
    let cur_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::SpecStdlibAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: SPEC_STDLIB_CHECKER_MODE.into(),
            sandboxed: false,
            spec_digest: Some(cur_md),
            bin_digest: cur_md,
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: Some(cur_md),
            stdlib_digest: Some(cur_md),
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec::default(),
            code_bytes: raw.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: NicheKey {
                control_style: ControlStyle::Branchless,
                isa_profile: IsaProfile::Rv64I,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::Standalone,
                composition_style: CompositionStyle::Standalone,
            },
            kernels_ok: 0,
            kernels_total: 0,
            kernel_names: Vec::new(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(0),
    );
    let cur_rid = fix_put_receipt(&cas_gc, &cur_rcpt);
    let _ = fix_write_head(
        &cas_gc,
        &HeadSlot::Stdlib,
        cur_rid,
        None,
        kid,
        TargetConeId::empty(),
        "seeded curated stdlib",
    );

    let gc_err = cas_gc
        .gc(false)
        .expect_err("gc() MUST fail closed when orphaned legacy StdlibAdmission receipt exists");
    assert!(
        matches!(gc_err, CasError::RecoveryRequired { ref orphan_receipts, .. } if orphan_receipts.contains(&gc_leg_rid)),
        "expected RecoveryRequired containing legacy receipt, got: {gc_err:?}"
    );
    // Legacy objects and receipt MUST remain untouched!
    assert!(cas_gc.object_path(gc_leg_md).is_file());
    assert!(cas_gc.receipt_path(gc_leg_rid).is_file());

    let _ = fs::remove_dir_all(&tmp);
    let _ = fs::remove_dir_all(&tmp_gc);
}
