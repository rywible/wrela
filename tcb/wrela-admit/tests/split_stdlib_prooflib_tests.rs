//! Tier 0A integration & adversarial tests for split `SpecStdlibManifest`
//! (`.cas/heads/stdlib`) vs `ProoflibManifest` (`.cas/heads/prooflib`), official `std.*`
//! namespace policy, transitive import closure resolution, and tamper detection.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::cas::*;
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::core_kernel_identity_digest;
use wrela_admit::sha256::sha256;

static SPLIT_SEQ: AtomicU64 = AtomicU64::new(0);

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
    let seq = SPLIT_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_split_admit_test_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn spec_stdlib_official_namespace_user_packages_cycles_tamper_and_timing() {
    let root = repo_root();
    let tmp = fresh_dir("spec_stdlib_policy");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    let official_key = b"wrela-official-test-signing-key-secret-material";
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
    let names: Vec<&str> = cold
        .packages
        .iter()
        .map(|p| p.entry.package_name.as_str())
        .collect();
    assert_eq!(names, vec!["std", "std.physics", "std.postgres"]);
    assert_eq!(cold.closure_semantic_digest, warm.closure_semantic_digest);
    eprintln!(
        "[stdlib timing] transitive spec closure (3 pkgs): cold={}us (internal={}us), warm={}us (internal={}us)",
        cold_us, cold.elapsed_us, warm_us, warm.elapsed_us
    );

    // 5. Unverified/missing import MUST fail closed!
    assert!(matches!(
        cas.resolve_spec_stdlib_import_closure(&["std.nonexistent"], Some(kid)),
        Err(CasError::NotFound { .. })
    ));

    // 6. User-published non-official package depending on `std` allowed WITHOUT official key!
    let user_src = tmp.join("acme_ledger.wrela");
    fs::write(
        &user_src,
        "# user comment\nvocab AcmeLedger {\n  label \"initial label\"\n  def fee(x : U64) -> U64 = x + 1\n}\n",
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

    let after_user = cas
        .resolve_spec_stdlib_import_closure(&["std.physics", "std.postgres"], Some(kid))
        .unwrap();
    assert_eq!(
        after_user.closure_semantic_digest, cold.closure_semantic_digest,
        "unrelated package edit must never change closure_semantic_digest"
    );

    let acme_before = cas
        .resolve_spec_stdlib_import_closure(&["acme.ledger"], Some(kid))
        .unwrap();
    let user_src_reformatted = tmp.join("acme_ledger_reformatted.wrela");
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
            &parent_rd,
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

    cas.check_recovery_invariant().unwrap();
    let _ = fs::remove_dir_all(&tmp);
}
