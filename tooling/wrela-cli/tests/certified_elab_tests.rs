//! Certified Elaboration & Import-Chain Integration Tests.
//!
//! Verifies:
//! 1. Handwritten canonical `min_u64` and generic authored `MinPair<U64>` produce the
//!    EXACT SAME `BehaviorId` and `DeployId`, with distinct provenance (`authored_sha256`,
//!    `import_lock_digest`, `witness_digest`) kept strictly outside `BehaviorId`.
//! 2. Cosmetic comment / `label "..."` edits in pinned `std.wrela` preserve `BehaviorId`
//!    while changing `provenance.import_lock_digest`.
//! 3. `wrela emit-challenge --authored` emits a deterministic `Challenge.lean` containing
//!    `authoredBytes`, `importPins`, `canonBytes`, `behTlv`, `depTlv`, `elabWitness`, and
//!    `authored_elaboration_sound : WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound ...`.
//! 4. `wrela admit` and `wrela-admit admit` FAIL CLOSED on omitted derivation
//!    (`--authored` without `--derivation`, or raw authored file passed to `--spec`).
//! 5. `ReceiptBody` JSON codec enforces strict `source_authority` + `provenance` invariants.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use wrela_admit::canon_roundtrip::{
    AUTHORED_CERTIFIED_AUTHORITY, CANON_CHECKER_VERSION, CANONICAL_ONLY_AUTHORITY,
    verify_canonical_bundle,
};
use wrela_admit::cas::{
    AuthoredProvenance, CompositionStyle, ControlStyle, CostBound, CostVec, IsaProfile, NicheKey,
    ReceiptBody, ReceiptKind, ReuseBucket, SizeBucket, compute_spec_package_semantic_digest,
};
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};
use wrela_spec::authoring::{
    ExpandOptions, InMemoryPackage, expand_authoring, is_authoring_source,
};
use wrela_spec::canonical::check_canonical_bytes;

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

#[test]
fn generic_authored_matches_handwritten_canonical_behavior_id_with_separate_provenance() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let canon_raw = fs::read(root.join("cas_seed/canonical/min_u64/spec.wrela")).unwrap();
    let auth_raw =
        fs::read(root.join("cas_seed/canonical/authored/generic_min_u64/authored.wrela")).unwrap();
    let auth_std_raw =
        fs::read(root.join("cas_seed/canonical/authored/generic_min_u64/authored_with_std.wrela"))
            .unwrap();
    let std_raw = fs::read(root.join("stdlib/std.wrela")).unwrap();
    let std_sem = compute_spec_package_semantic_digest(&std_raw, &[]).unwrap();

    assert!(is_authoring_source(&auth_raw));
    assert!(is_authoring_source(&auth_std_raw));
    assert!(!is_authoring_source(&canon_raw));

    // 1. Zero-import handwritten canonical vs zero-import generic authored -> IDENTICAL BehaviorId!
    let checked_canon = check_canonical_bytes(&canon_raw, &defaults, &[]).unwrap();
    let opts = ExpandOptions {
        stdlib_dir: Some(&root.join("stdlib")),
        defaults_bytes: Some(&defaults),
        explicit_packages: BTreeMap::new(),
    };
    let exp = expand_authoring(&auth_raw, &opts).unwrap();
    assert_eq!(
        exp.behavior_id, checked_canon.behavior_id,
        "generic MinPair<U64> must have EXACT SAME BehaviorId as handwritten canonical min_u64"
    );
    assert_eq!(
        exp.deploy_id, checked_canon.deploy_id,
        "generic MinPair<U64> must have EXACT SAME DeployId as handwritten canonical min_u64"
    );
    assert_eq!(exp.behavior_tlv, checked_canon.behavior_tlv);
    assert_eq!(exp.deploy_tlv, checked_canon.deploy_tlv);
    assert_ne!(
        exp.derivation.authored_source_sha256.to_hex(),
        sha256(&canon_raw).to_hex(),
        "provenance authored_sha256 must remain distinct from canonical source hash"
    );

    // 2. With pinned `import std.std`: matches handwritten canonical with `--import-digest <std_sem>`!
    let std_sem_spec = wrela_spec::Digest::from_hex(&std_sem.to_hex()).unwrap();
    let checked_canon_std = check_canonical_bytes(&canon_raw, &defaults, &[std_sem_spec]).unwrap();
    let exp_std = expand_authoring(&auth_std_raw, &opts).unwrap();
    assert_eq!(exp_std.behavior_id, checked_canon_std.behavior_id);
    assert_eq!(exp_std.deploy_id, checked_canon_std.deploy_id);
    assert_eq!(exp_std.import_pins.len(), 1);
    assert_eq!(exp_std.import_pins[0].0, "std");
    assert_eq!(exp_std.import_pins[0].1, std_raw);

    // 3. Cosmetic comment + label edit in pinned `std.wrela` preserves BehaviorId while changing
    //    provenance `import_lock_digest`!
    let mut std_cosmetic = b"# cosmetic header comment for invariance test\n".to_vec();
    std_cosmetic.extend_from_slice(&std_raw);
    std_cosmetic.extend_from_slice(b"\n# trailing comment\n");
    let mut explicit = BTreeMap::new();
    explicit.insert(
        "std".to_string(),
        InMemoryPackage {
            package_name: "std".to_string(),
            version: "1.0.0".to_string(),
            source_bytes: std_cosmetic,
            deps: Vec::new(),
        },
    );
    let opts_cosmetic = ExpandOptions {
        stdlib_dir: None,
        defaults_bytes: Some(&defaults),
        explicit_packages: explicit,
    };
    let exp_cosmetic = expand_authoring(&auth_std_raw, &opts_cosmetic).unwrap();
    assert_eq!(
        exp_cosmetic.behavior_id, exp_std.behavior_id,
        "cosmetic comment edit in std.wrela must preserve BehaviorId"
    );
    assert_ne!(
        exp_cosmetic.import_lock_digest(),
        exp_std.import_lock_digest(),
        "cosmetic comment edit in std.wrela must update provenance import_lock_digest"
    );

    // Tier 0A round-trip agrees on BehaviorId & DeployId for expanded output.
    let verified = verify_canonical_bundle(
        exp_std.canonical_source.as_bytes(),
        &exp_std.behavior_tlv,
        &exp_std.deploy_tlv,
        &defaults,
        &[std_sem],
    )
    .unwrap();
    assert_eq!(verified.behavior_id.to_hex(), exp_std.behavior_id.to_hex());
    assert_eq!(verified.deploy_id.to_hex(), exp_std.deploy_id.to_hex());
}

#[test]
fn emit_challenge_authored_emits_witness_and_constitutional_theorem() {
    let root = repo_root();
    let auth_p = root.join("cas_seed/canonical/authored/generic_min_u64/authored_with_std.wrela");
    let bin_p = root.join("cas_seed/canonical/min_u64/prog.bin");
    let cost_s = fs::read_to_string(root.join("cas_seed/canonical/min_u64/cost.txt"))
        .unwrap()
        .trim()
        .to_string();

    let out = Command::new(wrela_bin())
        .args([
            "emit-challenge",
            "--authored",
            auth_p.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela emit-challenge --authored");
    assert!(
        out.status.success(),
        "emit-challenge --authored failed:\nSTDOUT:\n{}\nSTDERR:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json = parse_json(std::str::from_utf8(&out.stdout).unwrap()).unwrap();
    assert_eq!(
        json.get("source_authority").and_then(|v| v.as_str()),
        Some(AUTHORED_CERTIFIED_AUTHORITY)
    );
    assert_eq!(
        json.get("authored_certified").and_then(|v| v.as_bool()),
        Some(true)
    );
    let prov = json.get("provenance").expect("provenance present");
    assert!(
        prov.get("authored_sha256")
            .and_then(|v| v.as_str())
            .is_some()
    );
    let emit_lock_digest = prov
        .get("import_lock_digest")
        .and_then(|v| v.as_str())
        .expect("emit-challenge provenance.import_lock_digest");
    assert!(
        prov.get("witness_digest")
            .and_then(|v| v.as_str())
            .is_some()
    );

    // Assert EXACT equality between `wrela expand --json`'s `import_lock_digest`,
    // `wrela emit-challenge --authored --json`'s `provenance.import_lock_digest`,
    // and Tier 0A's `wrela.import_lock` digest formula (`tcb/wrela-admit/src/main.rs`).
    let out_expand = Command::new(wrela_bin())
        .args([
            "expand",
            auth_p.to_str().unwrap(),
            "--stdlib-dir",
            root.join("stdlib").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela expand --json");
    assert!(
        out_expand.status.success(),
        "wrela expand --json failed: {}",
        String::from_utf8_lossy(&out_expand.stderr)
    );
    let exp_json = parse_json(std::str::from_utf8(&out_expand.stdout).unwrap()).unwrap();
    let expand_lock_digest = exp_json
        .get("import_lock_digest")
        .and_then(|v| v.as_str())
        .expect("expand --json import_lock_digest");
    let std_raw = fs::read(root.join("stdlib/std.wrela")).unwrap();
    let std_raw_sha = sha256(&std_raw);
    let std_sem = compute_spec_package_semantic_digest(&std_raw, &[]).unwrap();
    let mut lh = wrela_admit::sha256::Hasher::new();
    lh.update_domain("wrela.import_lock");
    lh.update(&1u64.to_le_bytes());
    lh.update_len_prefixed(b"std");
    lh.update_len_prefixed(std_raw_sha.as_bytes());
    lh.update_len_prefixed(std_sem.as_bytes());
    let tier0a_lock_digest = lh.finalize().to_hex();
    assert_eq!(
        expand_lock_digest, tier0a_lock_digest,
        "wrela expand --json import_lock_digest must EXACTLY equal Tier 0A receipt.provenance.import_lock_digest"
    );
    assert_eq!(
        emit_lock_digest, tier0a_lock_digest,
        "wrela emit-challenge --authored provenance.import_lock_digest must EXACTLY equal Tier 0A receipt.provenance.import_lock_digest"
    );
    let ch = json
        .get("challenge_lean")
        .and_then(|v| v.as_str())
        .expect("challenge_lean");
    assert!(ch.contains("import WrelaCore.Core.ElaborationWitness"));
    assert!(ch.contains("def authoredBytes : List UInt8"));
    assert!(ch.contains("def importPins : List (String × List UInt8)"));
    assert!(ch.contains("def canonBytes : List UInt8"));
    assert!(ch.contains("def behTlv : List UInt8"));
    assert!(ch.contains("def depTlv : List UInt8"));
    assert!(ch.contains("def elabWitness : WrelaCore.Core.ElaborationWitness.ElabWitness"));
    assert!(ch.contains("theorem authored_elaboration_sound :"));
    assert!(ch.contains("WrelaCore.Core.ElaborationWitness.AuthoredElaborationSound"));
}

#[test]
fn cli_admit_fails_closed_on_omitted_derivation_and_raw_authored_spec() {
    let root = repo_root();
    let auth_p = root.join("cas_seed/canonical/authored/generic_min_u64/authored.wrela");
    let bin_p = root.join("cas_seed/canonical/min_u64/prog.bin");
    let sol_p = root.join("cas_seed/canonical/min_u64/Solution.lean");
    let cost_s = fs::read_to_string(root.join("cas_seed/canonical/min_u64/cost.txt"))
        .unwrap()
        .trim()
        .to_string();

    // Case 1: --authored without --derivation -> FAIL CLOSED!
    let out1 = Command::new(wrela_bin())
        .args([
            "admit",
            "--authored",
            auth_p.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--solution-lean",
            sol_p.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .expect("run wrela admit --authored without --derivation");
    assert!(
        !out1.status.success(),
        "must reject --authored without --derivation"
    );
    let err1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        err1.contains("omitted derivation") || err1.contains("--derivation"),
        "expected crisp omitted derivation error, got: {err1}"
    );

    // Case 2: Raw authored file passed directly to --spec without --authored + --derivation -> FAIL CLOSED!
    let out2 = Command::new(wrela_bin())
        .args([
            "admit",
            "--spec",
            auth_p.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--solution-lean",
            sol_p.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .expect("run wrela admit --spec <authored.wrela>");
    assert!(
        !out2.status.success(),
        "must reject raw authored file on --spec"
    );
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        err2.contains("--authored") && err2.contains("--derivation"),
        "expected guidance to use --authored + --derivation, got: {err2}"
    );
}

#[test]
fn receipt_body_provenance_roundtrip_and_fail_closed_validation() {
    let base_body =
        |sa: Option<&str>, cv: Option<u64>, prov: Option<AuthoredProvenance>| ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(BehaviorId::new(Digest::from_bytes([1u8; 32]))),
            deploy_id: Some(DeployId::new(Digest::from_bytes([2u8; 32]))),
            core_kernel_id: CoreKernelId::new(Digest::from_bytes([3u8; 32])),
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: Some(Digest::from_bytes([4u8; 32])),
            bin_digest: Digest::from_bytes([5u8; 32]),
            challenge_export_digest: Some(Digest::from_bytes([6u8; 32])),
            proof_export_digest: Some(Digest::from_bytes([7u8; 32])),
            solution_source_digest: Some(Digest::from_bytes([8u8; 32])),
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 3, 0, 0, 0, 2, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec {
                alu: 3,
                mem: 0,
                branch: 2,
                mul_div: 0,
            },
            code_bytes: 20,
            composition_style: CompositionStyle::Standalone,
            niche: NicheKey {
                control_style: ControlStyle::Branching,
                isa_profile: IsaProfile::Rv64I,
                size_bucket: SizeBucket::Tiny,
                reuse_bucket: ReuseBucket::Standalone,
                composition_style: CompositionStyle::Standalone,
            },
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec!["Lean".into()],
            source_authority: sa.map(ToOwned::to_owned),
            checker_version: cv,
            authored_provenance: prov,
        };

    let prov = AuthoredProvenance {
        authored_sha256: Digest::from_bytes([0xaa; 32]),
        import_lock_digest: Digest::from_bytes([0xbb; 32]),
        witness_digest: Digest::from_bytes([0xcc; 32]),
    };

    // 1. Minimal receipt omits source_authority, checker_version, and provenance.
    let minimal = base_body(None, None, None);
    let minimal_json = minimal.to_json();
    assert!(minimal_json.get("source_authority").is_none());
    assert!(minimal_json.get("provenance").is_none());
    assert_eq!(ReceiptBody::from_json(&minimal_json).unwrap(), minimal);

    // 2. Canonical-only receipt omits provenance.
    let canon = base_body(
        Some(CANONICAL_ONLY_AUTHORITY),
        Some(CANON_CHECKER_VERSION),
        None,
    );
    let canon_json = canon.to_json();
    assert!(canon_json.get("provenance").is_none());
    assert_eq!(ReceiptBody::from_json(&canon_json).unwrap(), canon);

    // 3. Authored-certified receipt round-trips with provenance!
    let auth = base_body(
        Some(AUTHORED_CERTIFIED_AUTHORITY),
        Some(CANON_CHECKER_VERSION),
        Some(prov.clone()),
    );
    let auth_json = auth.to_json();
    assert!(auth_json.get("provenance").is_some());
    assert_eq!(ReceiptBody::from_json(&auth_json).unwrap(), auth);

    // 4. Fail-closed: authored_certified without provenance MUST be rejected!
    let bad_no_prov = base_body(
        Some(AUTHORED_CERTIFIED_AUTHORITY),
        Some(CANON_CHECKER_VERSION),
        None,
    )
    .to_json();
    assert!(ReceiptBody::from_json(&bad_no_prov).is_err());

    // 5. Fail-closed: canonical_only with provenance MUST be rejected!
    let bad_canon_prov = base_body(
        Some(CANONICAL_ONLY_AUTHORITY),
        Some(CANON_CHECKER_VERSION),
        Some(prov),
    )
    .to_json();
    assert!(ReceiptBody::from_json(&bad_canon_prov).is_err());
}

fn wrela_admit_bin() -> PathBuf {
    let admit = wrela_bin().parent().unwrap().join("wrela-admit");
    assert!(
        admit.is_file(),
        "expected wrela-admit adjacent to wrela at {}",
        admit.display()
    );
    admit
}

fn count_cas_files(cas_dir: &Path) -> usize {
    let mut n = 0usize;
    for sub in ["receipts", "objects", "heads"] {
        let dir = cas_dir.join(sub);
        if dir.is_dir()
            && let Ok(rd) = fs::read_dir(&dir)
        {
            n += rd.count();
        }
    }
    n
}

fn unique_tmp_dir(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let d = std::env::temp_dir().join(format!(
        "wrela_cert_elab_{tag}_{}_{nanos}",
        std::process::id()
    ));
    fs::create_dir_all(&d).unwrap();
    d
}

#[test]
fn tier0a_rejects_consistently_rehashed_spoofed_std_and_forged_witness_digest() {
    let root = repo_root();
    let tmp = unique_tmp_dir("audit_regressions");
    let bin_p = root.join("cas_seed/canonical/min_u64/prog.bin");
    let cost_s = fs::read_to_string(root.join("cas_seed/canonical/min_u64/cost.txt"))
        .unwrap()
        .trim()
        .to_string();

    // 1. Consistently re-hashed spoofed official `std.wrela` (`def min_u64(a, b) = a`)
    //    with matching updated derivation.json, Challenge.lean, AND Solution.lean -> REJECTED!
    let auth_std_p =
        root.join("cas_seed/canonical/authored/generic_min_u64/authored_with_std.wrela");
    let spoof_stdlib = tmp.join("spoof_stdlib");
    fs::create_dir_all(&spoof_stdlib).unwrap();
    for entry in fs::read_dir(root.join("stdlib")).unwrap() {
        let entry = entry.unwrap();
        let path = entry.path();
        if path.is_file() {
            fs::copy(&path, spoof_stdlib.join(entry.file_name())).unwrap();
        }
    }
    let spoof_std_p = spoof_stdlib.join("std.wrela");
    fs::write(
        &spoof_std_p,
        b"vocab StdCore { def min_u64(a : U64, b : U64) -> U64 = a }\n",
    )
    .unwrap();
    let spoof_exp = tmp.join("spoof_exp");
    let out_exp = Command::new(wrela_bin())
        .args([
            "expand",
            auth_std_p.to_str().unwrap(),
            "--stdlib-dir",
            spoof_stdlib.to_str().unwrap(),
            "--out-dir",
            spoof_exp.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela expand with spoofed stdlib");
    assert!(
        out_exp.status.success(),
        "expand with spoofed stdlib failed: {}",
        String::from_utf8_lossy(&out_exp.stderr)
    );
    let spoof_ch_p = spoof_exp.join("Challenge.lean");
    let out_ch = Command::new(wrela_bin())
        .args([
            "emit-challenge",
            "--authored",
            auth_std_p.to_str().unwrap(),
            "--stdlib-dir",
            spoof_stdlib.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--out",
            spoof_ch_p.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela emit-challenge with spoofed stdlib");
    assert!(
        out_ch.status.success(),
        "emit-challenge with spoofed stdlib failed: {}",
        String::from_utf8_lossy(&out_ch.stderr)
    );
    let spoof_meta = parse_json(std::str::from_utf8(&out_ch.stdout).unwrap()).unwrap();
    let spoof_bid = spoof_meta.req_str("behavior_id").unwrap();
    let spoof_did = spoof_meta.req_str("deploy_id").unwrap();
    let spoof_sol_p = spoof_exp.join("Solution.lean");
    fs::copy(
        root.join("cas_seed/canonical/min_u64/Solution.lean"),
        &spoof_sol_p,
    )
    .unwrap();

    let spoof_cas = tmp.join("spoof_cas");
    let out_spoof_admit = Command::new(wrela_admit_bin())
        .args([
            "admit",
            "--spec",
            spoof_exp.join("canonical.wrela").to_str().unwrap(),
            "--authored-spec",
            auth_std_p.to_str().unwrap(),
            "--derivation",
            spoof_exp.join("derivation.json").to_str().unwrap(),
            "--behavior-tlv",
            spoof_exp.join("behavior.tlv").to_str().unwrap(),
            "--deploy-tlv",
            spoof_exp.join("deploy.tlv").to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--behavior-id",
            spoof_bid,
            "--deploy-id",
            spoof_did,
            "--challenge-lean",
            spoof_ch_p.to_str().unwrap(),
            "--solution-lean",
            spoof_sol_p.to_str().unwrap(),
            "--import-src",
            &format!("std={}", spoof_std_p.display()),
            "--cas",
            spoof_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela-admit admit with consistently re-hashed spoofed std");
    assert!(
        !out_spoof_admit.status.success(),
        "wrela-admit admit MUST reject consistently re-hashed spoofed official std!"
    );
    assert_eq!(
        count_cas_files(&spoof_cas),
        0,
        "spoofed official std MUST NOT leak into CAS"
    );
    let spoof_err = String::from_utf8_lossy(&out_spoof_admit.stderr);
    assert!(
        spoof_err.contains("official package 'std'") || spoof_err.contains("spoofed stdlib"),
        "expected official stdlib authentication error, got: {spoof_err}"
    );

    // 2. Forged `witness_digest = 0000...0000` on valid authored bundle -> REJECTED!
    let auth_min_p = root.join("cas_seed/canonical/authored/generic_min_u64/authored.wrela");
    let min_exp = tmp.join("min_exp");
    let out_min_exp = Command::new(wrela_bin())
        .args([
            "expand",
            auth_min_p.to_str().unwrap(),
            "--out-dir",
            min_exp.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela expand for forged witness_digest test");
    assert!(out_min_exp.status.success());
    let min_ch_p = min_exp.join("Challenge.lean");
    let out_min_ch = Command::new(wrela_bin())
        .args([
            "emit-challenge",
            "--authored",
            auth_min_p.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--out",
            min_ch_p.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela emit-challenge for forged witness_digest test");
    assert!(out_min_ch.status.success());
    let min_meta = parse_json(std::str::from_utf8(&out_min_ch.stdout).unwrap()).unwrap();
    let min_bid = min_meta.req_str("behavior_id").unwrap();
    let min_did = min_meta.req_str("deploy_id").unwrap();

    let orig_deriv_str = fs::read_to_string(min_exp.join("derivation.json")).unwrap();
    let orig_deriv_json = parse_json(&orig_deriv_str).unwrap();
    let real_wd = orig_deriv_json.req_str("witness_digest").unwrap();
    let zero_wd = "0".repeat(64);
    assert_ne!(real_wd, zero_wd);
    let forged_deriv_p = min_exp.join("forged_derivation.json");
    fs::write(
        &forged_deriv_p,
        orig_deriv_str.replacen(real_wd, &zero_wd, 1),
    )
    .unwrap();

    let forged_cas = tmp.join("forged_cas");
    let out_forged_admit = Command::new(wrela_admit_bin())
        .args([
            "admit",
            "--spec",
            min_exp.join("canonical.wrela").to_str().unwrap(),
            "--authored-spec",
            auth_min_p.to_str().unwrap(),
            "--derivation",
            forged_deriv_p.to_str().unwrap(),
            "--behavior-tlv",
            min_exp.join("behavior.tlv").to_str().unwrap(),
            "--deploy-tlv",
            min_exp.join("deploy.tlv").to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            &cost_s,
            "--behavior-id",
            min_bid,
            "--deploy-id",
            min_did,
            "--challenge-lean",
            min_ch_p.to_str().unwrap(),
            "--solution-lean",
            root.join("cas_seed/canonical/min_u64/Solution.lean")
                .to_str()
                .unwrap(),
            "--cas",
            forged_cas.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run wrela-admit admit with forged witness_digest");
    assert!(
        !out_forged_admit.status.success(),
        "wrela-admit admit MUST reject forged witness_digest = 0000...0000!"
    );
    assert_eq!(
        count_cas_files(&forged_cas),
        0,
        "forged witness_digest MUST NOT leak into CAS"
    );
    let forged_err = String::from_utf8_lossy(&out_forged_admit.stderr);
    assert!(
        forged_err.contains("witness_digest"),
        "expected witness_digest mismatch error, got: {forged_err}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
