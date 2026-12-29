//! End-to-end integration and adversarial tests for Wave 1 `PX-13B`:
//! Canonical v4 `wrela-spec` emitter, `wrela` CLI integration, and Tier 0A
//! `wrela-admit admit-v4` strict boundary enforcement.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::canon_v4_roundtrip::{
    CANON_V4_CHECKER_VERSION, CANON_V4_TLV_VERSION, decode_beh_v4_tlv, decode_dep_v4_tlv,
    verify_canonical_v4_bundle,
};
use wrela_admit::json::parse_json;
use wrela_spec::CostBound;
use wrela_spec::canonical_v4::{
    CANONICAL_ONLY_AUTHORITY, SPEC_VERSION_CANONICAL_V4, check_canonical_v4_bytes,
    is_canonical_v4_source,
};

static V4_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = V4_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("wrela_px13b_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn wrela_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela"))
}

fn wrela_admit_bin() -> PathBuf {
    let cli_bin = wrela_bin();
    let admit = cli_bin.parent().unwrap().join("wrela-admit");
    assert!(
        admit.is_file(),
        "expected wrela-admit adjacent to wrela at {}",
        admit.display()
    );
    admit
}

fn defaults_bytes(root: &Path) -> Vec<u8> {
    fs::read(root.join("wrela/defaults.wrela")).unwrap()
}

fn fixture_dir(root: &Path, name: &str) -> PathBuf {
    root.join("cas_seed/canonical_v4").join(name)
}

fn read_words_u32(path: &Path) -> Vec<u32> {
    let bytes = fs::read(path).unwrap();
    let (chunks, rem) = bytes.as_chunks::<4>();
    assert!(rem.is_empty());
    chunks.iter().map(|c| u32::from_le_bytes(*c)).collect()
}

#[allow(clippy::too_many_arguments)]
fn run_admit_v4(
    root: &Path,
    spec: &Path,
    beh_tlv: &Path,
    dep_tlv: &Path,
    behavior_id: &str,
    deploy_id: &str,
    min_n: u64,
    rep_n: u64,
    bin: &Path,
    cost: &str,
    challenge: &Path,
    solution: &Path,
    cas: &Path,
    extra_args: &[&str],
) -> Output {
    let min_s = min_n.to_string();
    let rep_s = rep_n.to_string();
    let mut cmd = Command::new(wrela_admit_bin());
    cmd.args([
        "admit-v4",
        "--root",
        root.to_str().unwrap(),
        "--spec",
        spec.to_str().unwrap(),
        "--behavior-tlv",
        beh_tlv.to_str().unwrap(),
        "--deploy-tlv",
        dep_tlv.to_str().unwrap(),
        "--behavior-id",
        behavior_id,
        "--deploy-id",
        deploy_id,
        "--min-n",
        &min_s,
        "--rep-n",
        &rep_s,
        "--bin",
        bin.to_str().unwrap(),
        "--cost",
        cost,
        "--challenge-lean",
        challenge.to_str().unwrap(),
        "--solution-lean",
        solution.to_str().unwrap(),
        "--cas",
        cas.to_str().unwrap(),
        "--json",
    ]);
    cmd.args(extra_args);
    cmd.output().unwrap()
}

fn assert_rejected_with(out: &Output, label: &str, expected_substrings: &[&str]) {
    assert!(
        !out.status.success(),
        "{label}: expected rejection, but command succeeded"
    );
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        !combined.contains("missing required option"),
        "{label}: rejected for missing CLI option instead of real gate! Output:\n{combined}"
    );
    assert!(
        expected_substrings.iter().any(|s| combined.contains(s)),
        "{label}: expected one of {expected_substrings:?} in rejection message, got:\n{combined}"
    );
}

fn write_u64_at(buf: &mut [u8], offset: usize, val: u64) {
    buf[offset..offset + 8].copy_from_slice(&val.to_le_bytes());
}

#[test]
fn tlv_and_id_byte_parity_between_spec_and_admit() {
    let root = repo_root();
    let defs = defaults_bytes(&root);

    for name in ["v4_min_u64", "v4_counter", "v4_add1_codec"] {
        let dir = fixture_dir(&root, name);
        let src = fs::read(dir.join("spec.wrela")).unwrap();
        assert!(
            is_canonical_v4_source(&src),
            "{name} must detect as canonical_v4"
        );

        let checked = check_canonical_v4_bytes(&src, &defs, &[]).unwrap();
        assert_eq!(checked.tlv_version, CANON_V4_TLV_VERSION);
        assert_eq!(checked.checker_version, CANON_V4_CHECKER_VERSION);
        assert_eq!(checked.source_authority, CANONICAL_ONLY_AUTHORITY);
        assert_eq!(checked.spec_version, SPEC_VERSION_CANONICAL_V4);

        let verified = verify_canonical_v4_bundle(
            &src,
            &checked.behavior_tlv,
            &checked.deploy_tlv,
            &defs,
            &[],
        )
        .unwrap_or_else(|e| panic!("Tier 0A roundtrip rejected Tier 2A TLV for {name}: {e}"));

        assert_eq!(
            checked.behavior_id.to_hex(),
            verified.behavior_id.to_hex(),
            "BehaviorId mismatch for {name}"
        );
        assert_eq!(
            checked.deploy_id.to_hex(),
            verified.deploy_id.to_hex(),
            "DeployId mismatch for {name}"
        );
        assert_eq!(verified.source_authority, "canonical_only");
        assert_eq!(
            (checked.min_n, checked.max_n),
            verified.behavior.required_size_range(),
            "size_range mismatch between Tier 2A and Tier 0A for {name}"
        );

        let _beh = decode_beh_v4_tlv(&checked.behavior_tlv).unwrap();
        let _dep = decode_dep_v4_tlv(&checked.deploy_tlv).unwrap();
    }

    // Verify multi-Seq pure size range uses max (NOT sum) and matches Tier 0A required_size_range.
    let seq_src = br#"canonical_v4
pure v4_two_seq(a : Seq<U64>[10..20], b : Seq<U64>[10..20]) -> U64 {
  dom true;
  accept iff true;
  ensure (result == 0);
  tie any;
}
deploy {
  checker_version 1;
  target rv64im;
  budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;
  max_effects <= 0;
  max_mem_bytes <= 4096;
  memory_mode private_v1;
}
"#;
    let seq_checked = check_canonical_v4_bytes(seq_src, &defs, &[]).unwrap();
    let seq_verified = verify_canonical_v4_bundle(
        seq_src,
        &seq_checked.behavior_tlv,
        &seq_checked.deploy_tlv,
        &defs,
        &[],
    )
    .unwrap();
    assert_eq!(seq_checked.bundle.behavior.size_range(), (10, 20));
    assert_eq!((seq_checked.min_n, seq_checked.max_n), (10, 20));
    assert_eq!(seq_verified.behavior.required_size_range(), (10, 20));

    // Also verify `compose` canonical_v4 spec TLV & ID parity between Tier 2A and Tier 0A.
    let compose_src = br#"canonical_v4
compose v4_pair {
  child a : "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
  child b : "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
  route a.ticked -> b.inc;
  invariant true;
}
deploy {
  checker_version 1;
  target rv64im;
  budget steps <= 0/1*n + 0*log2(n) + 0*n^2 + 64;
  max_effects <= 1;
  max_mem_bytes <= 4096;
  memory_mode private_v1;
}
"#;
    let checked = check_canonical_v4_bytes(compose_src, &defs, &[]).unwrap();
    let verified = verify_canonical_v4_bundle(
        compose_src,
        &checked.behavior_tlv,
        &checked.deploy_tlv,
        &defs,
        &[],
    )
    .unwrap();
    assert_eq!(checked.behavior_id.to_hex(), verified.behavior_id.to_hex());
    assert_eq!(checked.deploy_id.to_hex(), verified.deploy_id.to_hex());
}

#[test]
fn formatting_and_comment_invariance_and_edit_sensitivity() {
    let root = repo_root();
    let defs = defaults_bytes(&root);
    let base_src = fs::read_to_string(fixture_dir(&root, "v4_counter/spec.wrela")).unwrap();
    let base = check_canonical_v4_bytes(base_src.as_bytes(), &defs, &[]).unwrap();

    // 1. Formatting & `#` / `//` comment invariance -> identical BehaviorId & DeployId.
    let decorated = format!(
        "# leading hash comment\n// leading slash comment\n{}\n# trailing hash comment\n// trailing slash\n",
        base_src.replace("  ", "    ").replace(
            "{\n",
            "{\n  # inline hash comment\n  // inline slash comment\n"
        )
    );
    let dec_checked = check_canonical_v4_bytes(decorated.as_bytes(), &defs, &[]).unwrap();
    assert_eq!(
        base.behavior_id.to_hex(),
        dec_checked.behavior_id.to_hex(),
        "formatting & comments must preserve BehaviorId"
    );
    assert_eq!(
        base.deploy_id.to_hex(),
        dec_checked.deploy_id.to_hex(),
        "formatting & comments must preserve DeployId"
    );
    assert_eq!(base.behavior_tlv, dec_checked.behavior_tlv);
    assert_eq!(base.deploy_tlv, dec_checked.deploy_tlv);

    // 2. Deploy-only edit -> BehaviorId UNCHANGED, DeployId CHANGED.
    let deploy_edited = base_src.replace("max_mem_bytes <= 4096;", "max_mem_bytes <= 8192;");
    assert_ne!(base_src, deploy_edited);
    let dep_checked = check_canonical_v4_bytes(deploy_edited.as_bytes(), &defs, &[]).unwrap();
    assert_eq!(
        base.behavior_id.to_hex(),
        dep_checked.behavior_id.to_hex(),
        "deploy-only edit must keep BehaviorId unchanged"
    );
    assert_ne!(
        base.deploy_id.to_hex(),
        dep_checked.deploy_id.to_hex(),
        "deploy-only edit must change DeployId"
    );

    // 3. Logical edit -> changes BOTH BehaviorId AND DeployId.
    let logic_edited = base_src.replace("delta <= 1000", "delta <= 999");
    assert_ne!(base_src, logic_edited);
    let log_checked = check_canonical_v4_bytes(logic_edited.as_bytes(), &defs, &[]).unwrap();
    assert_ne!(
        base.behavior_id.to_hex(),
        log_checked.behavior_id.to_hex(),
        "logical edit must change BehaviorId"
    );
    assert_ne!(
        base.deploy_id.to_hex(),
        log_checked.deploy_id.to_hex(),
        "logical edit must change DeployId"
    );
}

#[test]
fn cli_check_spec_and_emit_challenge_canonical_v4_metadata() {
    let root = repo_root();
    let dir = fixture_dir(&root, "v4_min_u64");
    let tmp = fresh_temp_dir("cli_meta");

    // 1. `wrela check-spec --json`
    let out = Command::new(wrela_bin())
        .args([
            "check-spec",
            "--spec",
            dir.join("spec.wrela").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "check-spec failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert!(
        !stdout.contains("authored_certified"),
        "PX-13B must never claim authored_certified"
    );
    let json = parse_json(&stdout).unwrap();
    assert_eq!(
        json.get("spec_version").and_then(|v| v.as_str()),
        Some("canonical_v4")
    );
    assert_eq!(
        json.get("source_authority").and_then(|v| v.as_str()),
        Some("canonical_only")
    );
    assert_eq!(
        json.get("checker_version").and_then(|v| v.as_u64()),
        Some(1)
    );
    assert_eq!(json.get("tlv_version").and_then(|v| v.as_u64()), Some(4));

    // 2. `wrela check-spec` (text output)
    let out_txt = Command::new(wrela_bin())
        .args([
            "check-spec",
            "--spec",
            dir.join("spec.wrela").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out_txt.status.success());
    let txt = String::from_utf8(out_txt.stdout).unwrap();
    assert!(txt.contains("canonical_v4"));
    assert!(txt.contains("canonical_only"));
    assert!(!txt.contains("authored_certified"));

    // 3. `wrela emit-challenge --json` + TLV outputs
    let challenge_out = tmp.join("Challenge.lean");
    let beh_out = tmp.join("beh.tlv");
    let dep_out = tmp.join("dep.tlv");
    let cost_str = fs::read_to_string(dir.join("cost.txt")).unwrap();
    let out_ch = Command::new(wrela_bin())
        .args([
            "emit-challenge",
            "--spec",
            dir.join("spec.wrela").to_str().unwrap(),
            "--bin",
            dir.join("prog.bin").to_str().unwrap(),
            "--cost",
            cost_str.trim(),
            "--out",
            challenge_out.to_str().unwrap(),
            "--behavior-tlv-out",
            beh_out.to_str().unwrap(),
            "--deploy-tlv-out",
            dep_out.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        out_ch.status.success(),
        "emit-challenge failed: {}",
        String::from_utf8_lossy(&out_ch.stderr)
    );
    let ch_json = parse_json(&String::from_utf8(out_ch.stdout).unwrap()).unwrap();
    assert_eq!(
        ch_json.get("spec_version").and_then(|v| v.as_str()),
        Some("canonical_v4")
    );
    assert_eq!(
        ch_json.get("source_authority").and_then(|v| v.as_str()),
        Some("canonical_only")
    );
    assert_eq!(
        ch_json.get("checker_version").and_then(|v| v.as_u64()),
        Some(1)
    );
    let lean_src = fs::read_to_string(&challenge_out).unwrap();
    assert!(lean_src.contains("import WrelaCore.Core.CanonicalV4"));
    assert!(lean_src.contains("theorem candidate_total_correct"));
    assert!(lean_src.contains("theorem candidate_budget_ok"));
    assert!(lean_src.contains("theorem spec_non_vacuous"));
    assert!(fs::read(&beh_out).unwrap().starts_with(b"WRL4BEH\0"));
    assert!(fs::read(&dep_out).unwrap().starts_with(b"WRL4DEP\0"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn admit_v4_rejects_mismatched_tlvs_versions_defaults_and_tampered_challenge() {
    let root = repo_root();
    let defs = defaults_bytes(&root);
    let tmp = fresh_temp_dir("neg");
    let cas = tmp.join("cas");

    let dir = fixture_dir(&root, "v4_counter");
    let spec_path = dir.join("spec.wrela");
    let bin_path = dir.join("prog.bin");
    let cost_str = fs::read_to_string(dir.join("cost.txt")).unwrap();
    let cost_trimmed = cost_str.trim();
    let cost = CostBound::parse(cost_trimmed).unwrap();
    let sol_path = dir.join("Solution.lean");

    let src = fs::read(&spec_path).unwrap();
    let checked = check_canonical_v4_bytes(&src, &defs, &[]).unwrap();
    let words = read_words_u32(&bin_path);
    let challenge_src = checked
        .emit_challenge_lean(&words, &cost, checked.min_n, checked.max_n)
        .unwrap();

    let beh_ok = tmp.join("beh_ok.tlv");
    let dep_ok = tmp.join("dep_ok.tlv");
    let ch_ok = tmp.join("Challenge.lean");
    fs::write(&beh_ok, &checked.behavior_tlv).unwrap();
    fs::write(&dep_ok, &checked.deploy_tlv).unwrap();
    fs::write(&ch_ok, &challenge_src).unwrap();
    let bid_hex = checked.behavior_id.to_hex();
    let did_hex = checked.deploy_id.to_hex();

    // Negative 1: Mismatched source vs behavior TLV (swap in v4_min_u64 behavior TLV).
    let min_src = fs::read(fixture_dir(&root, "v4_min_u64/spec.wrela")).unwrap();
    let min_checked = check_canonical_v4_bytes(&min_src, &defs, &[]).unwrap();
    let beh_bad = tmp.join("beh_mismatch.tlv");
    fs::write(&beh_bad, &min_checked.behavior_tlv).unwrap();
    let out1 = run_admit_v4(
        &root,
        &spec_path,
        &beh_bad,
        &dep_ok,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bin_path,
        cost_trimmed,
        &ch_ok,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(
        &out1,
        "neg-1 mismatched behavior TLV",
        &["round-trip token mismatch"],
    );

    // Negative 2: Mismatched deploy TLV (dropped extra constraint `constraint audit_tier = "v4";`).
    let dropped_deploy_src = String::from_utf8(src.clone())
        .unwrap()
        .replace("  constraint audit_tier = \"v4\";\n", "");
    assert_ne!(dropped_deploy_src.as_bytes(), src.as_slice());
    let dropped_checked =
        check_canonical_v4_bytes(dropped_deploy_src.as_bytes(), &defs, &[]).unwrap();
    let dep_dropped = tmp.join("dep_dropped.tlv");
    fs::write(&dep_dropped, &dropped_checked.deploy_tlv).unwrap();
    let out2 = run_admit_v4(
        &root,
        &spec_path,
        &beh_ok,
        &dep_dropped,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bin_path,
        cost_trimmed,
        &ch_ok,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(
        &out2,
        "neg-2 dropped deploy constraint TLV",
        &["round-trip token mismatch"],
    );

    // Negative 3a: Wrong checker_version (0 and 2) in behavior & deploy TLVs -> REJECTED.
    for bad_cv in [0u64, 2u64] {
        let mut beh_bad_cv = checked.behavior_tlv.clone();
        write_u64_at(&mut beh_bad_cv, 16, bad_cv);
        let p = tmp.join(format!("beh_cv_{bad_cv}.tlv"));
        fs::write(&p, &beh_bad_cv).unwrap();
        let out = run_admit_v4(
            &root,
            &spec_path,
            &p,
            &dep_ok,
            &bid_hex,
            &did_hex,
            checked.min_n,
            checked.max_n,
            &bin_path,
            cost_trimmed,
            &ch_ok,
            &sol_path,
            &cas,
            &[],
        );
        assert_rejected_with(
            &out,
            &format!("neg-3a beh checker_version={bad_cv}"),
            &["checker_version"],
        );

        let mut dep_bad_cv = checked.deploy_tlv.clone();
        write_u64_at(&mut dep_bad_cv, 16, bad_cv);
        let dp = tmp.join(format!("dep_cv_{bad_cv}.tlv"));
        fs::write(&dp, &dep_bad_cv).unwrap();
        let out_d = run_admit_v4(
            &root,
            &spec_path,
            &beh_ok,
            &dp,
            &bid_hex,
            &did_hex,
            checked.min_n,
            checked.max_n,
            &bin_path,
            cost_trimmed,
            &ch_ok,
            &sol_path,
            &cas,
            &[],
        );
        assert_rejected_with(
            &out_d,
            &format!("neg-3a dep checker_version={bad_cv}"),
            &["checker_version"],
        );
    }

    // Negative 3b: Wrong tlv_version (3) -> REJECTED (zero fallback to v2/v3).
    let mut beh_v3 = checked.behavior_tlv.clone();
    write_u64_at(&mut beh_v3, 8, 3);
    let p_v3 = tmp.join("beh_tlv_v3.tlv");
    fs::write(&p_v3, &beh_v3).unwrap();
    let out_v3 = run_admit_v4(
        &root,
        &spec_path,
        &p_v3,
        &dep_ok,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bin_path,
        cost_trimmed,
        &ch_ok,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(&out_v3, "neg-3b tlv_version=3", &["tlv_version", "version"]);

    // Negative 3c: Legacy v2/v3 spec passed to `admit-v4` -> REJECTED (zero fallback).
    let legacy_spec = root.join("specs/algorithms/search_argmin.wrela");
    let out_leg = run_admit_v4(
        &root,
        &legacy_spec,
        &beh_ok,
        &dep_ok,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bin_path,
        cost_trimmed,
        &ch_ok,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_leg,
        "neg-3c legacy spec to admit-v4",
        &["round-trip", "lex error", "canonical v4"],
    );

    // Negative 3d: Caller `--defaults` override must be rejected on `admit-v4`.
    let out_def = run_admit_v4(
        &root,
        &spec_path,
        &beh_ok,
        &dep_ok,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bin_path,
        cost_trimmed,
        &ch_ok,
        &sol_path,
        &cas,
        &[
            "--defaults",
            root.join("wrela/defaults.wrela").to_str().unwrap(),
        ],
    );
    assert_rejected_with(
        &out_def,
        "neg-3d caller --defaults override",
        &["--defaults", "unknown"],
    );

    // Negative 4: Mismatched RV64 binary bytes vs candidateWords (valid RV64 NOP replacing word 0) -> REJECTED.
    let mut bad_bin_bytes = fs::read(&bin_path).unwrap();
    bad_bin_bytes[0..4].copy_from_slice(&0x0000_0013u32.to_le_bytes());
    let bad_bin_path = tmp.join("bad_prog.bin");
    fs::write(&bad_bin_path, &bad_bin_bytes).unwrap();
    let out_bin = run_admit_v4(
        &root,
        &spec_path,
        &beh_ok,
        &dep_ok,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bad_bin_path,
        cost_trimmed,
        &ch_ok,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_bin,
        "neg-4 mismatched RV64 binary bytes",
        &["candidate_words_exact", "candidateWords"],
    );

    // Negative 5a: Substituted Challenge.lean dropping `WithinBudgetV4Rv64` -> REJECTED preflight.
    let ch_no_budget = tmp.join("Challenge_no_budget.lean");
    let stripped = challenge_src
        .lines()
        .filter(|l| !l.contains("candidate_budget_ok") && !l.contains("WithinBudgetV4Rv64"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(&ch_no_budget, stripped).unwrap();
    let out_nb = run_admit_v4(
        &root,
        &spec_path,
        &beh_ok,
        &dep_ok,
        &bid_hex,
        &did_hex,
        checked.min_n,
        checked.max_n,
        &bin_path,
        cost_trimmed,
        &ch_no_budget,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_nb,
        "neg-5a dropped WithinBudgetV4Rv64",
        &[
            "WithinBudgetV4Rv64",
            "candidate_budget_ok",
            "declaration count",
        ],
    );

    // Negative 6: Narrowed `--min-n 0 --rep-n 0` over-budget exploit (`1000,4,0,6,0,2,0,0`) on v4_counter -> REJECTED!
    let overbudget_cost_str = "1000,4,0,6,0,2,0,0";
    let overbudget_cost = CostBound::parse(overbudget_cost_str).unwrap();
    let overbudget_ch = tmp.join("Challenge_overbudget_0_0.lean");
    let overbudget_ch_src = checked
        .emit_challenge_lean(&words, &overbudget_cost, 0, 0)
        .unwrap();
    fs::write(&overbudget_ch, &overbudget_ch_src).unwrap();
    let out_narrow_cnt = run_admit_v4(
        &root,
        &spec_path,
        &beh_ok,
        &dep_ok,
        &bid_hex,
        &did_hex,
        0,
        0,
        &bin_path,
        overbudget_cost_str,
        &overbudget_ch,
        &sol_path,
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_narrow_cnt,
        "neg-6a over-budget --min-n 0 --rep-n 0 exploit on v4_counter",
        &["does not cover required behavior size range (2..=2)"],
    );

    // Negative 6b: Narrowed `--min-n 0 --rep-n 0` on pure `v4_min_u64` (req=1..=1) and birel `v4_add1_codec` (req=1..=1).
    let min_dir = fixture_dir(&root, "v4_min_u64");
    let min_bin = min_dir.join("prog.bin");
    let min_cost_str = fs::read_to_string(min_dir.join("cost.txt")).unwrap();
    let min_cost = CostBound::parse(min_cost_str.trim()).unwrap();
    let min_beh_p = tmp.join("min_beh.tlv");
    let min_dep_p = tmp.join("min_dep.tlv");
    let min_ch_p = tmp.join("min_ch_0_0.lean");
    fs::write(&min_beh_p, &min_checked.behavior_tlv).unwrap();
    fs::write(&min_dep_p, &min_checked.deploy_tlv).unwrap();
    fs::write(
        &min_ch_p,
        min_checked
            .emit_challenge_lean(&read_words_u32(&min_bin), &min_cost, 0, 0)
            .unwrap(),
    )
    .unwrap();
    let out_narrow_min = run_admit_v4(
        &root,
        &min_dir.join("spec.wrela"),
        &min_beh_p,
        &min_dep_p,
        &min_checked.behavior_id.to_hex(),
        &min_checked.deploy_id.to_hex(),
        0,
        0,
        &min_bin,
        min_cost_str.trim(),
        &min_ch_p,
        &min_dir.join("Solution.lean"),
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_narrow_min,
        "neg-6b narrowed --min-n 0 --rep-n 0 on v4_min_u64",
        &["does not cover required behavior size range (1..=1)"],
    );

    let birel_dir = fixture_dir(&root, "v4_add1_codec");
    let birel_src = fs::read(birel_dir.join("spec.wrela")).unwrap();
    let birel_checked = check_canonical_v4_bytes(&birel_src, &defs, &[]).unwrap();
    let birel_bin = birel_dir.join("prog.bin");
    let birel_cost_str = fs::read_to_string(birel_dir.join("cost.txt")).unwrap();
    let birel_cost = CostBound::parse(birel_cost_str.trim()).unwrap();
    let birel_beh_p = tmp.join("birel_beh.tlv");
    let birel_dep_p = tmp.join("birel_dep.tlv");
    let birel_ch_p = tmp.join("birel_ch_0_0.lean");
    fs::write(&birel_beh_p, &birel_checked.behavior_tlv).unwrap();
    fs::write(&birel_dep_p, &birel_checked.deploy_tlv).unwrap();
    fs::write(
        &birel_ch_p,
        birel_checked
            .emit_challenge_lean(&read_words_u32(&birel_bin), &birel_cost, 0, 0)
            .unwrap(),
    )
    .unwrap();
    let out_narrow_birel = run_admit_v4(
        &root,
        &birel_dir.join("spec.wrela"),
        &birel_beh_p,
        &birel_dep_p,
        &birel_checked.behavior_id.to_hex(),
        &birel_checked.deploy_id.to_hex(),
        0,
        0,
        &birel_bin,
        birel_cost_str.trim(),
        &birel_ch_p,
        &birel_dir.join("Solution.lean"),
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_narrow_birel,
        "neg-6c narrowed --min-n 0 --rep-n 0 on v4_add1_codec",
        &["does not cover required behavior size range (1..=1)"],
    );

    // Negative 6d: `wrela emit-challenge --min-n 0 --max-n 0` rejects narrowed size range cleanly.
    let out_emit_narrow = Command::new(wrela_bin())
        .args([
            "emit-challenge",
            "--spec",
            spec_path.to_str().unwrap(),
            "--bin",
            bin_path.to_str().unwrap(),
            "--cost",
            cost_trimmed,
            "--min-n",
            "0",
            "--max-n",
            "0",
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_rejected_with(
        &out_emit_narrow,
        "neg-6d emit-challenge --min-n 0 --max-n 0 on v4_counter",
        &["does not cover required behavior size range (2..=2)"],
    );

    // Negative 7: Zkr `seed` instruction (`0x01501073` = `csrrw x0, seed, x0`) on `rv64im` target
    // MUST fail closed both WITH `--allow-zkr` and WITHOUT `--allow-zkr`.
    let zkr_bin = tmp.join("zkr_seed.bin");
    let mut zkr_bytes = Vec::new();
    zkr_bytes.extend_from_slice(&0x0150_1073u32.to_le_bytes()); // csrrw x0, seed, x0
    zkr_bytes.extend_from_slice(&0x0000_8067u32.to_le_bytes()); // ret
    fs::write(&zkr_bin, &zkr_bytes).unwrap();
    let min_ch_1_1 = tmp.join("min_ch_1_1.lean");
    fs::write(
        &min_ch_1_1,
        min_checked
            .emit_challenge_lean(&[0x0150_1073, 0x0000_8067], &min_cost, 1, 1)
            .unwrap(),
    )
    .unwrap();
    let out_zkr_flag = run_admit_v4(
        &root,
        &min_dir.join("spec.wrela"),
        &min_beh_p,
        &min_dep_p,
        &min_checked.behavior_id.to_hex(),
        &min_checked.deploy_id.to_hex(),
        1,
        1,
        &zkr_bin,
        min_cost_str.trim(),
        &min_ch_1_1,
        &min_dir.join("Solution.lean"),
        &cas,
        &["--allow-zkr"],
    );
    assert_rejected_with(
        &out_zkr_flag,
        "neg-7a --allow-zkr forbidden on rv64im target",
        &[
            "--allow-zkr is forbidden because deploy target 'rv64im' does not authorize Zkr",
            "rv64ima_zkr",
        ],
    );

    let out_zkr_noflag = run_admit_v4(
        &root,
        &min_dir.join("spec.wrela"),
        &min_beh_p,
        &min_dep_p,
        &min_checked.behavior_id.to_hex(),
        &min_checked.deploy_id.to_hex(),
        1,
        1,
        &zkr_bin,
        min_cost_str.trim(),
        &min_ch_1_1,
        &min_dir.join("Solution.lean"),
        &cas,
        &[],
    );
    assert_rejected_with(
        &out_zkr_noflag,
        "neg-7b Zkr seed instruction without --allow-zkr on rv64im target",
        &["seed", "Zkr", "zkr", "forbidden", "SYSTEM"],
    );

    // Confirm ZERO objects were admitted into CAS across all rejections.
    assert!(
        !cas.exists() || fs::read_dir(&cas).unwrap().next().is_none(),
        "rejected admissions must never populate CAS"
    );

    let _ = fs::remove_dir_all(&tmp);
}
