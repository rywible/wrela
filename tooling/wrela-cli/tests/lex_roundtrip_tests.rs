//! End-to-end integration and adversarial tests for Tier 0A `lex_roundtrip.rs` (Wave 4 PR-4A).
//!
//! Proves:
//! 1. All 41 repo `.wrela` specs pass `tooling/wrela-spec` -> TLV -> `tcb/wrela-admit` `verify-roundtrip`
//!    with ZERO false positives and bit-for-bit matching `BehaviorId` + `DeployId`.
//! 2. All 7+ negative adversarial mutations fail closed inside Tier 0A BEFORE Lean ever runs:
//!    (i) `<` -> `<=`, (ii) drop a clause, (iii) flip operator precedence, (iv) mutate a `deploy`
//!    field, (v) inject float literal `3.14` / `1e5`, (vi) zero a state initializer,
//!    (vii) non-ASCII code byte, (viii) omit `--behavior-tlv` / `--deploy-tlv`.
//! 3. Optional parentheses `(x + 1)` pass canonical precedence-aware normalization.
//! 4. Editing a `vocab_*.wrela` changes `BehaviorId`; unresolved or cyclic `use vocab` fails
//!    closed; vocab paths under `.cas/` are forbidden fail-closed (zero `.cas/` reads).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_spec::{CheckedSpec, check_file_on_disk, check_source_with_dir};

static RT_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = RT_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_lex_rt_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn wrela_admit_bin() -> PathBuf {
    let cli_bin = PathBuf::from(env!("CARGO_BIN_EXE_wrela"));
    let admit = cli_bin.parent().unwrap().join("wrela-admit");
    assert!(
        admit.is_file(),
        "expected wrela-admit adjacent to wrela at {} (run `cargo build --bin wrela --bin wrela-admit`)",
        admit.display()
    );
    admit
}

fn write_words_le(path: &Path, words: &[u64]) {
    let raw: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    fs::write(path, raw).unwrap();
}

fn collect_all_repo_specs(root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        let mut ents: Vec<PathBuf> = fs::read_dir(dir)
            .unwrap()
            .filter_map(Result::ok)
            .map(|e| e.path())
            .collect();
        ents.sort();
        for p in ents {
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().and_then(|s| s.to_str()) == Some("wrela") {
                out.push(p);
            }
        }
    }
    walk(&root.join("specs"), &mut out);
    out
}

fn stage_checked_tlvs(stage: &Path, checked: &CheckedSpec) -> (PathBuf, PathBuf, Vec<(String, PathBuf)>) {
    let beh_p = stage.join("behavior.tlv");
    let dep_p = stage.join("deploy.tlv");
    write_words_le(&beh_p, &checked.encode_behavior_wire());
    write_words_le(&dep_p, &checked.encode_deploy_wire());
    let mut children = Vec::new();
    for (al, words) in checked.encode_compose_child_behavior_wires() {
        let cp = stage.join(format!("child_{al}.tlv"));
        write_words_le(&cp, &words);
        children.push((al, cp));
    }
    (beh_p, dep_p, children)
}

#[allow(clippy::too_many_arguments)]
fn run_verify_roundtrip(
    root: &Path,
    spec_path: &Path,
    beh_p: &Path,
    dep_p: &Path,
    vocab_paths: &[PathBuf],
    children: &[(String, PathBuf)],
    exp_bid: Option<&str>,
    exp_did: Option<&str>,
    cas_opt: Option<&Path>,
) -> Output {
    let mut cmd = Command::new(wrela_admit_bin());
    cmd.args([
        "verify-roundtrip",
        "--root",
        root.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--json",
    ]);
    if let Some(c) = cas_opt {
        cmd.args(["--cas", c.to_str().unwrap()]);
    }
    if let Some(b) = exp_bid {
        cmd.args(["--behavior-id", b]);
    }
    if let Some(d) = exp_did {
        cmd.args(["--deploy-id", d]);
    }
    for vp in vocab_paths {
        cmd.args(["--vocab-source", vp.to_str().unwrap()]);
    }
    for (al, cp) in children {
        cmd.args(["--child-tlv", &format!("{al}={}", cp.display())]);
    }
    cmd.output().expect("spawn wrela-admit verify-roundtrip")
}

#[test]
fn all_41_repo_specs_pass_lex_roundtrip_with_zero_false_positives() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let specs = collect_all_repo_specs(&root);
    assert_eq!(
        specs.len(),
        41,
        "expected exactly 41 .wrela specs under specs/, found {}",
        specs.len()
    );

    let tmp = fresh_temp_dir("all41");
    for (idx, sp) in specs.iter().enumerate() {
        let checked = check_file_on_disk(sp, &defaults)
            .unwrap_or_else(|e| panic!("wrela-spec failed on {}: {e}", sp.display()));
        let stage = tmp.join(format!("s_{idx}"));
        fs::create_dir_all(&stage).unwrap();
        let (beh_p, dep_p, children) = stage_checked_tlvs(&stage, &checked);

        let bid_hex = checked.behavior_id.to_hex();
        let did_hex = checked.deploy_id.to_hex();
        let out = run_verify_roundtrip(
            &root,
            sp,
            &beh_p,
            &dep_p,
            &checked.vocab_source_paths,
            &children,
            Some(&bid_hex),
            Some(&did_hex),
            None,
        );
        assert!(
            out.status.success(),
            "lex_roundtrip FAILED on spec {}:\nstdout={}\nstderr={}",
            sp.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let j = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
        assert_eq!(
            j.get("behavior_id").and_then(JsonValue::as_str),
            Some(bid_hex.as_str()),
            "BehaviorId mismatch on {}",
            sp.display()
        );
        assert_eq!(
            j.get("deploy_id").and_then(JsonValue::as_str),
            Some(did_hex.as_str()),
            "DeployId mismatch on {}",
            sp.display()
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn adversarial_mutations_all_fail_closed_before_lean_runs() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let tmp = fresh_temp_dir("neg_mutations");

    // Base pure spec with operator, multiple clauses, precedence, and deploy block.
    let base_pure = "\
spec arith_gate {
  input xs : Array<U64>[1..8]
  input a : U64
  input b : U64
  input c : U64
  output y : U64
  require a < 100
  ensure y == (a + b) * c
  ensure y < 1000000
}
deploy arith_gate {
  budget steps <= 16 * len(xs) + 64
  target(rv64im)
}
";
    let base_p = tmp.join("base.wrela");
    fs::write(&base_p, base_pure).unwrap();
    let checked_base = check_file_on_disk(&base_p, &defaults).unwrap();
    let (beh_p, dep_p, _) = stage_checked_tlvs(&tmp, &checked_base);

    // Baseline passes!
    let ok = run_verify_roundtrip(
        &root,
        &base_p,
        &beh_p,
        &dep_p,
        &[],
        &[],
        Some(&checked_base.behavior_id.to_hex()),
        Some(&checked_base.deploy_id.to_hex()),
        None,
    );
    assert!(ok.status.success(), "baseline failed: {}", String::from_utf8_lossy(&ok.stderr));

    // Optional parens normalization: `(a + b) * c` with redundant `((a + b) * c)` & `(a < 100)` MUST PASS!
    let extra_parens_src = base_pure
        .replace("require a < 100", "require (a < (100))")
        .replace("ensure y == (a + b) * c", "ensure (y == (((a + b)) * (c)))");
    let extra_p = tmp.join("extra_parens.wrela");
    fs::write(&extra_p, &extra_parens_src).unwrap();
    let ok_parens = run_verify_roundtrip(
        &root,
        &extra_p,
        &beh_p,
        &dep_p,
        &[],
        &[],
        Some(&checked_base.behavior_id.to_hex()),
        Some(&checked_base.deploy_id.to_hex()),
        None,
    );
    assert!(
        ok_parens.status.success(),
        "optional parens normalization MUST pass: {}",
        String::from_utf8_lossy(&ok_parens.stderr)
    );

    // Negative cases against original valid TLVs (simulating a compromised/malicious Tier 2A wrela-spec!):
    let cases: [(&str, String); 6] = [
        // (i) Mutate `<` -> `<=`
        ("op_swap_lt_to_le", base_pure.replace("require a < 100", "require a <= 100")),
        // (ii) Drop a clause
        ("drop_clause", base_pure.replace("  ensure y < 1000000\n", "")),
        // (iii) Flip operator precedence `(a + b) * c` -> `a + (b * c)`
        ("flip_precedence", base_pure.replace("(a + b) * c", "a + (b * c)")),
        // (iv) Mutate a deploy field
        ("mutate_deploy", base_pure.replace("target(rv64im)", "target(rv64im_zbb)")),
        // (v) Inject float literal `3.14`
        ("float_literal_3_14", base_pure.replace("require a < 100", "require a < 3.14")),
        // (vii) Non-ASCII code byte outside comments
        ("non_ascii_byte", base_pure.replace("input a : U64", "input a\u{00e9} : U64")),
    ];
    for (tag, mutated_src) in &cases {
        let mp = tmp.join(format!("{tag}.wrela"));
        fs::write(&mp, mutated_src).unwrap();
        let out = run_verify_roundtrip(&root, &mp, &beh_p, &dep_p, &[], &[], None, None, None);
        assert!(
            !out.status.success(),
            "negative case '{tag}' MUST fail lex_roundtrip!"
        );
    }

    // (v-b) Scientific float literal `1e5` also rejected!
    let sci_p = tmp.join("float_1e5.wrela");
    fs::write(&sci_p, base_pure.replace("1000000", "1e5")).unwrap();
    assert!(!run_verify_roundtrip(&root, &sci_p, &beh_p, &dep_p, &[], &[], None, None, None).status.success());

    // (vi) Zero a state initializer (source has `= 42`, TLV has `= 0`) -> MUST fail closed!
    let m_src = "machine init_m { state durable bal : U64 = 42 on get() -> Result<U64, Reject> { reply ok(bal) } }\n";
    let m_zero = "machine init_m { state durable bal : U64 = 0 on get() -> Result<U64, Reject> { reply ok(bal) } }\n";
    let mp = tmp.join("init_m.wrela");
    let mz = tmp.join("init_m_zero.wrela");
    fs::write(&mp, m_src).unwrap();
    fs::write(&mz, m_zero).unwrap();
    let checked_zero = check_file_on_disk(&mz, &defaults).unwrap();
    let stage_z = tmp.join("zero_tlv");
    fs::create_dir_all(&stage_z).unwrap();
    let (z_beh, z_dep, _) = stage_checked_tlvs(&stage_z, &checked_zero);
    let out_zero = run_verify_roundtrip(&root, &mp, &z_beh, &z_dep, &[], &[], None, None, None);
    assert!(
        !out_zero.status.success(),
        "zeroing a state initializer (42 -> 0 in TLV) MUST fail closed!"
    );

    // Confirm tampered TLV fails inside `wrela-admit admit` BEFORE Lean ever starts (even with
    // bogus/missing Solution.lean that would fail differently if Lean ran)!
    let tampered_p = tmp.join("tampered_admit.wrela");
    fs::write(&tampered_p, base_pure.replace("require a < 100", "require a <= 100")).unwrap();
    let bin_p = tmp.join("prog.bin");
    fs::write(&bin_p, wrela_admit::elf::encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let fake_ch = tmp.join("FakeCh.lean");
    fs::write(&fake_ch, "THIS_IS_NOT_EVEN_VALID_LEAN_IF_LEAN_RAN_IT_WOULD_FAIL_HERE").unwrap();
    let out_admit = Command::new(wrela_admit_bin())
        .args([
            "admit",
            "--root",
            root.to_str().unwrap(),
            "--cas",
            tmp.join(".cas").to_str().unwrap(),
            "--spec",
            tampered_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_p.to_str().unwrap(),
            "--deploy-tlv",
            dep_p.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--behavior-id",
            &checked_base.behavior_id.to_hex(),
            "--deploy-id",
            &checked_base.deploy_id.to_hex(),
            "--challenge-lean",
            fake_ch.to_str().unwrap(),
            "--solution-lean",
            fake_ch.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out_admit.status.success(), "tampered TLV MUST fail admit");
    let stderr = String::from_utf8_lossy(&out_admit.stderr);
    assert!(
        stderr.contains("roundtrip"),
        "expected lex_roundtrip rejection BEFORE Lean/challenge checks, got: {stderr}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn vocab_edit_changes_behavior_id_and_unresolved_cyclic_or_cas_vocab_fails_closed() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let tmp = fresh_temp_dir("vocab_rules");

    let vdir = tmp.join("proj");
    fs::create_dir_all(&vdir).unwrap();
    let vocab_p = vdir.join("vocab_demo.wrela");
    fs::write(
        &vocab_p,
        "vocab DemoVocab { param LIM : U64 = 10 def ok_val(x : U64) -> Bool = x < LIM }\n",
    )
    .unwrap();
    let spec_p = vdir.join("uses_demo.wrela");
    fs::write(
        &spec_p,
        "use vocab DemoVocab\nspec demo_s { input x : U64 output y : U64 require ok_val(x) ensure y == x }\n",
    )
    .unwrap();

    let c1 = check_file_on_disk(&spec_p, &defaults).unwrap();
    let s1 = tmp.join("s1");
    fs::create_dir_all(&s1).unwrap();
    let (b1, d1, _) = stage_checked_tlvs(&s1, &c1);
    let o1 = run_verify_roundtrip(
        &root,
        &spec_p,
        &b1,
        &d1,
        &c1.vocab_source_paths,
        &[],
        Some(&c1.behavior_id.to_hex()),
        Some(&c1.deploy_id.to_hex()),
        None,
    );
    assert!(o1.status.success(), "initial vocab roundtrip failed: {}", String::from_utf8_lossy(&o1.stderr));

    // Edit vocab_demo.wrela (`10` -> `20`): BehaviorId MUST change AND old TLV MUST fail closed!
    fs::write(
        &vocab_p,
        "vocab DemoVocab { param LIM : U64 = 20 def ok_val(x : U64) -> Bool = x < LIM }\n",
    )
    .unwrap();
    let c2 = check_file_on_disk(&spec_p, &defaults).unwrap();
    assert_ne!(
        c1.behavior_id, c2.behavior_id,
        "editing vocab_demo.wrela MUST change BehaviorId"
    );
    // Feeding old TLV against edited vocab_demo.wrela MUST fail closed!
    let o_stale = run_verify_roundtrip(&root, &spec_p, &b1, &d1, &c1.vocab_source_paths, &[], None, None, None);
    assert!(
        !o_stale.status.success(),
        "stale TLV after editing vocab_demo.wrela MUST fail closed"
    );
    // Feeding updated TLV passes cleanly!
    let s2 = tmp.join("s2");
    fs::create_dir_all(&s2).unwrap();
    let (b2, d2, _) = stage_checked_tlvs(&s2, &c2);
    let o2 = run_verify_roundtrip(
        &root,
        &spec_p,
        &b2,
        &d2,
        &c2.vocab_source_paths,
        &[],
        Some(&c2.behavior_id.to_hex()),
        Some(&c2.deploy_id.to_hex()),
        None,
    );
    assert!(o2.status.success(), "updated vocab roundtrip failed: {}", String::from_utf8_lossy(&o2.stderr));

    // Unresolved `use vocab Missing` MUST fail closed in Tier 0A!
    let unres_p = tmp.join("unres.wrela");
    let unres_src = "use vocab MissingVocab\nspec u { input x : U64 output y : U64 ensure y == x }\n";
    fs::write(&unres_p, unres_src).unwrap();
    let cu = check_source_with_dir(unres_src, &defaults, None).unwrap();
    let su = tmp.join("su");
    fs::create_dir_all(&su).unwrap();
    let (bu, du, _) = stage_checked_tlvs(&su, &cu);
    let o_unres = run_verify_roundtrip(&root, &unres_p, &bu, &du, &[], &[], None, None, None);
    assert!(!o_unres.status.success(), "unresolved use vocab MUST fail closed");
    assert!(
        String::from_utf8_lossy(&o_unres.stderr).contains("unresolved"),
        "expected unresolved vocab error, got: {}",
        String::from_utf8_lossy(&o_unres.stderr)
    );

    // Cyclic `use vocab` (`A -> B -> A`) MUST fail closed in Tier 0A!
    let cyc_p = tmp.join("cyc.wrela");
    fs::write(
        &cyc_p,
        "vocab A { use vocab B }\nvocab B { use vocab A }\nuse vocab A\nspec c { input x : U64 output y : U64 ensure y == x }\n",
    )
    .unwrap();
    let o_cyc = run_verify_roundtrip(&root, &cyc_p, &bu, &du, &[], &[], None, None, None);
    assert!(!o_cyc.status.success(), "cyclic use vocab MUST fail closed");
    assert!(
        String::from_utf8_lossy(&o_cyc.stderr).contains("cyclic"),
        "expected cyclic vocab error, got: {}",
        String::from_utf8_lossy(&o_cyc.stderr)
    );

    // Vocab path under `.cas/` MUST be forbidden fail-closed (zero `.cas/` reads)!
    let cas_dir = tmp.join(".cas");
    fs::create_dir_all(&cas_dir).unwrap();
    let cas_vocab = cas_dir.join("vocab_demo.wrela");
    fs::copy(&vocab_p, &cas_vocab).unwrap();
    let o_cas = run_verify_roundtrip(
        &root,
        &spec_p,
        &b2,
        &d2,
        &[cas_vocab],
        &[],
        None,
        None,
        Some(&cas_dir),
    );
    assert!(!o_cas.status.success(), "vocab path inside .cas/ MUST fail closed");
    assert!(
        String::from_utf8_lossy(&o_cas.stderr).contains(".cas"),
        "expected forbidden .cas/ error, got: {}",
        String::from_utf8_lossy(&o_cas.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn omitted_tlv_on_admit_fails_closed_before_lean_runs() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let spec_p = root.join("specs").join("search_argmin.wrela");
    let checked = check_file_on_disk(&spec_p, &defaults).unwrap();
    let tmp = fresh_temp_dir("omit_tlv");
    let bin_p = tmp.join("prog.bin");
    fs::write(&bin_p, wrela_admit::elf::encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let fake_ch = tmp.join("FakeCh.lean");
    fs::write(&fake_ch, "INVALID_LEAN_NOT_REACHED").unwrap();

    // Omitting --behavior-tlv / --deploy-tlv on a spec-bearing admission MUST fail closed!
    let out = Command::new(wrela_admit_bin())
        .args([
            "admit",
            "--root",
            root.to_str().unwrap(),
            "--cas",
            tmp.join(".cas").to_str().unwrap(),
            "--spec",
            spec_p.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--behavior-id",
            &checked.behavior_id.to_hex(),
            "--deploy-id",
            &checked.deploy_id.to_hex(),
            "--challenge-lean",
            fake_ch.to_str().unwrap(),
            "--solution-lean",
            fake_ch.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!out.status.success(), "admit without --behavior-tlv/--deploy-tlv MUST fail closed");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("--behavior-tlv"),
        "expected missing --behavior-tlv error, got: {stderr}"
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn bytes_filter_10_run_roundtrip_latency_baseline() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let spec_p = root.join("specs").join("v3").join("bytes_filter.wrela");
    let checked = check_file_on_disk(&spec_p, &defaults).unwrap();
    let tmp = fresh_temp_dir("latency10");
    let (beh_p, dep_p, children) = stage_checked_tlvs(&tmp, &checked);
    let bid_hex = checked.behavior_id.to_hex();
    let did_hex = checked.deploy_id.to_hex();

    let mut samples_us = Vec::with_capacity(10);
    for _ in 0..10 {
        let out = run_verify_roundtrip(
            &root,
            &spec_p,
            &beh_p,
            &dep_p,
            &checked.vocab_source_paths,
            &children,
            Some(&bid_hex),
            Some(&did_hex),
            None,
        );
        assert!(
            out.status.success(),
            "verify-roundtrip failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
        let us = j.req_u64("elapsed_us").unwrap();
        samples_us.push(us);
    }
    let sum_us: u64 = samples_us.iter().sum();
    let avg_us = sum_us as f64 / samples_us.len() as f64;
    println!(
        "BYTES_FILTER_10_RUN_US={samples_us:?} AVG_US={avg_us:.1} AVG_MS={:.4}",
        avg_us / 1000.0
    );
    let _ = fs::remove_dir_all(&tmp);
}
