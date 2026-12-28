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
use wrela_admit::sha256::sha256;
use wrela_spec::{CheckedSpec, CostBound, check_file_on_disk, check_source_with_dir};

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
    let d = std::env::temp_dir().join(format!("wrela_lex_rt_{tag}_{}_{seq}", std::process::id()));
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

fn stage_checked_tlvs(
    stage: &Path,
    checked: &CheckedSpec,
) -> (PathBuf, PathBuf, Vec<(String, PathBuf)>) {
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
        // The Lean corpus check consumes the same bytes as verify-roundtrip.
        // Preserve resolver and child declaration order, not readdir order.
        if let Some(out) = std::env::var_os("WRELA_ROUNDTRIP_FIXTURES") {
            let name = sp
                .strip_prefix(&root)
                .unwrap()
                .to_str()
                .unwrap()
                .replace('/', "__");
            let dir = PathBuf::from(out).join(name);
            fs::create_dir(&dir).unwrap();
            fs::copy(sp, dir.join("spec.wrela")).unwrap();
            fs::copy(&beh_p, dir.join("behavior.tlv")).unwrap();
            fs::copy(&dep_p, dir.join("deploy.tlv")).unwrap();
            for (i, path) in checked.vocab_source_paths.iter().enumerate() {
                fs::copy(path, dir.join(format!("vocab_{i}.wrela"))).unwrap();
            }
            for (i, (alias, path)) in children.iter().enumerate() {
                fs::write(dir.join(format!("child_{i}.alias")), alias).unwrap();
                fs::copy(path, dir.join(format!("child_{i}.tlv"))).unwrap();
            }
        }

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
    assert!(
        ok.status.success(),
        "baseline failed: {}",
        String::from_utf8_lossy(&ok.stderr)
    );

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
        (
            "op_swap_lt_to_le",
            base_pure.replace("require a < 100", "require a <= 100"),
        ),
        // (ii) Drop a clause
        (
            "drop_clause",
            base_pure.replace("  ensure y < 1000000\n", ""),
        ),
        // (iii) Flip operator precedence `(a + b) * c` -> `a + (b * c)`
        (
            "flip_precedence",
            base_pure.replace("(a + b) * c", "a + (b * c)"),
        ),
        // (iv) Mutate a deploy field
        (
            "mutate_deploy",
            base_pure.replace("target(rv64im)", "target(rv64im_zbb)"),
        ),
        // (v) Inject float literal `3.14`
        (
            "float_literal_3_14",
            base_pure.replace("require a < 100", "require a < 3.14"),
        ),
        // (vii) Non-ASCII code byte outside comments
        (
            "non_ascii_byte",
            base_pure.replace("input a : U64", "input a\u{00e9} : U64"),
        ),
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
    assert!(
        !run_verify_roundtrip(&root, &sci_p, &beh_p, &dep_p, &[], &[], None, None, None)
            .status
            .success()
    );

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
    fs::write(
        &tampered_p,
        base_pure.replace("require a < 100", "require a <= 100"),
    )
    .unwrap();
    let bin_p = tmp.join("prog.bin");
    fs::write(
        &bin_p,
        wrela_admit::elf::encode_program_bytes(&[0x0000_0513, 0x0000_8067]),
    )
    .unwrap();
    let fake_ch = tmp.join("FakeCh.lean");
    fs::write(
        &fake_ch,
        "THIS_IS_NOT_EVEN_VALID_LEAN_IF_LEAN_RAN_IT_WOULD_FAIL_HERE",
    )
    .unwrap();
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
    assert!(
        o1.status.success(),
        "initial vocab roundtrip failed: {}",
        String::from_utf8_lossy(&o1.stderr)
    );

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
    let o_stale = run_verify_roundtrip(
        &root,
        &spec_p,
        &b1,
        &d1,
        &c1.vocab_source_paths,
        &[],
        None,
        None,
        None,
    );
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
    assert!(
        o2.status.success(),
        "updated vocab roundtrip failed: {}",
        String::from_utf8_lossy(&o2.stderr)
    );

    // Unresolved `use vocab Missing` MUST fail closed in Tier 0A!
    let unres_p = tmp.join("unres.wrela");
    let unres_src =
        "use vocab MissingVocab\nspec u { input x : U64 output y : U64 ensure y == x }\n";
    fs::write(&unres_p, unres_src).unwrap();
    let cu = check_source_with_dir(unres_src, &defaults, None).unwrap();
    let su = tmp.join("su");
    fs::create_dir_all(&su).unwrap();
    let (bu, du, _) = stage_checked_tlvs(&su, &cu);
    let o_unres = run_verify_roundtrip(&root, &unres_p, &bu, &du, &[], &[], None, None, None);
    assert!(
        !o_unres.status.success(),
        "unresolved use vocab MUST fail closed"
    );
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
    assert!(
        !o_cas.status.success(),
        "vocab path inside .cas/ MUST fail closed"
    );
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
    let spec_p = root.join("specs/algorithms/search_argmin.wrela");
    let checked = check_file_on_disk(&spec_p, &defaults).unwrap();
    let tmp = fresh_temp_dir("omit_tlv");
    let bin_p = tmp.join("prog.bin");
    fs::write(
        &bin_p,
        wrela_admit::elf::encode_program_bytes(&[0x0000_0513, 0x0000_8067]),
    )
    .unwrap();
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
    assert!(
        !out.status.success(),
        "admit without --behavior-tlv/--deploy-tlv MUST fail closed"
    );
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
    let spec_p = root.join("specs/algorithms/bytes_filter.wrela");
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

fn digest_u64_words(name: &str) -> [u64; 4] {
    let b = *sha256(name.as_bytes()).as_bytes();
    [
        u64::from_le_bytes(b[0..8].try_into().unwrap()),
        u64::from_le_bytes(b[8..16].try_into().unwrap()),
        u64::from_le_bytes(b[16..24].try_into().unwrap()),
        u64::from_le_bytes(b[24..32].try_into().unwrap()),
    ]
}

fn find_subslice(hay: &[u64], needle: &[u64]) -> usize {
    hay.windows(needle.len())
        .position(|w| w == needle)
        .unwrap_or_else(|| panic!("subslice {needle:?} not found in wire len {}", hay.len()))
}

fn skip_beh_header_to_items(words: &[u64]) -> usize {
    // 7 fixed u64 header words + 3 length-prefixed sections (secs: 4w each, lins: 4w each, exts: 5w each)
    let mut i = 7usize;
    let sc = words[i] as usize;
    i += 1 + sc * 4;
    let ln = words[i] as usize;
    i += 1 + ln * 4;
    let ex = words[i] as usize;
    i += 1 + ex * 5;
    i
}

fn rewrite_first_item_subslice(
    words: &[u64],
    target_tag: u64,
    old_pat: &[u64],
    new_pat: &[u64],
) -> Vec<u64> {
    let items_pos = skip_beh_header_to_items(words);
    let item_count = words[items_pos] as usize;
    let mut cur = items_pos + 1;
    for _ in 0..item_count {
        let len = words[cur] as usize;
        let body_start = cur + 1;
        let body_end = body_start + len;
        if words[body_start] == target_tag {
            let body = &words[body_start..body_end];
            if let Some(rel) = body.windows(old_pat.len()).position(|w| w == old_pat) {
                let mut out = Vec::with_capacity(words.len() + new_pat.len());
                out.extend_from_slice(&words[..cur]);
                out.push((len + new_pat.len() - old_pat.len()) as u64);
                out.extend_from_slice(&body[..rel]);
                out.extend_from_slice(new_pat);
                out.extend_from_slice(&body[rel + old_pat.len()..]);
                out.extend_from_slice(&words[body_end..]);
                return out;
            }
        }
        cur = body_end;
    }
    panic!("pattern {old_pat:?} not found in item tag {target_tag}");
}

#[test]
fn finding1_challenge_and_stage2_wire_spec_binding_blocks_forged_admit_refute_and_v3() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let tmp = fresh_temp_dir("finding1_bind");
    let cas_dir = tmp.join(".cas");

    // 1. Live `zkrTrojanSpec` `Challenge.lean` mismatch on `wrela-admit admit` for honest `specs/algorithms/search_argmin.wrela`!
    let argmin_p = root.join("specs/algorithms/search_argmin.wrela");
    let checked_argmin = check_file_on_disk(&argmin_p, &defaults).unwrap();
    let stage_a = tmp.join("argmin_tlv");
    fs::create_dir_all(&stage_a).unwrap();
    let (beh_a, dep_a, _) = stage_checked_tlvs(&stage_a, &checked_argmin);
    let bid_a = checked_argmin.behavior_id.to_hex();
    let did_a = checked_argmin.deploy_id.to_hex();

    let prog_words = [0x0000_0513u32, 0x0000_8067u32]; // addi x10, x0, 0; ret
    let bin_p = tmp.join("ret0.bin");
    fs::write(&bin_p, wrela_admit::elf::encode_program_bytes(&prog_words)).unwrap();
    let trojan_ch = tmp.join("TrojanChallenge.lean");
    fs::write(
        &trojan_ch,
        "\
import WrelaCore.Constitution.Bridge
def candidateWords : List (BitVec 32) := sorry
def candidateCostBound : WrelaCore.Constitution.CostBound := sorry
theorem candidate_words_exact : candidateWords = [0x00000513#32, 0x00008067#32] := sorry
theorem candidate_cost_exact : candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := sorry
theorem candidate_total_correct : WrelaCore.Constitution.TotalCorrect (.pure WrelaCore.Constitution.zkrTrojanSpec) candidateWords candidateCostBound := sorry
theorem candidate_budget_ok : WrelaCore.Constitution.WithinBudget (.pure WrelaCore.Constitution.zkrTrojanSpec) candidateCostBound := sorry
theorem spec_non_vacuous : WrelaCore.Constitution.NonVacuous (.pure WrelaCore.Constitution.zkrTrojanSpec) := sorry
",
    )
    .unwrap();
    let dummy_sol = tmp.join("TrojanSolution.lean");
    fs::write(&dummy_sol, "import WrelaCore.Constitution.Bridge\n").unwrap();

    let out_trojan = Command::new(wrela_admit_bin())
        .args([
            "admit",
            "--root",
            root.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--spec",
            argmin_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_a.to_str().unwrap(),
            "--deploy-tlv",
            dep_a.to_str().unwrap(),
            "--bin",
            bin_p.to_str().unwrap(),
            "--cost",
            "0,2,0,0,0,1,0,0",
            "--behavior-id",
            &bid_a,
            "--deploy-id",
            &did_a,
            "--challenge-lean",
            trojan_ch.to_str().unwrap(),
            "--solution-lean",
            dummy_sol.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_trojan.status.success(),
        "zkrTrojanSpec Challenge.lean on search_argmin MUST fail closed!"
    );
    let err_trojan = String::from_utf8_lossy(&out_trojan.stderr);
    assert!(
        err_trojan.contains("PureSpecDef")
            || err_trojan.contains("WrelaSpec")
            || err_trojan.contains("zkrTrojanSpec"),
        "expected Challenge.lean WrelaSpec binding rejection, got: {err_trojan}"
    );
    assert!(
        !cas_dir.join("heads").exists(),
        "forged admit must write ZERO heads into .cas/"
    );

    // 2. Live `WPred.ff` `Challenge.lean` + genuine sorry-free `Solution.lean` mismatch on `wrela-admit refute`
    //    against honest satisfiable `specs/algorithms/search_argmin.wrela` -> MUST FAIL CLOSED!
    let ff_spec = "(WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [WrelaCore.Semantics.WPred.ff], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 } })";
    let ff_ch = tmp.join("RefuteFFChallenge.lean");
    fs::write(
        &ff_ch,
        format!("import WrelaCore.Constitution.Lift\ntheorem spec_impossible : WrelaCore.Constitution.Lift.SpecImpossible {ff_spec} := sorry\n"),
    )
    .unwrap();
    let ff_sol = tmp.join("RefuteFFSolution.lean");
    fs::write(
        &ff_sol,
        format!(
            "import WrelaCore.Constitution.Lift\ntheorem spec_impossible : WrelaCore.Constitution.Lift.SpecImpossible {ff_spec} := by\n  refine ⟨{{ arrays := [], scalars := [] }}, ?_, ?_⟩\n  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩\n    · intro i hi; cases hi\n    · intro p hp; cases hp\n  · intro out h; have hp := h.2 WrelaCore.Semantics.WPred.ff (by simp); simp [WrelaCore.Semantics.evalPred] at hp\n"
        ),
    )
    .unwrap();
    let out_refute = Command::new(wrela_admit_bin())
        .args([
            "refute",
            "--root",
            root.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--spec",
            argmin_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_a.to_str().unwrap(),
            "--deploy-tlv",
            dep_a.to_str().unwrap(),
            "--behavior-id",
            &bid_a,
            "--challenge-lean",
            ff_ch.to_str().unwrap(),
            "--solution-lean",
            ff_sol.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !out_refute.status.success(),
        "forged WPred.ff refute on satisfiable search_argmin MUST fail closed!"
    );
    let err_refute = String::from_utf8_lossy(&out_refute.stderr);
    assert!(
        err_refute.contains("Challenge.lean WrelaSpec does not match"),
        "expected WrelaSpec binding error on forged refute, got: {err_refute}"
    );
    assert!(
        !cas_dir.join("heads").exists(),
        "forged refute must write ZERO heads into .cas/"
    );

    // 3. Live `admit-stage2-app` `--spec-wire-file` mismatch on honest `specs/algorithms/search_argmin.wrela`!
    let bad_s2_wire_p = tmp.join("bad_stage2_spec.wire");
    write_words_le(&bad_s2_wire_p, &[0, 0, 0, 1, 0, 0, 0, 0, 64, 1, 0, 0, 256]);
    let out_s2 = Command::new(wrela_admit_bin())
        .args([
            "admit-stage2-app",
            "--root",
            root.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--spec",
            argmin_p.to_str().unwrap(),
            "--behavior-tlv",
            beh_a.to_str().unwrap(),
            "--deploy-tlv",
            dep_a.to_str().unwrap(),
            "--spec-wire-file",
            bad_s2_wire_p.to_str().unwrap(),
            "--behavior-id",
            &bid_a,
            "--deploy-id",
            &did_a,
        ])
        .output()
        .unwrap();
    assert!(
        !out_s2.status.success(),
        "mismatched --spec-wire-file on admit-stage2-app MUST fail closed!"
    );
    assert!(
        String::from_utf8_lossy(&out_s2.stderr)
            .contains("--spec-wire-file WrelaSpec does not match"),
        "expected --spec-wire-file binding error, got: {}",
        String::from_utf8_lossy(&out_s2.stderr)
    );

    // 4. Live v3 `Challenge.lean` tampering (`ExtSpec`, `DeployBudgetExtSpec`, `DomainHooks`) on `specs/algorithms/bytes_filter.wrela`!
    let bf_p = root.join("specs/algorithms/bytes_filter.wrela");
    let checked_bf = check_file_on_disk(&bf_p, &defaults).unwrap();
    let stage_bf = tmp.join("bf_tlv");
    fs::create_dir_all(&stage_bf).unwrap();
    let (beh_bf, dep_bf, _) = stage_checked_tlvs(&stage_bf, &checked_bf);
    let cost_v3 = CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0);
    let real_v3_ch = checked_bf
        .emit_v3_challenge_lean(&prog_words, &cost_v3)
        .unwrap();

    // (a) Tamper `ExtSpec` name (`bytes_filter` -> `bytes_filtez`)
    let mut_spec_ch = real_v3_ch.replace("name := \"bytes_filter\"", "name := \"bytes_filtez\"");
    assert_ne!(mut_spec_ch, real_v3_ch);
    // (b) Tamper `DeployBudgetExtSpec` (`maxEffects := 0` -> `maxEffects := 9`)
    let mut_dep_ch = real_v3_ch.replace("maxEffects := 0", "maxEffects := 9");
    assert_ne!(mut_dep_ch, real_v3_ch);
    // (c) Tamper `DomainHooks` (inject `physicsDomainHooks` on non-physics `bytes_filter`)
    let mut_hk_ch = format!(
        "import WrelaTargets.Domains.PhysicsBridge\n{}",
        real_v3_ch
            .replace(
                "candidateCostBound := sorry",
                "candidateCostBound WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks := sorry",
            )
            .strip_suffix(" := sorry\n")
            .map(|s| format!(
                "{s} WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks := sorry\n"
            ))
            .expect("expected spec_non_vacuous suffix")
    );
    assert_ne!(mut_hk_ch, real_v3_ch);

    for (tag, ch_src, want_err) in [
        (
            "v3_extspec",
            mut_spec_ch,
            "Challenge.lean ExtSpec does not match",
        ),
        (
            "v3_deploy",
            mut_dep_ch,
            "Challenge.lean DeployBudgetExtSpec does not match",
        ),
        (
            "v3_hooks",
            mut_hk_ch,
            "Challenge.lean DomainHooks does not match",
        ),
    ] {
        let ch_p = tmp.join(format!("{tag}.lean"));
        fs::write(&ch_p, &ch_src).unwrap();
        let out = Command::new(wrela_admit_bin())
            .args([
                "admit",
                "--root",
                root.to_str().unwrap(),
                "--cas",
                cas_dir.to_str().unwrap(),
                "--spec",
                bf_p.to_str().unwrap(),
                "--behavior-tlv",
                beh_bf.to_str().unwrap(),
                "--deploy-tlv",
                dep_bf.to_str().unwrap(),
                "--bin",
                bin_p.to_str().unwrap(),
                "--cost",
                "0,2,0,0,0,1,0,0",
                "--behavior-id",
                &checked_bf.behavior_id.to_hex(),
                "--deploy-id",
                &checked_bf.deploy_id.to_hex(),
                "--challenge-lean",
                ch_p.to_str().unwrap(),
                "--solution-lean",
                dummy_sol.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "tampered v3 case '{tag}' MUST fail closed!"
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains(want_err),
            "tampered v3 case '{tag}' expected '{want_err}', got: {err}"
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn finding2_clauses_inline_budget_deploy_and_canonical_tlv_rejections() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let tmp = fresh_temp_dir("finding2_rules");

    // Stage a dummy well-formed TLV pair for parser-rejection tests (parser rejects BEFORE TLV check).
    let base_src = "spec ok_s { input xs : Array<U64>[1..8] output y : U64 ensure y == len(xs) }\n";
    let base_p = tmp.join("ok_s.wrela");
    fs::write(&base_p, base_src).unwrap();
    let checked_base = check_file_on_disk(&base_p, &defaults).unwrap();
    let (beh_base, dep_base, _) = stage_checked_tlvs(&tmp, &checked_base);

    // 1..3. Cross-block clauses, duplicates, inline budget on non-(spec|machine|compose),
    //       unitless telemetry, zero denominator, u64>i64::MAX overflow, and Quad division -> ALL FAIL CLOSED!
    let bad_sources: &[(&str, &str)] = &[
        (
            "tie_on_machine",
            "machine m { state durable x : U64 = 0 tie smallest_index on g() -> Result<U64, Reject> { reply ok(x) } }\n",
        ),
        (
            "dup_tie",
            "spec s { input x : U64 output y : U64 ensure y == x tie any tie smallest_index }\n",
        ),
        (
            "max_hops_on_spec",
            "spec s { input x : U64 output y : U64 ensure y == x max_hops 4 }\n",
        ),
        (
            "dup_max_hops",
            "machine m { state durable x : U64 = 0 on g() -> Result<U64, Reject> { reply ok(x) } } compose c { use a : m expose on g() -> a.g() max_hops 4 max_hops 8 }\n",
        ),
        (
            "within_on_spec",
            "spec s { input x : U64 output y : U64 ensure y == x within unbounded steps }\n",
        ),
        (
            "dup_within",
            "stream st { input x : U64 output y : U64 within unbounded steps within unbounded steps on chunk { reply x } }\n",
        ),
        (
            "budget_on_relate",
            "relate r(a : U64, b : U64) { budget steps <= 10 ensure a == b }\n",
        ),
        (
            "budget_on_stream",
            "stream st { input x : U64 output y : U64 budget steps <= 10 on chunk { reply x } }\n",
        ),
        (
            "budget_on_crn",
            "crn c { enum S { A } population p : Bag<S>[4] budget steps <= 10 rule r1 : A -> A rate 1 }\n",
        ),
        (
            "budget_on_protocol",
            "protocol p { role R budget steps <= 10 state durable x : U64 = 0 step s from R to R() -> Result<U64, Reject> { reply ok(x) } }\n",
        ),
        (
            "dup_budget_steps",
            "spec s { input x : U64 output y : U64 budget steps <= 10 budget steps <= 20 ensure y == x }\n",
        ),
        (
            "unitless_tel_retention",
            "spec s { input x : U64 output y : U64 ensure y == x } deploy s { telemetry { retention = 10 } }\n",
        ),
        (
            "unitless_tel_max_size",
            "spec s { input x : U64 output y : U64 ensure y == x } deploy s { telemetry { max_size = 10 } }\n",
        ),
        (
            "require_zero_den",
            "spec s { input x : U64 output y : U64 ensure y == x } deploy s { require lat <= 1 / 0 }\n",
        ),
        (
            "require_i64_overflow",
            "spec s { input x : U64 output y : U64 ensure y == x } deploy s { require lat <= 18446744073709551615 }\n",
        ),
        (
            "quad_division",
            "spec s { input xs : Array<U64>[1..8] output y : U64 ensure y == 0 } deploy s { budget steps <= 1 / 2 * len(xs) * len(xs) }\n",
        ),
    ];
    for &(tag, src) in bad_sources {
        let sp = tmp.join(format!("{tag}.wrela"));
        fs::write(&sp, src).unwrap();
        let out =
            run_verify_roundtrip(&root, &sp, &beh_base, &dep_base, &[], &[], None, None, None);
        assert!(
            !out.status.success(),
            "Finding 2 negative source '{tag}' MUST fail closed!"
        );
    }

    // 4. Tampered `deploy.tlv` Tag 6 (`optimize`): kind=999, kind=0 with is_max=1, kind=0 with n=2, kind=2 with n=0!
    let opt_src = "spec opt_s { input x : U64 output y : U64 ensure y == x }\ndeploy opt_s { optimize minimize alu_ops }\n";
    let opt_p = tmp.join("opt_s.wrela");
    fs::write(&opt_p, opt_src).unwrap();
    let checked_opt = check_file_on_disk(&opt_p, &defaults).unwrap();
    let (beh_opt, dep_opt, _) = stage_checked_tlvs(&tmp.join("opt_ok"), {
        fs::create_dir_all(tmp.join("opt_ok")).unwrap();
        &checked_opt
    });
    assert!(
        run_verify_roundtrip(
            &root,
            &opt_p,
            &beh_opt,
            &dep_opt,
            &[],
            &[],
            None,
            None,
            None
        )
        .status
        .success()
    );

    let dep_opt_w = checked_opt.encode_deploy_wire();
    let alu_d = digest_u64_words("alu_ops");
    let opt_pat = [8u64, 6, 0, 1, 0, alu_d[0], alu_d[1], alu_d[2], alu_d[3]];
    let pos = find_subslice(&dep_opt_w, &opt_pat);
    let mut bad_kind = dep_opt_w.clone();
    bad_kind[pos + 2] = 999;
    let mut bad_dir = dep_opt_w.clone();
    bad_dir[pos + 4] = 1; // kind=0 (minimize) but is_max=1 (maximize)
    let mut bad_n2 = Vec::new();
    bad_n2.extend_from_slice(&dep_opt_w[..pos]);
    bad_n2.extend_from_slice(&[
        13, 6, 0, 2, 0, alu_d[0], alu_d[1], alu_d[2], alu_d[3], 0, alu_d[0], alu_d[1], alu_d[2],
        alu_d[3],
    ]);
    bad_n2.extend_from_slice(&dep_opt_w[pos + opt_pat.len()..]);
    let mut bad_pareto0 = Vec::new();
    bad_pareto0.extend_from_slice(&dep_opt_w[..pos]);
    bad_pareto0.extend_from_slice(&[3, 6, 2, 0]);
    bad_pareto0.extend_from_slice(&dep_opt_w[pos + opt_pat.len()..]);
    for (tag, ws) in [
        ("opt_kind999", bad_kind),
        ("opt_dir_mismatch", bad_dir),
        ("opt_min_n2", bad_n2),
        ("opt_pareto0", bad_pareto0),
    ] {
        let dp = tmp.join(format!("{tag}.tlv"));
        write_words_le(&dp, &ws);
        let out = run_verify_roundtrip(&root, &opt_p, &beh_opt, &dp, &[], &[], None, None, None);
        assert!(
            !out.status.success(),
            "tampered deploy.tlv '{tag}' MUST fail closed!"
        );
    }

    // 5a. Non-canonical `behavior.tlv` Tag 8 `LenExpr(Tag 3 Var)` replacing `Tag 7 Len(Var)` -> MUST fail closed!
    let xs_d = digest_u64_words("xs");
    let old_len = [7u64, xs_d[0], xs_d[1], xs_d[2], xs_d[3]];
    let new_len = [8u64, 3, xs_d[0], xs_d[1], xs_d[2], xs_d[3]];
    let noncanon_len_w =
        rewrite_first_item_subslice(&checked_base.encode_behavior_wire(), 3, &old_len, &new_len);
    let nc_len_p = tmp.join("nc_len.tlv");
    write_words_le(&nc_len_p, &noncanon_len_w);
    let o_nclen = run_verify_roundtrip(
        &root,
        &base_p,
        &nc_len_p,
        &dep_base,
        &[],
        &[],
        None,
        None,
        None,
    );
    assert!(
        !o_nclen.status.success(),
        "non-canonical Tag 8 LenExpr(Var) MUST fail closed!"
    );
    assert!(
        String::from_utf8_lossy(&o_nclen.stderr).contains("non-canon LenExpr"),
        "expected non-canon LenExpr error, got: {}",
        String::from_utf8_lossy(&o_nclen.stderr)
    );

    // 5b. Non-canonical `behavior.tlv` Tag 33 `PostfixField(Tag 3 Var, f)` replacing `Tag 4 Field(Var, f)`!
    let pf_src =
        "struct Pair { a : U64 }\nspec pf_s { input p : Pair output y : U64 ensure y == p.a }\n";
    let pf_p = tmp.join("pf_s.wrela");
    fs::write(&pf_p, pf_src).unwrap();
    let checked_pf = check_file_on_disk(&pf_p, &defaults).unwrap();
    let pf_stage = tmp.join("pf_stage");
    fs::create_dir_all(&pf_stage).unwrap();
    let (_, dep_pf, _) = stage_checked_tlvs(&pf_stage, &checked_pf);
    let (p_d, a_d) = (digest_u64_words("p"), digest_u64_words("a"));
    let old_f = [
        4, p_d[0], p_d[1], p_d[2], p_d[3], a_d[0], a_d[1], a_d[2], a_d[3],
    ];
    let new_f = [
        33, 3, p_d[0], p_d[1], p_d[2], p_d[3], a_d[0], a_d[1], a_d[2], a_d[3],
    ];
    let nc_f_p = tmp.join("nc_field.tlv");
    write_words_le(
        &nc_f_p,
        &rewrite_first_item_subslice(&checked_pf.encode_behavior_wire(), 3, &old_f, &new_f),
    );
    let o_ncf = run_verify_roundtrip(&root, &pf_p, &nc_f_p, &dep_pf, &[], &[], None, None, None);
    assert!(
        !o_ncf.status.success(),
        "non-canonical Tag 33 PostfixField(Var, f) MUST fail closed!"
    );

    // 5c. Non-canonical `LValue Tag 2 Path(v, [Index(i)])` replacing `LValue Tag 1 Index(v, i)`!
    let lv_src = "machine lv_m { state durable arr : Array<U64>[4] = [0, 0, 0, 0] on set(i : U64, v : U64) -> Result<Unit, Reject> { require i < 4 next arr[i] = v reply ok(()) } }\n";
    let lv_p = tmp.join("lv_m.wrela");
    fs::write(&lv_p, lv_src).unwrap();
    let checked_lv = check_file_on_disk(&lv_p, &defaults).unwrap();
    let lv_stage = tmp.join("lv_stage");
    fs::create_dir_all(&lv_stage).unwrap();
    let (_, dep_lv, _) = stage_checked_tlvs(&lv_stage, &checked_lv);
    let arr_d = digest_u64_words("arr");
    let old_lv = [6, 1, arr_d[0], arr_d[1], arr_d[2], arr_d[3]];
    let new_lv = [6, 2, arr_d[0], arr_d[1], arr_d[2], arr_d[3], 1, 1];
    let nc_lv_p = tmp.join("nc_lv.tlv");
    write_words_le(
        &nc_lv_p,
        &rewrite_first_item_subslice(&checked_lv.encode_behavior_wire(), 4, &old_lv, &new_lv),
    );
    let o_nclv = run_verify_roundtrip(&root, &lv_p, &nc_lv_p, &dep_lv, &[], &[], None, None, None);
    assert!(
        !o_nclv.status.success(),
        "non-canonical LValue Tag 2 single-index MUST fail closed!"
    );

    // 5d. Unreduced rational `4/2` in `deploy.tlv` BTerm::Lin -> MUST fail closed!
    let br_src = "spec br_s { input xs : Array<U64>[1..8] output y : U64 ensure y == 0 }\ndeploy br_s { budget steps <= 2 * len(xs) + 10 target(rv64im) }\n";
    let br_p = tmp.join("br_s.wrela");
    fs::write(&br_p, br_src).unwrap();
    let checked_br = check_file_on_disk(&br_p, &defaults).unwrap();
    let br_stage = tmp.join("br_stage");
    fs::create_dir_all(&br_stage).unwrap();
    let (beh_br, _, _) = stage_checked_tlvs(&br_stage, &checked_br);
    let mut dep_br_w = checked_br.encode_deploy_wire();
    let lin_pat = [15u64, 2, 0, 2, 1, xs_d[0], xs_d[1], xs_d[2], xs_d[3]];
    let lp = find_subslice(&dep_br_w, &lin_pat);
    dep_br_w[lp + 3] = 4;
    dep_br_w[lp + 4] = 2;
    let nc_br_p = tmp.join("nc_brat.tlv");
    write_words_le(&nc_br_p, &dep_br_w);
    let o_ncbr = run_verify_roundtrip(&root, &br_p, &beh_br, &nc_br_p, &[], &[], None, None, None);
    assert!(
        !o_ncbr.status.success(),
        "unreduced rational 4/2 in BTerm MUST fail closed!"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn finding3_cas_before_open_lazy_vocab_scan_and_compose_child_linear_state() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let tmp = fresh_temp_dir("finding3_rules");

    // 1. `--vocab-source <cas_dir>/does_not_exist.wrela` MUST reject `.cas/` BEFORE opening the file!
    let spec_p = root.join("specs/algorithms/search_argmin.wrela");
    let checked = check_file_on_disk(&spec_p, &defaults).unwrap();
    let stage = tmp.join("s1");
    fs::create_dir_all(&stage).unwrap();
    let (beh_p, dep_p, _) = stage_checked_tlvs(&stage, &checked);
    let cas_dir = tmp.join("custom_cas_store"); // intentionally does NOT contain ".cas" in name AND does not exist!
    let missing_in_cas = cas_dir.join("does_not_exist.wrela");
    let out_cas = run_verify_roundtrip(
        &root,
        &spec_p,
        &beh_p,
        &dep_p,
        &[missing_in_cas],
        &[],
        None,
        None,
        Some(&cas_dir),
    );
    assert!(
        !out_cas.status.success(),
        "non-existent vocab under --cas MUST fail closed!"
    );
    let err_cas = String::from_utf8_lossy(&out_cas.stderr);
    assert!(
        err_cas.contains(".cas"),
        "expected .cas rejection BEFORE fs::read, got: {err_cas}"
    );
    assert!(
        !err_cas.contains("No such file"),
        "must reject .cas path BEFORE opening file, got: {err_cas}"
    );

    // 2. Unrelated broken `vocab_broken.wrela` with float literal `3.14` in the same directory
    //    MUST NOT break a spec with ZERO `use vocab`!
    let lazy_dir = tmp.join("lazy_proj");
    fs::create_dir_all(&lazy_dir).unwrap();
    fs::write(
        lazy_dir.join("vocab_broken.wrela"),
        "vocab Broken { param X : U64 = 3.14 }\n",
    )
    .unwrap();
    let clean_p = lazy_dir.join("clean.wrela");
    fs::write(
        &clean_p,
        "spec clean_s { input x : U64 output y : U64 ensure y == x }\n",
    )
    .unwrap();
    let checked_clean = check_file_on_disk(&clean_p, &defaults).unwrap();
    let stage2 = tmp.join("s2");
    fs::create_dir_all(&stage2).unwrap();
    let (beh_c, dep_c, _) = stage_checked_tlvs(&stage2, &checked_clean);
    let out_lazy = run_verify_roundtrip(
        &root,
        &clean_p,
        &beh_c,
        &dep_c,
        &[],
        &[],
        Some(&checked_clean.behavior_id.to_hex()),
        Some(&checked_clean.deploy_id.to_hex()),
        None,
    );
    assert!(
        out_lazy.status.success(),
        "spec with zero use vocab MUST ignore unrelated broken vocab_broken.wrela: {}",
        String::from_utf8_lossy(&out_lazy.stderr)
    );

    // 3. Compose child machine with a `linear` state field (struct NOT itself declared `linear struct`,
    //    NOT in effect/handler signatures!) MUST pass `wrela-spec` + `wrela-admit verify-roundtrip`!
    let comp_p = tmp.join("comp_lin_state.wrela");
    fs::write(
        &comp_p,
        "\
struct Tok { id : U64 }
machine holder {
  state durable tok : linear Tok = Tok { id: 1 }
  on step() -> Result<U64, Reject> {
    next tok = tok
    reply ok(1)
  }
}
compose sys {
  use h : holder
  expose on step() -> h.step()
}
",
    )
    .unwrap();
    let checked_comp = check_file_on_disk(&comp_p, &defaults).unwrap();
    let stage3 = tmp.join("s3");
    fs::create_dir_all(&stage3).unwrap();
    let (beh_comp, dep_comp, ch_comp) = stage_checked_tlvs(&stage3, &checked_comp);
    let out_comp = run_verify_roundtrip(
        &root,
        &comp_p,
        &beh_comp,
        &dep_comp,
        &checked_comp.vocab_source_paths,
        &ch_comp,
        Some(&checked_comp.behavior_id.to_hex()),
        Some(&checked_comp.deploy_id.to_hex()),
        None,
    );
    assert!(
        out_comp.status.success(),
        "compose child machine with linear state field MUST pass roundtrip: {}",
        String::from_utf8_lossy(&out_comp.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}
