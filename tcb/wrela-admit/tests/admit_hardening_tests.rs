//! Tier 0A security hardening regression tests for `wrela-admit`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::canon_roundtrip::*;
use wrela_admit::cas::{CasStore, CostBound, ReceiptBody, ReceiptKind, classify_rv64_niche};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, sha256};

static HARD_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = HARD_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_admit_hardening_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn run_admit(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args(args)
        .output()
        .expect("spawn wrela-admit")
}

/// Generates a minimal valid canonical pure spec + behavior/deploy TLVs for hardening probes.
fn write_canonical_pure_bundle(
    root: &Path,
    dir: &Path,
    tag: &str,
    name: &str,
    ensure_val: u64,
) -> (PathBuf, PathBuf, PathBuf, BehaviorId, DeployId) {
    let beh = CanonBehavior::Pure(CanonPure {
        name: name.into(),
        params: vec![CanonParam {
            name: "x".into(),
            ty: CanonType::U64,
        }],
        ret_ty: CanonType::U64,
        dom: CanonExpr::BoolLit(true),
        accept: CanonExpr::BoolLit(true),
        ensure: CanonExpr::BinOp {
            op: CanonBinOp::Eq,
            lhs: Box::new(CanonExpr::Var("result".into())),
            rhs: Box::new(CanonExpr::U64Lit(ensure_val)),
        },
        tie: CanonTiePolicy::Unique,
    });
    let dep = CanonDeploy {
        checker_version: CANON_CHECKER_VERSION,
        target: "rv64im".into(),
        step_budget: CanonStepBudget {
            lin_num: 4,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 64,
        },
        max_effects: 0,
        max_mem_bytes: 4096,
        memory_mode: CanonMemoryMode::Private,
        extra_constraints: vec![],
    };
    let src = format!(
        "canonical\n\
         pure {name}(x : U64) -> U64 {{\n\
           dom true;\n\
           accept iff true;\n\
           ensure (result == {ensure_val});\n\
           tie unique;\n\
         }}\n\
         deploy {{\n\
           checker_version 1;\n\
           target rv64im;\n\
           budget steps <= 4/1*n + 0*log2(n) + 0*n^2 + 64;\n\
           max_effects <= 0;\n\
           max_mem_bytes <= 4096;\n\
           memory_mode private;\n\
         }}\n"
    );
    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let beh_bytes = encode_beh_tlv(&beh);
    let dep_bytes = encode_dep_tlv(&dep);
    let bid = compute_behavior_id(&defaults, &beh_bytes, &[]);
    let did = compute_deploy_id(bid, &dep_bytes);

    let spec_p = dir.join(format!("{tag}.wrela"));
    let beh_p = dir.join(format!("{tag}_beh.tlv"));
    let dep_p = dir.join(format!("{tag}_dep.tlv"));
    fs::write(&spec_p, src.as_bytes()).unwrap();
    fs::write(&beh_p, &beh_bytes).unwrap();
    fs::write(&dep_p, &dep_bytes).unwrap();
    (spec_p, beh_p, dep_p, bid, did)
}

#[test]
fn hostile_challenge_lean_eval_and_import_lean_blocked_with_zero_host_files() {
    let root = repo_root();
    let tmp = fresh_temp_dir("hostile_ch");
    let marker = tmp.join("HOST_PWNED_MARKER");
    let cas_dir = tmp.join(".cas");

    let evil_ch = tmp.join("EvilChallenge.lean");
    fs::write(
        &evil_ch,
        format!(
            "import Lean\n\
             #eval IO.FS.writeFile \"{}\"{}\n\
             theorem candidate_total_correct : True := sorry\n",
            marker.display(),
            " \"PWNED\""
        ),
    )
    .unwrap();
    let sol = tmp.join("Sol.lean");
    fs::write(&sol, "theorem candidate_total_correct : True := trivial\n").unwrap();
    let bin = tmp.join("p.bin");
    fs::write(&bin, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();

    // 1. try-proof
    let out_tp = run_admit(&[
        "try-proof",
        "--root",
        root.to_str().unwrap(),
        "--challenge-lean",
        evil_ch.to_str().unwrap(),
        "--solution-lean",
        sol.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !out_tp.status.success(),
        "try-proof MUST reject import Lean + #eval in Challenge.lean"
    );
    assert!(!marker.exists(), "try-proof MUST write 0 host files");

    // 2. verify-challenge
    let out_vc = run_admit(&[
        "verify-challenge",
        "--root",
        root.to_str().unwrap(),
        "--challenge-lean",
        evil_ch.to_str().unwrap(),
        "--solution-lean",
        sol.to_str().unwrap(),
        "--defs",
        "",
        "--theorems",
        "candidate_total_correct",
        "--json",
    ]);
    assert!(
        !out_vc.status.success(),
        "verify-challenge MUST reject import Lean + #eval in Challenge.lean"
    );
    assert!(!marker.exists(), "verify-challenge MUST write 0 host files");

    // 3. admit
    let (spec_p, beh_p, dep_p, bid, did) =
        write_canonical_pure_bundle(&root, &tmp, "hostile", "const_zero", 0);
    let out_ad = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        bin.to_str().unwrap(),
        "--cost",
        "0,2,0,0,0,1,0,0",
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        evil_ch.to_str().unwrap(),
        "--solution-lean",
        sol.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !out_ad.status.success(),
        "admit MUST reject import Lean + #eval in Challenge.lean"
    );
    assert!(!marker.exists(), "admit MUST write 0 host files");

    for (tag, snippet) in [
        (
            "hash_check",
            "import WrelaCore.Constitution.Bridge\n#check Nat\ntheorem t : True := sorry\n",
        ),
        (
            "run_cmd",
            "import WrelaCore.Constitution.Bridge\nrun_cmd pure ()\ntheorem t : True := sorry\n",
        ),
        (
            "axiom",
            "import WrelaCore.Constitution.Bridge\naxiom fake : False\ntheorem t : True := sorry\n",
        ),
        (
            "unsafe",
            "import WrelaCore.Constitution.Bridge\nunsafe def bad : Nat := 0\ntheorem t : True := sorry\n",
        ),
        (
            "opaque",
            "import WrelaCore.Constitution.Bridge\nopaque bad : Nat\ntheorem t : True := sorry\n",
        ),
    ] {
        let p = tmp.join(format!("forbid_{tag}.lean"));
        fs::write(&p, snippet).unwrap();
        let o = run_admit(&[
            "try-proof",
            "--root",
            root.to_str().unwrap(),
            "--challenge-lean",
            p.to_str().unwrap(),
            "--solution-lean",
            sol.to_str().unwrap(),
        ]);
        assert!(
            !o.status.success(),
            "try-proof MUST reject forbidden construct '{tag}'"
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn comment_smuggled_true_challenge_and_stage2_cost_ceiling_rejected() {
    let root = repo_root();
    let tmp = fresh_temp_dir("comment_smuggle");
    let cas_dir = tmp.join(".cas");

    let words = [0x3e70_0513u32, 0x0000_8067u32]; // addi x10, x0, 999; ret
    let bin_path = tmp.join("bogus.bin");
    fs::write(&bin_path, encode_program_bytes(&words)).unwrap();
    let (spec_p, beh_p, dep_p, bid, did) =
        write_canonical_pure_bundle(&root, &tmp, "bogus", "bogus", 0);

    let smug_ch = tmp.join("SmuggledChallenge.lean");
    fs::write(
        &smug_ch,
        "import WrelaCore.Core.Canonical\n\
         /- WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Core.Canonical.WithinBudgetRv64 WrelaCore.Core.Canonical.NonVacuous -/\n\
         def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior := sorry\n\
         def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy := sorry\n\
         def candidateWords : List (BitVec 32) := sorry\n\
         def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\
         theorem candidate_words_exact : True := sorry\n\
         theorem candidate_cost_exact : True := sorry\n\
         theorem candidate_total_correct : True := sorry\n\
         theorem candidate_budget_ok : True := sorry\n\
         theorem spec_non_vacuous : True := sorry\n",
    )
    .unwrap();
    let smug_sol = tmp.join("SmuggledSol.lean");
    fs::write(
        &smug_sol,
        "import WrelaCore.Core.Canonical\n\
         def candidateWords : List (BitVec 32) := []\n\
         def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }\n\
         theorem candidate_words_exact : True := trivial\n\
         theorem candidate_cost_exact : True := trivial\n\
         theorem candidate_total_correct : True := trivial\n\
         theorem candidate_budget_ok : True := trivial\n\
         theorem spec_non_vacuous : True := trivial\n",
    )
    .unwrap();

    let out = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        bin_path.to_str().unwrap(),
        "--cost",
        "0,2,0,0,0,1,0,0",
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        smug_ch.to_str().unwrap(),
        "--solution-lean",
        smug_sol.to_str().unwrap(),
    ]);
    assert!(
        !out.status.success(),
        "admit MUST reject comment-smuggled : True Challenge.lean"
    );

    // admit-checker and admit-compiler enforce validate_stage2_cost_ceiling inside Tier 0A!
    let o_chk = run_admit(&[
        "admit-checker",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--bin",
        bin_path.to_str().unwrap(),
        "--cost",
        "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean",
        smug_sol.to_str().unwrap(),
    ]);
    assert!(
        !o_chk.status.success(),
        "admit-checker MUST enforce cost ceiling"
    );
    assert!(String::from_utf8_lossy(&o_chk.stderr).contains("exceeds ceiling"));

    let o_cmp = run_admit(&[
        "admit-compiler",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--bin",
        bin_path.to_str().unwrap(),
        "--cost",
        "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean",
        smug_sol.to_str().unwrap(),
    ]);
    assert!(
        !o_cmp.status.success(),
        "admit-compiler MUST enforce cost ceiling"
    );
    assert!(String::from_utf8_lossy(&o_cmp.stderr).contains("exceeds ceiling"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn install_prooflib_append_rejects_corrupted_parent_receipt_and_blobs() {
    let root = repo_root();
    let tmp = fresh_temp_dir("prooflib_append");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);

    let base_lean = tmp.join("BaseHardLib.lean");
    fs::write(
        &base_lean,
        "import WrelaCore.Constitution.Bridge\nnamespace BaseHardLib\ntheorem add_zero (n : Nat) : n + 0 = n := Nat.add_zero n\nend BaseHardLib\n",
    )
    .unwrap();
    let ext_lean = tmp.join("ExtHardLib.lean");
    fs::write(
        &ext_lean,
        "import WrelaCore.Constitution.Bridge\nimport BaseHardLib\nnamespace ExtHardLib\ntheorem add_zero2 (n : Nat) : n + 0 + 0 = n := by rw [BaseHardLib.add_zero (n + 0), BaseHardLib.add_zero n]\nend ExtHardLib\n",
    )
    .unwrap();

    let inst1 = run_admit(&[
        "install-prooflib",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--name",
        "BaseHardLib",
        "--source",
        base_lean.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        inst1.status.success(),
        "initial install-prooflib must succeed: {}",
        String::from_utf8_lossy(&inst1.stderr)
    );
    let j1 = parse_json(String::from_utf8_lossy(&inst1.stdout).trim()).unwrap();
    let parent_rec = j1.req_str("install_record_digest").unwrap().to_string();
    let parent_rid = Digest::from_hex(j1.req_str("receipt_id").unwrap()).unwrap();
    let pr = cas.get_verified_receipt(parent_rid).unwrap();
    let md = pr.body.stdlib_digest.unwrap();
    let man_json = cas.get_verified_json_object(md).unwrap();
    let m0 = &man_json.req_array("modules").unwrap()[0];
    let olean_d = Digest::from_hex(m0.req_str("olean_digest").unwrap()).unwrap();
    let export_d = Digest::from_hex(m0.req_str("export_digest").unwrap()).unwrap();
    let source_d = Digest::from_hex(m0.req_str("source_digest").unwrap()).unwrap();

    let try_append = || {
        run_admit(&[
            "install-prooflib",
            "--root",
            root.to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--name",
            "ExtHardLib",
            "--source",
            ext_lean.to_str().unwrap(),
            "--append",
            "--expected-parent-record",
            &parent_rec,
            "--json",
        ])
    };

    let op = cas.object_path(olean_d);
    let orig_o = fs::read(&op).unwrap();
    fs::write(&op, b"CORRUPTED_OLEAN").unwrap();
    assert!(!try_append().status.success());
    fs::write(&op, &orig_o).unwrap();

    let ep = cas.object_path(export_d);
    let orig_e = fs::read(&ep).unwrap();
    fs::write(&ep, b"CORRUPTED_EXPORT").unwrap();
    assert!(!try_append().status.success());
    fs::write(&ep, &orig_e).unwrap();

    let cp = cas.object_path(parent_rid);
    let orig_c = fs::read(&cp).unwrap();
    fs::write(&cp, b"CORRUPTED_CANON_RECEIPT").unwrap();
    assert!(!try_append().status.success());
    fs::write(&cp, &orig_c).unwrap();

    let sp = cas.object_path(source_d);
    let orig_s = fs::read(&sp).unwrap();
    fs::remove_file(&sp).unwrap();
    assert!(!try_append().status.success());
    fs::write(&sp, &orig_s).unwrap();

    let ok2 = try_append();
    assert!(
        ok2.status.success(),
        "clean install-prooflib --append must succeed: {}",
        String::from_utf8_lossy(&ok2.stderr)
    );
    let j2 = parse_json(String::from_utf8_lossy(&ok2.stdout).trim()).unwrap();
    assert_eq!(j2.get("module_count").and_then(JsonValue::as_u64), Some(2));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn interpolated_string_lexer_bypass_and_guard_rejected() {
    let root = repo_root();
    let tmp = fresh_temp_dir("interp_lexer");
    let marker = tmp.join("INTERP_PWNED");

    let benign_ch = tmp.join("BenignCh.lean");
    fs::write(
        &benign_ch,
        "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := by sorry\n",
    )
    .unwrap();
    let benign_sol = tmp.join("BenignSol.lean");
    fs::write(
        &benign_sol,
        "import WrelaCore.Constitution.Bridge\ndef benignMsg : String := s!\"ok {1 + 2}\"\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := rfl\n",
    )
    .unwrap();

    let ok_tp = run_admit(&[
        "try-proof",
        "--root",
        root.to_str().unwrap(),
        "--challenge-lean",
        benign_ch.to_str().unwrap(),
        "--solution-lean",
        benign_sol.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        ok_tp.status.success(),
        "benign s! in Solution.lean failed: {}",
        String::from_utf8_lossy(&ok_tp.stderr)
    );
    assert_eq!(
        parse_json(String::from_utf8_lossy(&ok_tp.stdout).trim())
            .unwrap()
            .get("ok"),
        Some(&JsonValue::Bool(true))
    );

    let interp_eval = format!(
        "import WrelaCore.Constitution.Bridge\n\
         def smuggle : String := s!\"{{\"\\\"\" }}\"\n\
         #eval IO.FS.writeFile \"{}\" \"PWNED\"\n\
         -- \"\n\
         def target_prop : Prop := 1 + 1 = 2\n\
         theorem candidate_total_correct : target_prop := rfl\n",
        marker.display()
    );
    let spaced_interp_eval = format!(
        "import WrelaCore.Constitution.Bridge\n\
         def smuggle : String := s! \"{{\"\\\"\" }}\"\n\
         #eval IO.FS.writeFile \"{}\" \"PWNED\"\n\
         -- \"\n\
         def target_prop : Prop := 1 + 1 = 2\n\
         theorem candidate_total_correct : target_prop := rfl\n",
        marker.display()
    );
    let dbg_trace_eval = format!(
        "import WrelaCore.Constitution.Bridge\n\
         def smuggle : Nat := dbg_trace \"{{\"\\\"\" }}\"; 1\n\
         #eval IO.FS.writeFile \"{}\" \"PWNED\"\n\
         -- \"\n\
         def target_prop : Prop := 1 + 1 = 2\n\
         theorem candidate_total_correct : target_prop := rfl\n",
        marker.display()
    );
    let guard_src = "import WrelaCore.Constitution.Bridge\n#guard true\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := rfl\n".to_string();
    let run_tac_src = "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := by run_tac pure ()\n".to_string();

    for (tag, payload) in [
        ("interp_eval", &interp_eval),
        ("spaced_interp_eval", &spaced_interp_eval),
        ("dbg_trace_eval", &dbg_trace_eval),
        ("hash_guard", &guard_src),
        ("run_tac", &run_tac_src),
    ] {
        let p = tmp.join(format!("Evil_{tag}.lean"));
        fs::write(&p, payload).unwrap();

        let tp_s = run_admit(&[
            "try-proof",
            "--root",
            root.to_str().unwrap(),
            "--challenge-lean",
            benign_ch.to_str().unwrap(),
            "--solution-lean",
            p.to_str().unwrap(),
            "--json",
        ]);
        let tp_s_rej = !tp_s.status.success()
            || parse_json(String::from_utf8_lossy(&tp_s.stdout).trim())
                .ok()
                .and_then(|v| v.get("ok").and_then(JsonValue::as_bool))
                == Some(false);
        assert!(tp_s_rej, "try-proof MUST reject '{tag}' in Solution.lean");

        let tp_c = run_admit(&[
            "try-proof",
            "--root",
            root.to_str().unwrap(),
            "--challenge-lean",
            p.to_str().unwrap(),
            "--solution-lean",
            benign_sol.to_str().unwrap(),
            "--json",
        ]);
        assert!(!tp_c.status.success());

        let vc_c = run_admit(&[
            "verify-challenge",
            "--root",
            root.to_str().unwrap(),
            "--challenge-lean",
            p.to_str().unwrap(),
            "--solution-lean",
            benign_sol.to_str().unwrap(),
            "--defs",
            "target_prop",
            "--theorems",
            "candidate_total_correct",
            "--json",
        ]);
        assert!(!vc_c.status.success());

        let vc_s = run_admit(&[
            "verify-challenge",
            "--root",
            root.to_str().unwrap(),
            "--challenge-lean",
            benign_ch.to_str().unwrap(),
            "--solution-lean",
            p.to_str().unwrap(),
            "--defs",
            "target_prop",
            "--theorems",
            "candidate_total_correct",
            "--json",
        ]);
        assert!(!vc_s.status.success());

        let mod_name = format!("EvilStd_{tag}");
        let vs = run_admit(&[
            "verify-stdlib",
            "--root",
            root.to_str().unwrap(),
            "--name",
            &mod_name,
            "--source",
            p.to_str().unwrap(),
            "--json",
        ]);
        assert!(!vs.status.success());
    }
    assert!(
        !marker.exists(),
        "smuggled #eval MUST never write host files"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn inverted_size_range_and_unverified_oob_blob_and_missing_tlv_rejected() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let tmp = fresh_temp_dir("oob_and_range");
    let cas_dir = tmp.join(".cas");

    let words = [0x0000_0513u32, 0x0000_8067u32];
    let bin_bytes = encode_program_bytes(&words);
    let bin_p = tmp.join("p.bin");
    fs::write(&bin_p, &bin_bytes).unwrap();
    let (spec_p, beh_p, dep_p, bid, did) =
        write_canonical_pure_bundle(&root, &tmp, "oob", "const_zero", 0);
    let cost = CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0);

    // 1. ReceiptBody::from_json rejects inverted min_n > representative_n!
    let bad_body = ReceiptBody {
        schema_version: 1,
        kind: ReceiptKind::AppAdmission,
        behavior_id: Some(bid),
        deploy_id: Some(did),
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        target_modules: Vec::new(),
        checker_mode: "root".into(),
        sandboxed: true,
        spec_digest: Some(sha256(b"spec")),
        bin_digest: sha256(&bin_bytes),
        challenge_export_digest: None,
        proof_export_digest: None,
        solution_source_digest: None,
        stdlib_digest: None,
        cost_bound: cost,
        min_n: 100,
        representative_n: 1,
        representative_cost: cost.eval(1),
        code_bytes: bin_bytes.len() as u64,
        composition_style: wrela_admit::cas::CompositionStyle::Standalone,
        niche: classify_rv64_niche(
            &words,
            false,
            wrela_admit::cas::CompositionStyle::Standalone,
        ),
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
        source_authority: None,
        checker_version: None,
        authored_provenance: None,
    };
    assert!(
        ReceiptBody::from_json(&bad_body.to_json()).is_err(),
        "ReceiptBody::from_json MUST reject min_n > representative_n"
    );

    let garbage = tmp.join("garbage_oob.bin");
    fs::write(
        &garbage,
        b"UNVERIFIED_ARBITRARY_JUNK_BLOB_FOR_CAS_POLLUTION",
    )
    .unwrap();
    let wrong_digest = sha256(b"not_the_garbage_blob").to_hex();
    let ch_p = tmp.join("Ch.lean");
    let sol_p = tmp.join("Sol.lean");
    fs::write(&ch_p, "import WrelaCore.Core.Canonical\n").unwrap();
    fs::write(&sol_p, "import WrelaCore.Core.Canonical\n").unwrap();

    // 2. Inverted --min-n 100 --rep-n 1 rejected by admit!
    let inv = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        bin_p.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--min-n",
        "100",
        "--rep-n",
        "1",
        "--challenge-lean",
        ch_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(!inv.status.success());

    // 3. admit with --stdlib-oob-blob and NO --stdlib-digest -> REJECTED!
    let a1 = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        bin_p.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        ch_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--stdlib-oob-blob",
        garbage.to_str().unwrap(),
    ]);
    assert!(!a1.status.success());

    // 4. admit with --stdlib-oob-blob and mismatched --stdlib-digest -> REJECTED!
    let a2 = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        bin_p.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        ch_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--stdlib-digest",
        &wrong_digest,
        "--stdlib-oob-blob",
        garbage.to_str().unwrap(),
    ]);
    assert!(!a2.status.success());

    // 5. Omitting --behavior-tlv fails closed on admit!
    let miss_ad = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--bin",
        bin_p.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        ch_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(!miss_ad.status.success());
    assert!(
        !cas_dir.join("objects").exists(),
        "rejected probes MUST write zero objects into .cas/"
    );

    let _ = fs::remove_dir_all(&tmp);
}
