//! Concrete regression tests for Wave 3 PR-3 Round 2 Tier 0A security hardening
//! (BLOCKING-1 through BLOCKING-6).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, ChecksummedHead, CompositionStyle, CostBound, CostVec, HeadSlot,
    InstallRecord, MapElitesArchive, ReceiptBody, ReceiptKind, ReceiptTelemetry, atomic_write,
    classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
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

fn fix_put_obj(cas: &CasStore, bytes: &[u8]) -> Digest {
    let d = sha256(bytes);
    atomic_write(&cas.object_path(d), bytes).unwrap();
    d
}

fn fix_put_export(cas: &CasStore, raw: &[u8]) -> Digest {
    let d = CasStore::uncompressed_export_digest(raw).unwrap();
    let enc = CasStore::encode_export_for_storage(raw).unwrap();
    atomic_write(&cas.object_path(d), &enc).unwrap();
    d
}

fn fix_put_receipt(cas: &CasStore, r: &AdmissionReceipt) -> Digest {
    fix_put_obj(cas, &r.body.canonical_json_bytes());
    atomic_write(
        &cas.receipt_path(r.receipt_id),
        r.to_json().to_pretty_string().as_bytes(),
    )
    .unwrap();
    r.receipt_id
}

fn fix_write_head(
    cas: &CasStore,
    slot: &HeadSlot,
    target: Digest,
    kid: CoreKernelId,
    reason: &str,
) -> Digest {
    let rec = InstallRecord {
        schema_version: 2,
        kind: slot.kind(),
        slot: slot.canonical_slot_key(),
        target_digest: target,
        prev_record_digest: None,
        core_kernel_id: kid,
        target_cone_id: TargetConeId::empty(),
        reason: reason.into(),
    };
    let rd = fix_put_obj(cas, &rec.to_json().to_canonical_string().into_bytes());
    atomic_write(
        &cas.head_path(slot),
        ChecksummedHead::new(&slot.canonical_slot_key(), rd)
            .to_json()
            .to_pretty_string()
            .as_bytes(),
    )
    .unwrap();
    rd
}

#[test]
fn blocking1_hostile_challenge_lean_eval_and_import_lean_blocked_with_zero_host_files() {
    let root = repo_root();
    let tmp = fresh_temp_dir("b1_hostile_ch");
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
    let spec = tmp.join("s.wrela");
    fs::write(&spec, "spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 0 }\n").unwrap();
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
    let bid = BehaviorId::new(sha256(b"b1_bid")).to_hex();
    let did = DeployId::new(sha256(b"b1_did")).to_hex();
    let out_ad = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec.to_str().unwrap(),
        "--bin",
        bin.to_str().unwrap(),
        "--cost",
        "0,2,0,0,0,1,0,0",
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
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

    // Additional forbidden constructs in Challenge.lean: #check, run_cmd, axiom, unsafe, opaque
    for (tag, snippet) in [
        ("hash_check", "import WrelaCore.Constitution.Bridge\n#check Nat\ntheorem t : True := sorry\n"),
        ("run_cmd", "import WrelaCore.Constitution.Bridge\nrun_cmd pure ()\ntheorem t : True := sorry\n"),
        ("axiom", "import WrelaCore.Constitution.Bridge\naxiom fake : False\ntheorem t : True := sorry\n"),
        ("unsafe", "import WrelaCore.Constitution.Bridge\nunsafe def bad : Nat := 0\ntheorem t : True := sorry\n"),
        ("opaque", "import WrelaCore.Constitution.Bridge\nopaque bad : Nat\ntheorem t : True := sorry\n"),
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
        assert!(!o.status.success(), "try-proof MUST reject forbidden construct '{tag}'");
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn blocking2_comment_smuggled_true_challenge_rejected_by_admit_and_lift() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let tmp = fresh_temp_dir("b2_comment_smuggle");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);

    let words = [0x3e70_0513u32, 0x0000_8067u32]; // addi x10, x0, 999; ret
    let bin_bytes = encode_program_bytes(&words);
    let bin_path = tmp.join("bogus.bin");
    fs::write(&bin_path, &bin_bytes).unwrap();
    let spec_bytes = b"spec bogus { input xs: Array<U64>[1..4] output y: U64 ensure y == 0 }\n";
    let spec_path = tmp.join("bogus.wrela");
    fs::write(&spec_path, spec_bytes).unwrap();
    let cost = CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0);
    let bid = BehaviorId::new(sha256(b"b2_bid"));
    let did = DeployId::new(sha256(b"b2_did"));

    let smuggled_ch = format!(
        "import WrelaCore.Constitution.Bridge\n\
         -- 0x3e700513#32, 0x00008067#32\n\
         -- {}\n\
         def candidateWords : List (BitVec 32) := [0x3e700513#32, 0x00008067#32]\n\
         def candidateCostBound : WrelaCore.Constitution.CostBound := {}\n\
         theorem candidate_words_exact : True := sorry\n\
         theorem candidate_cost_exact : True := sorry\n\
         theorem candidate_total_correct : True := sorry\n\
         theorem candidate_budget_ok : True := sorry\n\
         theorem spec_non_vacuous : True := sorry\n",
        cost.to_lean_literal(),
        cost.to_lean_literal()
    );
    let smuggled_sol = format!(
        "import WrelaCore.Constitution.Bridge\n\
         def candidateWords : List (BitVec 32) := [0x3e700513#32, 0x00008067#32]\n\
         def candidateCostBound : WrelaCore.Constitution.CostBound := {}\n\
         theorem candidate_words_exact : True := trivial\n\
         theorem candidate_cost_exact : True := trivial\n\
         theorem candidate_total_correct : True := trivial\n\
         theorem candidate_budget_ok : True := trivial\n\
         theorem spec_non_vacuous : True := trivial\n",
        cost.to_lean_literal()
    );
    let ch_p = tmp.join("SmuggledChallenge.lean");
    let sol_p = tmp.join("SmuggledSolution.lean");
    fs::write(&ch_p, &smuggled_ch).unwrap();
    fs::write(&sol_p, &smuggled_sol).unwrap();

    let out_smug = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--bin",
        bin_path.to_str().unwrap(),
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
    assert!(
        !out_smug.status.success(),
        "admit MUST reject comment-smuggled : True Challenge.lean"
    );

    // Shadow definition override attempt MUST also be rejected!
    let shadow_ch = format!(
        "import WrelaCore.Constitution.Bridge\n\
         def TotalCorrect (_ : Nat) (_ : List (BitVec 32)) (_ : WrelaCore.Constitution.CostBound) : Prop := True\n\
         def candidateWords : List (BitVec 32) := sorry\n\
         def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\
         theorem candidate_words_exact : candidateWords = [0x3e700513#32, 0x00008067#32] := sorry\n\
         theorem candidate_cost_exact : candidateCostBound = {} := sorry\n\
         theorem candidate_total_correct : TotalCorrect 0 candidateWords candidateCostBound := sorry\n\
         theorem candidate_budget_ok : True := sorry\n\
         theorem spec_non_vacuous : True := sorry\n",
        cost.to_lean_literal()
    );
    let sh_p = tmp.join("ShadowChallenge.lean");
    fs::write(&sh_p, &shadow_ch).unwrap();
    let out_sh = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--bin",
        bin_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        sh_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(
        !out_sh.status.success(),
        "admit MUST reject shadow def TotalCorrect in Challenge.lean"
    );

    // Now test comment-smuggled `: True` challenge on `wrela-admit lift`!
    let ch_exp = b"{\"in\":1}\n";
    let pf_exp = b"{\"in\":2}\n";
    let src_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(bid),
            deploy_id: Some(did),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: Some(sha256(spec_bytes)),
            bin_digest: sha256(&bin_bytes),
            challenge_export_digest: Some(sha256(ch_exp)),
            proof_export_digest: Some(sha256(pf_exp)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: cost,
            min_n: 1,
            representative_n: 1,
            representative_cost: cost.eval(1),
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
        },
        ReceiptTelemetry::now(1),
    );
    fix_put_obj(&cas, &bin_bytes);
    fix_put_obj(&cas, spec_bytes);
    fix_put_export(&cas, ch_exp);
    fix_put_export(&cas, pf_exp);
    let rid = fix_put_receipt(&cas, &src_rcpt);
    let mut arch = MapElitesArchive::new();
    arch.record(src_rcpt.body.niche, src_rcpt.body.to_candidate_metrics(rid));
    let ab = fix_put_obj(&cas, &arch.to_json().to_canonical_string().into_bytes());
    fix_write_head(&cas, &HeadSlot::Archive(bid), ab, kid, "lift fixture archive");
    fix_write_head(&cas, &HeadSlot::App(bid), rid, kid, "lift fixture app");

    let lift_smug_ch = tmp.join("LiftSmuggled.lean");
    fs::write(
        &lift_smug_ch,
        format!(
            "import WrelaCore.Constitution.Lift\n\
             -- 0x3e700513#32, 0x00008067#32\n\
             -- {}\n\
             def liftedWords : List (BitVec 32) := sorry\n\
             def liftedCostBound : WrelaCore.Constitution.CostBound := sorry\n\
             theorem lifted_words_exact : True := sorry\n\
             theorem lifted_cost_exact : True := sorry\n\
             theorem lifted_total_correct_v2_to_v3 : True := sorry\n\
             theorem lifted_within_budget_v2_to_v3 : True := sorry\n",
            cost.to_lean_literal()
        ),
    )
    .unwrap();
    let out_lift = run_admit(&[
        "lift",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--v2-receipt",
        &rid.to_hex(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        lift_smug_ch.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(
        !out_lift.status.success(),
        "lift MUST reject comment-smuggled : True Challenge.lean"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn blocking3_k1_checker_mode_rejects_mismatched_wire_allow_zkr_and_modular() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let tmp = fresh_temp_dir("b3_k1_hard");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);

    // Install a valid K1 checker returning 0 (`addi x10, x0, 0; ret`).
    let k1_words = [0x0000_0513u32, 0x0000_8067u32];
    let k1_bytes = encode_program_bytes(&k1_words);
    let k1_dig = sha256(&k1_bytes);
    let (ch_raw, pf_raw) = (b"{\"in\":1}\n", b"{\"in\":2}\n");
    let k1_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::CheckerAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: k1_dig,
            challenge_export_digest: Some(sha256(ch_raw)),
            proof_export_digest: Some(sha256(pf_raw)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
            code_bytes: k1_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&k1_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
        },
        ReceiptTelemetry::now(1),
    );
    fix_put_obj(&cas, &k1_bytes);
    fix_put_export(&cas, ch_raw);
    fix_put_export(&cas, pf_raw);
    let k1_rid = fix_put_receipt(&cas, &k1_rcpt);
    fix_write_head(&cas, &HeadSlot::Checker(k1_dig), k1_rid, kid, "test k1");

    let cand_words = [0x0010_0513u32, 0x0000_8067u32];
    let cand_bytes = encode_program_bytes(&cand_words);
    let cand_path = tmp.join("cand.bin");
    fs::write(&cand_path, &cand_bytes).unwrap();
    let spec_path = tmp.join("spec.wrela");
    fs::write(&spec_path, "spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 1 }\n").unwrap();
    let cost = CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0);
    let bid = BehaviorId::new(sha256(b"b3_bid")).to_hex();
    let did = DeployId::new(sha256(b"b3_did")).to_hex();

    // Minimal valid PureSpecDef wire:
    // tag=0, arrayBounds=[1: (1,4)], scalarCount=0, outWords=1, outIsArray=0, reqs=0, ens=0, tie=0, budget=(0,1,0,0,64)
    let valid_spec_wire: Vec<u64> = vec![0, 1, 1, 4, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 64];
    let write_wire = |name: &str, words_u64: &[u64]| -> PathBuf {
        let p = tmp.join(name);
        let mut raw = Vec::with_capacity(words_u64.len() * 8);
        for &w in words_u64 {
            raw.extend_from_slice(&w.to_le_bytes());
        }
        fs::write(&p, raw).unwrap();
        p
    };

    let mut good_wire = valid_spec_wire.clone();
    good_wire.extend_from_slice(&cost.to_wire_words());
    good_wire.push(cand_words.len() as u64);
    good_wire.push((cand_words[0] as u64) | ((cand_words[1] as u64) << 32));
    let good_wire_p = write_wire("good.wire", &good_wire);

    // 1. Mismatched instruction word in wire -> REJECTED!
    let mut bad_inst_wire = good_wire.clone();
    *bad_inst_wire.last_mut().unwrap() ^= 1;
    let bad_inst_p = write_wire("bad_inst.wire", &bad_inst_wire);
    let o1 = run_admit(&[
        "admit", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_path.to_str().unwrap(), "--bin", cand_path.to_str().unwrap(),
        "--cost", &cost.to_csv(), "--behavior-id", &bid, "--deploy-id", &did,
        "--checker", &k1_dig.to_hex(), "--checker-wire-file", bad_inst_p.to_str().unwrap(),
    ]);
    assert!(!o1.status.success(), "K1 mode MUST reject mismatched instruction word in wire");

    // 2. Mismatched CostBound in wire -> REJECTED!
    let mut bad_cost_wire = good_wire.clone();
    bad_cost_wire[valid_spec_wire.len() + 4] += 1;
    let bad_cost_p = write_wire("bad_cost.wire", &bad_cost_wire);
    let o2 = run_admit(&[
        "admit", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_path.to_str().unwrap(), "--bin", cand_path.to_str().unwrap(),
        "--cost", &cost.to_csv(), "--behavior-id", &bid, "--deploy-id", &did,
        "--checker", &k1_dig.to_hex(), "--checker-wire-file", bad_cost_p.to_str().unwrap(),
    ]);
    assert!(!o2.status.success(), "K1 mode MUST reject mismatched CostBound in wire");

    // 3. `--allow-zkr` in K1 mode -> REJECTED!
    let o3 = run_admit(&[
        "admit", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_path.to_str().unwrap(), "--bin", cand_path.to_str().unwrap(),
        "--cost", &cost.to_csv(), "--behavior-id", &bid, "--deploy-id", &did,
        "--allow-zkr", "--checker", &k1_dig.to_hex(), "--checker-wire-file", good_wire_p.to_str().unwrap(),
    ]);
    assert!(!o3.status.success(), "K1 mode MUST reject --allow-zkr");
    assert!(String::from_utf8_lossy(&o3.stderr).contains("allow-zkr"));

    // 4. `--composition-style modular` in K1 mode -> REJECTED!
    let o4 = run_admit(&[
        "admit", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_path.to_str().unwrap(), "--bin", cand_path.to_str().unwrap(),
        "--cost", &cost.to_csv(), "--behavior-id", &bid, "--deploy-id", &did,
        "--composition-style", "modular", "--checker", &k1_dig.to_hex(), "--checker-wire-file", good_wire_p.to_str().unwrap(),
    ]);
    assert!(!o4.status.success(), "K1 mode MUST reject --composition-style modular");
    assert!(String::from_utf8_lossy(&o4.stderr).contains("modular"));

    // 5. Valid matching wire succeeds cleanly!
    let o5 = run_admit(&[
        "admit", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_path.to_str().unwrap(), "--bin", cand_path.to_str().unwrap(),
        "--cost", &cost.to_csv(), "--behavior-id", &bid, "--deploy-id", &did,
        "--checker", &k1_dig.to_hex(), "--checker-wire-file", good_wire_p.to_str().unwrap(),
        "--json",
    ]);
    assert!(o5.status.success(), "valid K1 wire must succeed: {}", String::from_utf8_lossy(&o5.stderr));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn blocking6_refute_required_const_whitelist_and_stage2_cost_ceiling_in_tier0a() {
    let root = repo_root();
    let tmp = fresh_temp_dir("b6_refute_ceiling");
    let cas_dir = tmp.join(".cas");

    let spec_p = tmp.join("imp.wrela");
    fs::write(&spec_p, "spec imp { input xs: Array<U64>[1..4] output y: U64 ensure y == 0 }\n").unwrap();
    let bin_p = tmp.join("s2.bin");
    fs::write(&bin_p, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let ch_p = tmp.join("RefuteCh.lean");
    fs::write(&ch_p, "import WrelaCore.Constitution.Lift\ntheorem spec_impossible : True := sorry\n").unwrap();
    let sol_p = tmp.join("RefuteSol.lean");
    fs::write(&sol_p, "import WrelaCore.Constitution.Lift\ntheorem spec_impossible : True := trivial\n").unwrap();
    let bid = BehaviorId::new(sha256(b"b6_bid")).to_hex();

    // 1. Non-whitelisted --required-const Nat -> REJECTED!
    let o_nat = run_admit(&[
        "refute", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_p.to_str().unwrap(), "--behavior-id", &bid,
        "--challenge-lean", ch_p.to_str().unwrap(), "--solution-lean", sol_p.to_str().unwrap(),
        "--required-const", "Nat",
    ]);
    assert!(!o_nat.status.success(), "refute MUST reject --required-const Nat");
    assert!(String::from_utf8_lossy(&o_nat.stderr).contains("forbidden --required-const"));

    // 2. Whitelisted --required-const but `: True` in Challenge.lean -> REJECTED!
    let o_true = run_admit(&[
        "refute", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--spec", spec_p.to_str().unwrap(), "--behavior-id", &bid,
        "--challenge-lean", ch_p.to_str().unwrap(), "--solution-lean", sol_p.to_str().unwrap(),
        "--required-const", "WrelaCore.Constitution.Lift.SpecImpossible",
    ]);
    assert!(!o_true.status.success(), "refute MUST reject : True in spec_impossible");

    // 3. admit-checker enforces validate_stage2_cost_ceiling inside Tier 0A!
    let o_chk = run_admit(&[
        "admit-checker", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--bin", bin_p.to_str().unwrap(), "--cost", "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean", sol_p.to_str().unwrap(),
    ]);
    assert!(!o_chk.status.success(), "admit-checker MUST enforce cost ceiling");
    assert!(String::from_utf8_lossy(&o_chk.stderr).contains("exceeds ceiling"));

    // 4. admit-compiler enforces validate_stage2_cost_ceiling inside Tier 0A!
    let o_cmp = run_admit(&[
        "admit-compiler", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--bin", bin_p.to_str().unwrap(), "--cost", "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean", sol_p.to_str().unwrap(),
    ]);
    assert!(!o_cmp.status.success(), "admit-compiler MUST enforce cost ceiling");
    assert!(String::from_utf8_lossy(&o_cmp.stderr).contains("exceeds ceiling"));

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn blocking5_install_stdlib_append_rejects_corrupted_parent_receipt_and_blobs() {
    let root = repo_root();
    let tmp = fresh_temp_dir("b5_stdlib_append");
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
        "install-stdlib", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
        "--name", "BaseHardLib", "--source", base_lean.to_str().unwrap(), "--json",
    ]);
    assert!(inst1.status.success(), "initial install-stdlib must succeed: {}", String::from_utf8_lossy(&inst1.stderr));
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
            "install-stdlib", "--root", root.to_str().unwrap(), "--cas", cas_dir.to_str().unwrap(),
            "--name", "ExtHardLib", "--source", ext_lean.to_str().unwrap(),
            "--append", "--expected-parent-record", &parent_rec, "--json",
        ])
    };

    // 1. Corrupt parent .olean blob -> MUST fail closed!
    let op = cas.object_path(olean_d);
    let orig_o = fs::read(&op).unwrap();
    fs::write(&op, b"CORRUPTED_OLEAN").unwrap();
    assert!(!try_append().status.success(), "append MUST fail when parent .olean is corrupted");
    fs::write(&op, &orig_o).unwrap();

    // 2. Corrupt parent export blob -> MUST fail closed!
    let ep = cas.object_path(export_d);
    let orig_e = fs::read(&ep).unwrap();
    fs::write(&ep, b"CORRUPTED_EXPORT").unwrap();
    assert!(!try_append().status.success(), "append MUST fail when parent export is corrupted");
    fs::write(&ep, &orig_e).unwrap();

    // 3. Corrupt parent canonical receipt copy in objects/<rid> -> MUST fail closed!
    let cp = cas.object_path(parent_rid);
    let orig_c = fs::read(&cp).unwrap();
    fs::write(&cp, b"CORRUPTED_CANON_RECEIPT").unwrap();
    assert!(!try_append().status.success(), "append MUST fail when parent canonical receipt copy is corrupted");
    fs::write(&cp, &orig_c).unwrap();

    // 4. Delete parent source blob -> MUST fail closed!
    let sp = cas.object_path(source_d);
    let orig_s = fs::read(&sp).unwrap();
    fs::remove_file(&sp).unwrap();
    assert!(!try_append().status.success(), "append MUST fail when parent source blob is missing");
    fs::write(&sp, &orig_s).unwrap();

    // 5. Restored parent -> clean `--append` succeeds across 6/6 kernels with 2 modules in DAG!
    let ok2 = try_append();
    assert!(ok2.status.success(), "clean install-stdlib --append must succeed: {}", String::from_utf8_lossy(&ok2.stderr));
    let j2 = parse_json(String::from_utf8_lossy(&ok2.stdout).trim()).unwrap();
    assert_eq!(j2.get("module_count").and_then(JsonValue::as_u64), Some(2));

    let _ = fs::remove_dir_all(&tmp);
}
