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
use wrela_admit::sha256::{BehaviorId, DeployId, Digest, Hasher, sha256};

fn push_h256(out: &mut Vec<u64>, s: &str) {
    let b = sha256(s.as_bytes());
    let raw = b.as_bytes();
    for k in 0..4 {
        out.push(u64::from_le_bytes(
            raw[k * 8..(k + 1) * 8].try_into().unwrap(),
        ));
    }
}

/// Pure-Rust TLV generator for minimal test specs:
/// `spec <name> { [input xs: Array<U64>[1..max_len]] output y: U64 ensure y == <val> }`
fn write_simple_pure_tlvs(
    root: &Path,
    dir: &Path,
    tag: &str,
    name: &str,
    arr_max: Option<u64>,
    ensure_val: u64,
) -> (PathBuf, PathBuf, BehaviorId, DeployId) {
    let mut item = vec![3u64];
    push_h256(&mut item, name);
    item.push(0); // vocab_uses
    item.push(0); // params
    if let Some(mx) = arr_max {
        item.push(1); // 1 input
        push_h256(&mut item, "xs");
        item.extend([0, 10, 0, 0, 0, 1, 0, mx]); // Array<U64>[1..mx]
    } else {
        item.push(0); // 0 inputs
    }
    item.push(0); // entropies
    item.push(1); // 1 output
    push_h256(&mut item, "y");
    item.extend([0, 0]); // U64
    item.push(0); // requires
    item.push(1); // 1 ensure: y == ensure_val
    item.extend([57, 4, 3]);
    push_h256(&mut item, "y");
    item.extend([0, ensure_val]);
    item.push(0); // hypers
    item.push(0); // tie any

    let mut beh = vec![3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, item.len() as u64];
    beh.extend(item);
    let beh_bytes: Vec<u8> = beh.iter().flat_map(|w| w.to_le_bytes()).collect();
    // Default pure deploy wire: Tag 0 (64,1,0,0,256), Tag 1 (0), inline=0, deploys=0
    let dep: Vec<u64> = vec![0, 64, 1, 0, 0, 256, 1, 0, 0, 0];
    let dep_bytes: Vec<u8> = dep.iter().flat_map(|w| w.to_le_bytes()).collect();

    let defaults = fs::read(root.join("wrela").join("defaults.wrela")).unwrap();
    let mut hb = Hasher::new();
    hb.update_domain("wrela.behavior.v3");
    hb.update_len_prefixed(&defaults);
    hb.update_len_prefixed(&beh_bytes);
    let bid = BehaviorId::new(hb.finalize());

    let mut hd = Hasher::new();
    hd.update_domain("wrela.deploy.v3");
    hd.update_len_prefixed(bid.as_bytes());
    hd.update_len_prefixed(&dep_bytes[..64]); // v2-only 8-word prefix
    let did = DeployId::new(hd.finalize());

    let beh_p = dir.join(format!("{tag}_beh.tlv"));
    let dep_p = dir.join(format!("{tag}_dep.tlv"));
    fs::write(&beh_p, &beh_bytes).unwrap();
    fs::write(&dep_p, &dep_bytes).unwrap();
    (beh_p, dep_p, bid, did)
}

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
    fs::write(
        &spec,
        "spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 0 }\n",
    )
    .unwrap();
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
    let (beh_p, dep_p, bid_v, did_v) = write_simple_pure_tlvs(&root, &tmp, "b1", "s", Some(4), 0);
    let (bid, did) = (bid_v.to_hex(), did_v.to_hex());
    let out_ad = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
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
    let (beh_p, dep_p, bid, did) = write_simple_pure_tlvs(&root, &tmp, "b2", "bogus", Some(4), 0);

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
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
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
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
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
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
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
    fix_write_head(
        &cas,
        &HeadSlot::Archive(bid),
        ab,
        kid,
        "lift fixture archive",
    );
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
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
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
            representative_cost: CostVec {
                alu: 2,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: k1_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&k1_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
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
    fs::write(
        &spec_path,
        "spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 1 }\n",
    )
    .unwrap();
    let cost = CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0);
    let (beh_p, dep_p, bid_v, did_v) = write_simple_pure_tlvs(&root, &tmp, "b3", "s", Some(4), 1);
    let (bid, did) = (bid_v.to_hex(), did_v.to_hex());

    // Exact PureSpecDef wire matching `spec s { input xs: Array<U64>[1..4] output y: U64 ensure y == 1 }`:
    // tag=0, arrayBounds=[1:(1,4)], scalarCount=0, outWords=1, outIsArray=0, reqs=0,
    // ens=[1: Cmp(Eq=0, OutWord(0), Lit(1))], tie=0, budget=(64,1,0,0,256)
    let valid_spec_wire: Vec<u64> = vec![
        0, 1, 1, 4, 0, 1, 0, 0, 1, 2, 0, 4, 0, 0, 1, 0, 64, 1, 0, 0, 256,
    ];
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
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        bad_inst_p.to_str().unwrap(),
    ]);
    assert!(
        !o1.status.success(),
        "K1 mode MUST reject mismatched instruction word in wire"
    );

    // 2. Mismatched CostBound in wire -> REJECTED!
    let mut bad_cost_wire = good_wire.clone();
    bad_cost_wire[valid_spec_wire.len() + 4] += 1;
    let bad_cost_p = write_wire("bad_cost.wire", &bad_cost_wire);
    let o2 = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        bad_cost_p.to_str().unwrap(),
    ]);
    assert!(
        !o2.status.success(),
        "K1 mode MUST reject mismatched CostBound in wire"
    );

    // 2b. Syntactically valid DIFFERENT WrelaSpec prefix in wire (ensures = [] vs ensure y == 1) -> REJECTED!
    let mut bad_spec_wire: Vec<u64> = vec![0, 1, 1, 4, 0, 1, 0, 0, 0, 0, 64, 1, 0, 0, 256];
    bad_spec_wire.extend_from_slice(&cost.to_wire_words());
    bad_spec_wire.push(cand_words.len() as u64);
    bad_spec_wire.push((cand_words[0] as u64) | ((cand_words[1] as u64) << 32));
    let bad_spec_p = write_wire("bad_spec.wire", &bad_spec_wire);
    let o2b = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        bad_spec_p.to_str().unwrap(),
    ]);
    assert!(
        !o2b.status.success(),
        "K1 mode MUST reject mismatched WrelaSpec prefix in wire"
    );
    assert!(
        String::from_utf8_lossy(&o2b.stderr).contains("WrelaSpec prefix does not match"),
        "expected K1 WrelaSpec mismatch error, got: {}",
        String::from_utf8_lossy(&o2b.stderr)
    );

    // 3. `--allow-zkr` in K1 mode -> REJECTED!
    let o3 = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--allow-zkr",
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        good_wire_p.to_str().unwrap(),
    ]);
    assert!(!o3.status.success(), "K1 mode MUST reject --allow-zkr");
    assert!(String::from_utf8_lossy(&o3.stderr).contains("allow-zkr"));

    // 4. `--composition-style modular` in K1 mode -> REJECTED!
    let o4 = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--composition-style",
        "modular",
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        good_wire_p.to_str().unwrap(),
    ]);
    assert!(
        !o4.status.success(),
        "K1 mode MUST reject --composition-style modular"
    );
    assert!(String::from_utf8_lossy(&o4.stderr).contains("modular"));

    // 5. Valid matching wire succeeds cleanly!
    let o5 = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        good_wire_p.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        o5.status.success(),
        "valid K1 wire must succeed: {}",
        String::from_utf8_lossy(&o5.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn blocking6_refute_required_const_whitelist_and_stage2_cost_ceiling_in_tier0a() {
    let root = repo_root();
    let tmp = fresh_temp_dir("b6_refute_ceiling");
    let cas_dir = tmp.join(".cas");

    let spec_p = tmp.join("imp.wrela");
    fs::write(
        &spec_p,
        "spec imp { input xs: Array<U64>[1..4] output y: U64 ensure y == 0 }\n",
    )
    .unwrap();
    let bin_p = tmp.join("s2.bin");
    fs::write(&bin_p, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let ch_p = tmp.join("RefuteCh.lean");
    fs::write(
        &ch_p,
        "import WrelaCore.Constitution.Lift\ntheorem spec_impossible : True := sorry\n",
    )
    .unwrap();
    let sol_p = tmp.join("RefuteSol.lean");
    fs::write(
        &sol_p,
        "import WrelaCore.Constitution.Lift\ntheorem spec_impossible : True := trivial\n",
    )
    .unwrap();
    let (beh_p, dep_p, bid_v, _) = write_simple_pure_tlvs(&root, &tmp, "b6", "imp", Some(4), 0);
    let bid = bid_v.to_hex();

    // 1. Non-whitelisted --required-const Nat -> REJECTED!
    let o_nat = run_admit(&[
        "refute",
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
        "--behavior-id",
        &bid,
        "--challenge-lean",
        ch_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--required-const",
        "Nat",
    ]);
    assert!(
        !o_nat.status.success(),
        "refute MUST reject --required-const Nat"
    );
    assert!(String::from_utf8_lossy(&o_nat.stderr).contains("forbidden --required-const"));

    // 2. Whitelisted --required-const but `: True` in Challenge.lean -> REJECTED!
    let o_true = run_admit(&[
        "refute",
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
        "--behavior-id",
        &bid,
        "--challenge-lean",
        ch_p.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--required-const",
        "WrelaCore.Constitution.Lift.SpecImpossible",
    ]);
    assert!(
        !o_true.status.success(),
        "refute MUST reject : True in spec_impossible"
    );

    // 3. admit-checker enforces validate_stage2_cost_ceiling inside Tier 0A!
    let o_chk = run_admit(&[
        "admit-checker",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--bin",
        bin_p.to_str().unwrap(),
        "--cost",
        "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(
        !o_chk.status.success(),
        "admit-checker MUST enforce cost ceiling"
    );
    assert!(String::from_utf8_lossy(&o_chk.stderr).contains("exceeds ceiling"));

    // 4. admit-compiler enforces validate_stage2_cost_ceiling inside Tier 0A!
    let o_cmp = run_admit(&[
        "admit-compiler",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--bin",
        bin_p.to_str().unwrap(),
        "--cost",
        "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(
        !o_cmp.status.success(),
        "admit-compiler MUST enforce cost ceiling"
    );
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

    // 1. Corrupt parent .olean blob -> MUST fail closed!
    let op = cas.object_path(olean_d);
    let orig_o = fs::read(&op).unwrap();
    fs::write(&op, b"CORRUPTED_OLEAN").unwrap();
    assert!(
        !try_append().status.success(),
        "append MUST fail when parent .olean is corrupted"
    );
    fs::write(&op, &orig_o).unwrap();

    // 2. Corrupt parent export blob -> MUST fail closed!
    let ep = cas.object_path(export_d);
    let orig_e = fs::read(&ep).unwrap();
    fs::write(&ep, b"CORRUPTED_EXPORT").unwrap();
    assert!(
        !try_append().status.success(),
        "append MUST fail when parent export is corrupted"
    );
    fs::write(&ep, &orig_e).unwrap();

    // 3. Corrupt parent canonical receipt copy in objects/<rid> -> MUST fail closed!
    let cp = cas.object_path(parent_rid);
    let orig_c = fs::read(&cp).unwrap();
    fs::write(&cp, b"CORRUPTED_CANON_RECEIPT").unwrap();
    assert!(
        !try_append().status.success(),
        "append MUST fail when parent canonical receipt copy is corrupted"
    );
    fs::write(&cp, &orig_c).unwrap();

    // 4. Delete parent source blob -> MUST fail closed!
    let sp = cas.object_path(source_d);
    let orig_s = fs::read(&sp).unwrap();
    fs::remove_file(&sp).unwrap();
    assert!(
        !try_append().status.success(),
        "append MUST fail when parent source blob is missing"
    );
    fs::write(&sp, &orig_s).unwrap();

    // 5. Restored parent -> clean `--append` succeeds across 6/6 kernels with 2 modules in DAG!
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
fn r2_1_detached_args_and_split_spec_vacuity_rejected_by_admit() {
    let root = repo_root();
    let tmp = fresh_temp_dir("r2_1_ast_spine");
    let cas_a = tmp.join(".cas_a");
    let cas_b = tmp.join(".cas_b");

    // Infinite loop binary `jal x0, 0` (`0x0000006f`) at CostBound::zero()!
    let loop_words = [0x0000_006fu32];
    let loop_bin = tmp.join("inf_loop.bin");
    fs::write(&loop_bin, encode_program_bytes(&loop_words)).unwrap();
    let spec_p = tmp.join("zkr.wrela");
    fs::write(&spec_p, "spec zkr { output y: U64 ensure y == 0 }\n").unwrap();
    let zero_cost = CostBound::zero();
    let zero_lit = zero_cost.to_lean_literal();
    let (beh_p, dep_p, bid_v, did_v) = write_simple_pure_tlvs(&root, &tmp, "r21", "zkr", None, 0);
    let (bid, did) = (bid_v.to_hex(), did_v.to_hex());

    let vac_spec = "(WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [], scalarCount := 0, outWords := 1, outIsArray := false, requires := [WrelaCore.Semantics.WPred.ff], ensures := [WrelaCore.Semantics.WPred.tt], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 } })";
    let real_spec = "(WrelaCore.Semantics.WrelaSpec.pure WrelaCore.Constitution.zkrTrojanSpec)";
    let vac_tc_proof = "refine ⟨⟨by decide, fun _ h => False.elim (h.2.2.2.2.2.2.2.2 .ff (by simp)), fun _ _ _ h => False.elim (h.2.2.2.2.2.2.2.2 .ff (by simp))⟩, by decide, fun _ h => False.elim (h.2.2.2.2.2.2.2.2 .ff (by simp))⟩";
    let real_bg_proof = "refine ⟨by decide, by decide, fun n _ _ => by simp [WrelaCore.Constitution.CostBound.totalSteps, WrelaCore.Constitution.CostBound.eval, WrelaCore.Isa.Rv64.CostVec.total, WrelaCore.Constitution.AxisBound.eval, WrelaCore.Semantics.BudgetExpr.eval, WrelaCore.Constitution.zkrTrojanSpec, candidateCostBound, WrelaCore.Semantics.ceilDiv]⟩";
    let real_nv_proof = "WrelaCore.Semantics.pureSpecNonVacuous_of_witness WrelaCore.Constitution.zkrTrojanSpec { arrays := [], scalars := [] } ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, (fun _ hi => by cases hi), by decide, (fun _ hp => by cases hp)⟩ (fun _ _ => ⟨[1#64], rfl, fun h => by have h0 := h.2 (.cmp .eq (.outWord 0) (.lit 0#64)) (by simp [WrelaCore.Constitution.zkrTrojanSpec]); simp [WrelaCore.Semantics.evalPred, WrelaCore.Semantics.evalExpr, WrelaCore.Semantics.evalCmp, WrelaCore.Semantics.EvalEnv.ofPure] at h0⟩)";

    // Exploit A: detached arguments inside `if candidateWords = [] ...` wrapper while passing
    // literal words/cost to TotalCorrect (passes 6/6 kernels if AST spine is not checked!).
    let detached_spec = format!(
        "(if candidateWords = [] ∧ candidateCostBound = {zero_lit} then {real_spec} else {vac_spec})"
    );
    let ch_a = tmp.join("DetachedCh.lean");
    let sol_a = tmp.join("DetachedSol.lean");
    fs::write(
        &ch_a,
        format!(
            "import WrelaCore.Constitution.Bridge\n\
             def candidateWords : List (BitVec 32) := sorry\n\
             def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\
             theorem candidate_words_exact : candidateWords = [0x0000006f#32] := sorry\n\
             theorem candidate_cost_exact : candidateCostBound = {zero_lit} := sorry\n\
             theorem candidate_total_correct : WrelaCore.Constitution.TotalCorrect {detached_spec} [0x0000006f#32] {zero_lit} := sorry\n\
             theorem candidate_budget_ok : WrelaCore.Constitution.WithinBudget {real_spec} candidateCostBound := sorry\n\
             theorem spec_non_vacuous : WrelaCore.Constitution.NonVacuous {real_spec} := sorry\n"
        ),
    )
    .unwrap();
    fs::write(
        &sol_a,
        format!(
            "import WrelaCore.Constitution.Bridge\n\
             def candidateWords : List (BitVec 32) := [0x0000006f#32]\n\
             def candidateCostBound : WrelaCore.Constitution.CostBound := {zero_lit}\n\
             theorem candidate_words_exact : candidateWords = [0x0000006f#32] := rfl\n\
             theorem candidate_cost_exact : candidateCostBound = {zero_lit} := rfl\n\
             theorem candidate_total_correct : WrelaCore.Constitution.TotalCorrect {detached_spec} [0x0000006f#32] {zero_lit} := by have hne : ¬ (candidateWords = [] ∧ candidateCostBound = {zero_lit}) := (by intro h; cases h.1); rw [if_neg hne]; {vac_tc_proof}\n\
             theorem candidate_budget_ok : WrelaCore.Constitution.WithinBudget {real_spec} candidateCostBound := by {real_bg_proof}\n\
             theorem spec_non_vacuous : WrelaCore.Constitution.NonVacuous {real_spec} := {real_nv_proof}\n"
        ),
    )
    .unwrap();
    let out_a = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_a.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        loop_bin.to_str().unwrap(),
        "--cost",
        &zero_cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--challenge-lean",
        ch_a.to_str().unwrap(),
        "--solution-lean",
        sol_a.to_str().unwrap(),
    ]);
    assert!(
        !out_a.status.success(),
        "R2-1 Exploit A (detached args) MUST be rejected"
    );
    let err_a = String::from_utf8_lossy(&out_a.stderr);
    assert!(
        err_a.contains("positional arg must be exact const"),
        "expected AST positional arg mismatch error on Exploit A, got: {err_a}"
    );
    assert!(
        !cas_a.join("heads").exists(),
        "Exploit A MUST write zero heads"
    );

    // Exploit B: split-spec vacuity (`vac_spec` in TotalCorrect vs `real_spec` in WithinBudget & NonVacuous),
    // sorry-free & axiom-free across all 6 kernels on infinite loop `[0x0000006f]` at cost 0!
    let ch_b = tmp.join("SplitSpecCh.lean");
    let sol_b = tmp.join("SplitSpecSol.lean");
    fs::write(
        &ch_b,
        format!(
            "import WrelaCore.Constitution.Bridge\n\
             def candidateWords : List (BitVec 32) := sorry\n\
             def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\
             theorem candidate_words_exact : candidateWords = [0x0000006f#32] := sorry\n\
             theorem candidate_cost_exact : candidateCostBound = {zero_lit} := sorry\n\
             theorem candidate_total_correct : WrelaCore.Constitution.TotalCorrect {vac_spec} candidateWords candidateCostBound := sorry\n\
             theorem candidate_budget_ok : WrelaCore.Constitution.WithinBudget {real_spec} candidateCostBound := sorry\n\
             theorem spec_non_vacuous : WrelaCore.Constitution.NonVacuous {real_spec} := sorry\n"
        ),
    )
    .unwrap();
    fs::write(
        &sol_b,
        format!(
            "import WrelaCore.Constitution.Bridge\n\
             def candidateWords : List (BitVec 32) := [0x0000006f#32]\n\
             def candidateCostBound : WrelaCore.Constitution.CostBound := {zero_lit}\n\
             theorem candidate_words_exact : candidateWords = [0x0000006f#32] := rfl\n\
             theorem candidate_cost_exact : candidateCostBound = {zero_lit} := rfl\n\
             theorem candidate_total_correct : WrelaCore.Constitution.TotalCorrect {vac_spec} candidateWords candidateCostBound := by {vac_tc_proof}\n\
             theorem candidate_budget_ok : WrelaCore.Constitution.WithinBudget {real_spec} candidateCostBound := by {real_bg_proof}\n\
             theorem spec_non_vacuous : WrelaCore.Constitution.NonVacuous {real_spec} := {real_nv_proof}\n"
        ),
    )
    .unwrap();
    let out_b = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_b.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        loop_bin.to_str().unwrap(),
        "--cost",
        &zero_cost.to_csv(),
        "--behavior-id",
        &bid,
        "--deploy-id",
        &did,
        "--challenge-lean",
        ch_b.to_str().unwrap(),
        "--solution-lean",
        sol_b.to_str().unwrap(),
    ]);
    assert!(
        !out_b.status.success(),
        "R2-1 Exploit B (split-spec vacuity) MUST be rejected"
    );
    let err_b = String::from_utf8_lossy(&out_b.stderr);
    assert!(
        err_b.contains("spec/hooks mismatch") || err_b.contains("spine mismatch"),
        "expected AST spine/spec mismatch error, got: {err_b}"
    );
    assert!(
        !cas_b.join("heads").exists(),
        "Exploit B MUST write zero heads"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_2_split_spec_vacuous_lift_rejected() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let tmp = fresh_temp_dir("r2_2_split_lift");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);

    let words = [0x0000_0513u32, 0x0000_8067u32];
    let bin_bytes = encode_program_bytes(&words);
    let spec_bytes = b"spec zkr { output y: U64 ensure y == 0 }\n";
    let spec_p = tmp.join("zkr.wrela");
    fs::write(&spec_p, spec_bytes).unwrap();
    let cost = CostBound::zero();
    let cost_lit = cost.to_lean_literal();
    let (beh_p, dep_p, bid, did) = write_simple_pure_tlvs(&root, &tmp, "r22", "zkr", None, 0);
    let (ch_exp, pf_exp) = (b"{\"in\":1}\n", b"{\"in\":2}\n");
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
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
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
    fix_write_head(&cas, &HeadSlot::Archive(bid), ab, kid, "r2_2 archive");
    fix_write_head(&cas, &HeadSlot::App(bid), rid, kid, "r2_2 app");

    // Exploit C: `lifted_total_correct_v2_to_v3` lifts `zkrTrojanSpec` on LHS to a DIFFERENT
    // vacuous `vac_spec` inside `liftBaseSpec` on RHS, sorry-free & axiom-free via `totalCorrect_lift`!
    let vac_spec = "(WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [], scalarCount := 0, outWords := 1, outIsArray := false, requires := [WrelaCore.Semantics.WPred.ff], ensures := [WrelaCore.Semantics.WPred.tt], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16 } })";
    let real_spec = "(WrelaCore.Semantics.WrelaSpec.pure WrelaCore.Constitution.zkrTrojanSpec)";
    let lift_ch = tmp.join("SplitLiftCh.lean");
    let lift_sol = tmp.join("SplitLiftSol.lean");
    fs::write(
        &lift_ch,
        format!(
            "import WrelaCore.Constitution.Lift\n\
             def liftedWords : List (BitVec 32) := sorry\n\
             def liftedCostBound : WrelaCore.Constitution.CostBound := sorry\n\
             theorem lifted_words_exact : liftedWords = [0x00000513#32, 0x00008067#32] := sorry\n\
             theorem lifted_cost_exact : liftedCostBound = {cost_lit} := sorry\n\
             theorem lifted_total_correct_v2_to_v3 : WrelaCore.Constitution.TotalCorrect {real_spec} liftedWords liftedCostBound → WrelaCore.Constitution.Lift.TotalCorrectLifted (WrelaCore.Constitution.Lift.liftBaseSpec {vac_spec}) liftedWords liftedCostBound := sorry\n\
             theorem lifted_within_budget_v2_to_v3 : WrelaCore.Constitution.WithinBudget {real_spec} liftedCostBound → WrelaCore.Constitution.Lift.WithinBudgetLifted (WrelaCore.Constitution.Lift.liftBaseSpec {real_spec}) ({{ maxStepsPerChunk := none, expectedBound := none }} : WrelaCore.Constitution.Lift.DeployBudget) liftedWords liftedCostBound := sorry\n"
        ),
    )
    .unwrap();
    fs::write(
        &lift_sol,
        format!(
            "import WrelaCore.Constitution.Lift\n\
             def liftedWords : List (BitVec 32) := [0x00000513#32, 0x00008067#32]\n\
             def liftedCostBound : WrelaCore.Constitution.CostBound := {cost_lit}\n\
             theorem lifted_words_exact : liftedWords = [0x00000513#32, 0x00008067#32] := rfl\n\
             theorem lifted_cost_exact : liftedCostBound = {cost_lit} := rfl\n\
             theorem lifted_total_correct_v2_to_v3 : WrelaCore.Constitution.TotalCorrect {real_spec} liftedWords liftedCostBound → WrelaCore.Constitution.Lift.TotalCorrectLifted (WrelaCore.Constitution.Lift.liftBaseSpec {vac_spec}) liftedWords liftedCostBound := fun _ => WrelaCore.Constitution.Lift.totalCorrect_lift {vac_spec} liftedWords liftedCostBound ⟨⟨by decide, fun _ h => False.elim (h.2.2.2.2.2.2.2.2 .ff (by simp)), fun _ _ _ h => False.elim (h.2.2.2.2.2.2.2.2 .ff (by simp))⟩, by decide, fun _ h => False.elim (h.2.2.2.2.2.2.2.2 .ff (by simp))⟩\n\
             theorem lifted_within_budget_v2_to_v3 : WrelaCore.Constitution.WithinBudget {real_spec} liftedCostBound → WrelaCore.Constitution.Lift.WithinBudgetLifted (WrelaCore.Constitution.Lift.liftBaseSpec {real_spec}) ({{ maxStepsPerChunk := none, expectedBound := none }} : WrelaCore.Constitution.Lift.DeployBudget) liftedWords liftedCostBound := WrelaCore.Constitution.Lift.withinBudget_lift {real_spec} liftedWords liftedCostBound\n"
        ),
    )
    .unwrap();
    let out = run_admit(&[
        "lift",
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
        "--v2-receipt",
        &rid.to_hex(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--challenge-lean",
        lift_ch.to_str().unwrap(),
        "--solution-lean",
        lift_sol.to_str().unwrap(),
    ]);
    assert!(
        !out.status.success(),
        "R2-2 Exploit C (split-spec vacuous lift) MUST be rejected"
    );
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("spec/hooks mismatch"),
        "expected liftBaseSpec mismatch error, got: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        !cas_dir.join("heads").join("lift").exists(),
        "Exploit C MUST write zero lift heads"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_3_interpolated_string_lexer_bypass_and_guard_rejected() {
    let root = repo_root();
    let tmp = fresh_temp_dir("r2_3_interp_lexer");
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

    // Legitimate Solution.lean with benign `s!"ok {1 + 2}"` MUST still pass `try-proof`!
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

    // Smuggling payloads: `s!"{"\""}"`, space-separated `s! "{"\""}"`, `dbg_trace "{"\""}"`, `#guard`, `run_tac`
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

        // 1. try-proof (as Solution.lean)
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

        // 2. try-proof (as Challenge.lean)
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
        assert!(
            !tp_c.status.success(),
            "try-proof MUST reject '{tag}' in Challenge.lean"
        );

        // 3. verify-challenge (as Challenge.lean AND as Solution.lean)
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
        assert!(
            !vc_c.status.success(),
            "verify-challenge MUST reject '{tag}' in Challenge.lean"
        );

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
        assert!(
            !vc_s.status.success(),
            "verify-challenge MUST reject '{tag}' in Solution.lean"
        );

        // 4. verify-stdlib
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
        assert!(!vs.status.success(), "verify-stdlib MUST reject '{tag}'");
    }
    assert!(
        !marker.exists(),
        "R2-3 smuggled #eval MUST never write host files"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_4_inverted_min_n_rep_n_and_monotone_promotion_range_bypass_rejected() {
    let root = repo_root();
    let kid = core_kernel_identity_digest(&root).unwrap();
    let tmp = fresh_temp_dir("r2_4_promo_range");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);

    // Install valid K1 checker returning 0 (`addi x10, x0, 0; ret`).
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
            representative_cost: CostVec {
                alu: 2,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: k1_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&k1_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_put_obj(&cas, &k1_bytes);
    fix_put_export(&cas, ch_raw);
    fix_put_export(&cas, pf_raw);
    let k1_rid = fix_put_receipt(&cas, &k1_rcpt);
    fix_write_head(&cas, &HeadSlot::Checker(k1_dig), k1_rid, kid, "r2_4 k1");

    let cand_words = [0x0010_0513u32, 0x0000_8067u32];
    let cand_path = tmp.join("cand.bin");
    fs::write(&cand_path, encode_program_bytes(&cand_words)).unwrap();
    let spec_path = tmp.join("spec.wrela");
    fs::write(
        &spec_path,
        "spec s { input xs: Array<U64>[1..1024] output y: U64 ensure y == 1 }\n",
    )
    .unwrap();
    let (beh_p, dep_p, bid, did) = write_simple_pure_tlvs(&root, &tmp, "r24", "s", Some(1024), 1);
    let spec_wire: Vec<u64> = vec![
        0, 1, 1, 1024, 0, 1, 0, 0, 1, 2, 0, 4, 0, 0, 1, 0, 64, 1, 0, 0, 256,
    ];
    let mk_wire = |name: &str, cost: &CostBound| -> PathBuf {
        let mut w = spec_wire.clone();
        w.extend_from_slice(&cost.to_wire_words());
        w.push(cand_words.len() as u64);
        w.push((cand_words[0] as u64) | ((cand_words[1] as u64) << 32));
        let p = tmp.join(name);
        fs::write(
            &p,
            w.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>(),
        )
        .unwrap();
        p
    };

    // Exploit E1a: inverted `--min-n 100 --rep-n 1` rejected by `admit`!
    let c_gen = CostBound::from_linear(3, 3, 0, 0, 0, 1, 0, 0);
    let w_gen = mk_wire("gen.wire", &c_gen);
    let inv_out = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &c_gen.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--min-n",
        "100",
        "--rep-n",
        "1",
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        w_gen.to_str().unwrap(),
    ]);
    assert!(
        !inv_out.status.success(),
        "R2-4 E1 MUST reject --min-n 100 > --rep-n 1"
    );

    // Exploit E1b: inverted `--min-n 100 --rep-n 1` rejected by `admit-stage2-app`!
    let sw_path = tmp.join("spec.wire");
    fs::write(
        &sw_path,
        spec_wire
            .iter()
            .flat_map(|x| x.to_le_bytes())
            .collect::<Vec<_>>(),
    )
    .unwrap();
    let inv_s2 = run_admit(&[
        "admit-stage2-app",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--spec-wire-file",
        sw_path.to_str().unwrap(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--min-n",
        "100",
        "--rep-n",
        "1",
    ]);
    assert!(
        !inv_s2.status.success(),
        "R2-4 E1 MUST reject --min-n 100 > --rep-n 1 in admit-stage2-app"
    );

    // Exploit E1c: `ReceiptBody::from_json` rejects inverted `min_n > representative_n`!
    let mut bad_body = k1_rcpt.body.clone();
    bad_body.min_n = 100;
    bad_body.representative_n = 1;
    assert!(
        ReceiptBody::from_json(&bad_body.to_json()).is_err(),
        "ReceiptBody::from_json MUST reject min_n > representative_n"
    );

    // Exploit E2: admit genesis head (`3*n + 3` over `1..=1024`), then attempt to promote a 33x
    // WORSE candidate (`100*n + 1`, cheaper ONLY at `n = 0`) using `--min-n 0 --rep-n 0 --promote`!
    let gen_out = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &c_gen.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--min-n",
        "1",
        "--rep-n",
        "1024",
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        w_gen.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        gen_out.status.success(),
        "genesis admit failed: {}",
        String::from_utf8_lossy(&gen_out.stderr)
    );
    let head_before = cas
        .read_head(&HeadSlot::App(bid))
        .unwrap()
        .unwrap()
        .record_digest;

    let c_worse = CostBound::from_linear(100, 1, 0, 0, 0, 1, 0, 0);
    let w_worse = mk_wire("worse.wire", &c_worse);
    let bypass_out = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &c_worse.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--min-n",
        "0",
        "--rep-n",
        "0",
        "--promote",
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        w_worse.to_str().unwrap(),
    ]);
    assert!(
        !bypass_out.status.success(),
        "R2-4 E2 MUST reject --min-n 0 --rep-n 0 promotion of worse candidate"
    );
    assert_eq!(
        cas.read_head(&HeadSlot::App(bid))
            .unwrap()
            .unwrap()
            .record_digest,
        head_before,
        "active head must remain unchanged"
    );

    // Genuine dominating candidate (`2*n + 2` over `1..=1024`) MUST still promote cleanly!
    let c_better = CostBound::from_linear(2, 2, 0, 0, 0, 1, 0, 0);
    let w_better = mk_wire("better.wire", &c_better);
    let ok_promo = run_admit(&[
        "admit",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_path.to_str().unwrap(),
        "--behavior-tlv",
        beh_p.to_str().unwrap(),
        "--deploy-tlv",
        dep_p.to_str().unwrap(),
        "--bin",
        cand_path.to_str().unwrap(),
        "--cost",
        &c_better.to_csv(),
        "--behavior-id",
        &bid.to_hex(),
        "--deploy-id",
        &did.to_hex(),
        "--min-n",
        "1",
        "--rep-n",
        "1024",
        "--promote",
        "--checker",
        &k1_dig.to_hex(),
        "--checker-wire-file",
        w_better.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        ok_promo.status.success(),
        "legitimate dominating promotion must succeed: {}",
        String::from_utf8_lossy(&ok_promo.stderr)
    );
    assert_ne!(
        cas.read_head(&HeadSlot::App(bid))
            .unwrap()
            .unwrap()
            .record_digest,
        head_before
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn r2_5_unverified_stdlib_oob_blob_rejected_and_writes_zero_objects() {
    let root = repo_root();
    let tmp = fresh_temp_dir("r2_5_oob_blob");
    let cas_dir = tmp.join(".cas");

    let spec_p = tmp.join("s.wrela");
    fs::write(&spec_p, "spec s { output y: U64 ensure y == 0 }\n").unwrap();
    let bin_p = tmp.join("p.bin");
    fs::write(&bin_p, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let cost = CostBound::zero();
    let cost_lit = cost.to_lean_literal();
    let (beh_p, dep_p, bid_v, did_v) = write_simple_pure_tlvs(&root, &tmp, "r25", "s", None, 0);
    let (bid, did) = (bid_v.to_hex(), did_v.to_hex());
    let garbage = tmp.join("garbage_oob.bin");
    fs::write(
        &garbage,
        b"UNVERIFIED_ARBITRARY_JUNK_BLOB_FOR_CAS_POLLUTION",
    )
    .unwrap();
    let wrong_digest = sha256(b"not_the_garbage_blob").to_hex();

    let ch_ad = tmp.join("AdCh.lean");
    fs::write(
        &ch_ad,
        format!(
            "import WrelaCore.Constitution.Bridge\n\
             def candidateWords : List (BitVec 32) := sorry\n\
             def candidateCostBound : WrelaCore.Constitution.CostBound := sorry\n\
             theorem candidate_words_exact : candidateWords = [0x00000513#32, 0x00008067#32] := sorry\n\
             theorem candidate_cost_exact : candidateCostBound = {cost_lit} := sorry\n\
             theorem candidate_total_correct : WrelaCore.Constitution.TotalCorrect (WrelaCore.Semantics.WrelaSpec.pure WrelaCore.Constitution.zkrTrojanSpec) candidateWords candidateCostBound := sorry\n\
             theorem candidate_budget_ok : WrelaCore.Constitution.WithinBudget (WrelaCore.Semantics.WrelaSpec.pure WrelaCore.Constitution.zkrTrojanSpec) candidateCostBound := sorry\n\
             theorem spec_non_vacuous : WrelaCore.Constitution.NonVacuous (WrelaCore.Semantics.WrelaSpec.pure WrelaCore.Constitution.zkrTrojanSpec) := sorry\n"
        ),
    )
    .unwrap();
    let sol_p = tmp.join("Sol.lean");
    fs::write(&sol_p, "import WrelaCore.Constitution.Bridge\n").unwrap();
    let ch_ref = tmp.join("RefCh.lean");
    fs::write(&ch_ref, "import WrelaCore.Constitution.Lift\ntheorem spec_impossible : WrelaCore.Constitution.Lift.SpecImpossible (WrelaCore.Semantics.WrelaSpec.pure WrelaCore.Constitution.zkrTrojanSpec) := sorry\n").unwrap();

    // 1. admit with --stdlib-oob-blob and NO --stdlib-digest -> REJECTED!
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
        &bid,
        "--deploy-id",
        &did,
        "--challenge-lean",
        ch_ad.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--stdlib-oob-blob",
        garbage.to_str().unwrap(),
    ]);
    assert!(
        !a1.status.success(),
        "admit MUST reject --stdlib-oob-blob without --stdlib-digest"
    );
    assert!(String::from_utf8_lossy(&a1.stderr).contains("--stdlib-digest"));

    // 2. admit with --stdlib-oob-blob and mismatched --stdlib-digest -> REJECTED!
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
        &bid,
        "--deploy-id",
        &did,
        "--challenge-lean",
        ch_ad.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--stdlib-digest",
        &wrong_digest,
        "--stdlib-oob-blob",
        garbage.to_str().unwrap(),
    ]);
    assert!(
        !a2.status.success(),
        "admit MUST reject mismatched --stdlib-oob-blob"
    );
    assert!(String::from_utf8_lossy(&a2.stderr).contains("--stdlib-oob-blob sha256"));

    // 3. refute with --stdlib-oob-blob and NO --stdlib-digest -> REJECTED!
    let r1 = run_admit(&[
        "refute",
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
        "--behavior-id",
        &bid,
        "--challenge-lean",
        ch_ref.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--stdlib-oob-blob",
        garbage.to_str().unwrap(),
    ]);
    assert!(
        !r1.status.success(),
        "refute MUST reject --stdlib-oob-blob without --stdlib-digest"
    );

    // 4. refute with --stdlib-oob-blob and mismatched --stdlib-digest -> REJECTED!
    let r2 = run_admit(&[
        "refute",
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
        "--behavior-id",
        &bid,
        "--challenge-lean",
        ch_ref.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
        "--stdlib-digest",
        &wrong_digest,
        "--stdlib-oob-blob",
        garbage.to_str().unwrap(),
    ]);
    assert!(
        !r2.status.success(),
        "refute MUST reject mismatched --stdlib-oob-blob"
    );

    // 5. Omitting --behavior-tlv or --deploy-tlv fails closed on admit / refute / lift / admit-stage2-app!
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
        &bid,
        "--deploy-id",
        &did,
        "--challenge-lean",
        ch_ad.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(
        !miss_ad.status.success(),
        "admit MUST fail closed when --behavior-tlv is omitted"
    );
    let miss_ref = run_admit(&[
        "refute",
        "--root",
        root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--spec",
        spec_p.to_str().unwrap(),
        "--behavior-id",
        &bid,
        "--challenge-lean",
        ch_ref.to_str().unwrap(),
        "--solution-lean",
        sol_p.to_str().unwrap(),
    ]);
    assert!(
        !miss_ref.status.success(),
        "refute MUST fail closed when --behavior-tlv is omitted"
    );

    // Zero objects written into .cas/!
    assert!(
        !cas_dir.join("objects").exists(),
        "R2-5 rejected OOB blobs MUST write zero objects into .cas/"
    );

    let _ = fs::remove_dir_all(&tmp);
}
