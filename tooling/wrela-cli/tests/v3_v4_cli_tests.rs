//! Comprehensive end-to-end integration tests for all v3, v4, and v5+ `wrela` CLI subcommands.
//!
//! Exercises the real compiled `wrela` binary against real repository specifications,
//! real Z3 Intent Engine queries, real RV64IM binaries on sandboxed `qemu-riscv64`,
//! real 6-kernel parallel Lean verification (`refute`, `lift-receipt`, `admit-compiler`),
//! real Stage-2 self-hosted compilation (`C.bin` -> `wrela compile --promote` -> `wrela run`
//! WITHOUT per-program Lean checking), real `serve --shadow` (0 shadow side effects + Core #3
//! secret scrubbing), real `obs` & `diff-shadow`, real `compare-specs`, real `dst --extern-sim`
//! & `dst --cluster`, and the Audit-E L-3 `wrela run --arg` machine mode fix.

mod common;
use common::{fix_admit_app, fix_admit_checker, fix_put_obj};

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound, HeadSlot,
    ReceiptBody, ReceiptKind, ReceiptTelemetry, classify_rv64_niche, maybe_decompress_zstd,
};
use wrela_admit::elf::{encode_program_bytes, read_program_file};
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_policy::bridge::{
    to_admit_behavior_id, to_admit_deploy_id, to_admit_digest, to_spec_digest,
};
use wrela_policy::cas_admin::CasAdminExt;
use wrela_spec::{CostBound, Digest, check_bytes};

static V3_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn wrela_bin() -> PathBuf {
    if let Some(p) = option_env!("CARGO_BIN_EXE_wrela") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return pb;
        }
    }
    let exe = env::current_exe().expect("current_exe");
    let target_dir = exe
        .parent()
        .and_then(Path::parent)
        .expect("target debug dir");
    let bin = target_dir.join("wrela");
    assert!(
        bin.is_file(),
        "compiled `wrela` binary not found at {}",
        bin.display()
    );
    bin
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = V3_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!(
        "wrela_v3_v4_cli_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn run_wrela(args: &[&str]) -> Output {
    Command::new(wrela_bin())
        .args(args)
        .current_dir(repo_root())
        .output()
        .expect("failed to execute wrela binary")
}

fn run_wrela_ok_json(args: &[&str]) -> JsonValue {
    let out = run_wrela(args);
    assert!(
        out.status.success(),
        "`wrela {}` failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        args.join(" "),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_json(stdout.trim()).unwrap_or_else(|e| {
        panic!(
            "failed to parse JSON from `wrela {}`: {e}\nstdout:\n{stdout}",
            args.join(" ")
        )
    })
}

fn six_root_kernels() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
}

const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
}

const fn enc_sll(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x1 << 12) | ((rd & 0x1f) << 7) | 0x33
}

const fn enc_xor(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x4 << 12) | ((rd & 0x1f) << 7) | 0x33
}

const fn enc_and(rd: u32, rs1: u32, rs2: u32) -> u32 {
    ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | (0x7 << 12) | ((rd & 0x1f) << 7) | 0x33
}

const fn enc_ld(rd: u32, rs1: u32, imm12: i32) -> u32 {
    (((imm12 as u32) & 0x0fff) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((rd & 0x1f) << 7)
        | 0x03
}

const fn enc_sd(rs1: u32, rs2: u32, imm12: i32) -> u32 {
    let u = (imm12 as u32) & 0x0fff;
    ((u >> 5) << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | (0x3 << 12)
        | ((u & 0x1f) << 7)
        | 0x23
}

const fn enc_branch(funct3: u32, rs1: u32, rs2: u32, imm13: i32) -> u32 {
    let u = (imm13 as u32) & 0x1fff;
    let b12 = (u >> 12) & 1;
    let b10_5 = (u >> 5) & 0x3f;
    let b4_1 = (u >> 1) & 0x0f;
    let b11 = (u >> 11) & 1;
    (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1f) << 20)
        | ((rs1 & 0x1f) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | 0x63
}

const RET: u32 = 0x0000_8067;

/// Builds a compact verified RV64IM binary for the 2-word `vault_*` machines used to
/// test `wrela serve --shadow` + `diff-shadow` + `obs` on live QEMU.
fn build_vault_machine_words(
    min_delta: i32,
    reply_offset: i32,
    emit_second_effect: bool,
    mutate_secret_delta: i32,
) -> Vec<u32> {
    let mut w = vec![
        enc_ld(5, 10, 0), // t0 = count
        enc_ld(6, 10, 8), // t1 = vault_key (secret word index 1)
        enc_sd(16, 5, 0), // OUT[0] = count
        enc_sd(16, 6, 8), // OUT[1] = vault_key
    ];
    let br_cmd_idx = w.len();
    w.push(0); // bne a2, x0, reject
    w.push(enc_addi(7, 0, min_delta)); // t2 = min_delta
    let br_delta_idx = w.len();
    w.push(0); // bltu a3, t2, reject

    w.push(enc_add(5, 5, 13)); // count += delta
    if mutate_secret_delta != 0 {
        w.push(enc_addi(6, 6, mutate_secret_delta)); // vault_key += mutate_secret_delta
    }
    w.push(enc_sd(16, 5, 0)); // OUT[0] = new count
    w.push(enc_sd(16, 6, 8)); // OUT[1] = new vault_key
    // Effect 0: tag=0 (`audit`), arg0=count
    w.push(enc_sd(17, 0, 0));
    w.push(enc_sd(17, 5, 8));
    w.push(enc_sd(17, 0, 16));
    w.push(enc_sd(17, 0, 24));
    if emit_second_effect {
        // Effect 1: tag=1 (`notify`), arg0=count
        w.push(enc_addi(28, 0, 1));
        w.push(enc_sd(17, 28, 32));
        w.push(enc_sd(17, 5, 40));
        w.push(enc_sd(17, 0, 48));
        w.push(enc_sd(17, 0, 56));
        w.push(enc_addi(12, 0, 2));
    } else {
        w.push(enc_addi(12, 0, 1));
    }
    w.push(enc_addi(10, 0, 0)); // status = ok
    w.push(enc_addi(11, 5, reply_offset)); // reply = count + reply_offset
    w.push(RET);

    let reject_idx = w.len();
    w.push(enc_addi(10, 0, 1)); // status = reject
    w.push(enc_addi(11, 0, 0));
    w.push(enc_addi(12, 0, 0));
    w.push(RET);

    w[br_cmd_idx] = enc_branch(0x1, 12, 0, ((reject_idx - br_cmd_idx) * 4) as i32);
    w[br_delta_idx] = enc_branch(0x6, 13, 7, ((reject_idx - br_delta_idx) * 4) as i32);
    w
}

fn admit_test_machine_into_cas(
    cas: &CasStore,
    spec_path: &Path,
    words: &[u32],
    kid: CoreKernelId,
) -> Digest {
    let defaults = fs::read(repo_root().join("wrela/defaults.wrela")).unwrap();
    let spec_bytes = fs::read(spec_path).unwrap();
    let checked = check_bytes(&spec_bytes, &defaults).unwrap();
    let bin_bytes = encode_program_bytes(words);
    let cost_bound = AdmitCostBound::from_linear(0, 24, 0, 16, 0, 8, 0, 0);
    let rep_n = checked.representative_n();
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(checked.deploy_id)),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(&spec_bytes)),
            bin_digest: admit_sha256(&bin_bytes),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound,
            min_n: checked.size_range().0,
            representative_n: rep_n,
            representative_cost: cost_bound.eval(rep_n),
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_root_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    to_spec_digest(fix_admit_app(
        cas,
        &receipt,
        &[bin_bytes.as_slice(), spec_bytes.as_slice()],
    ))
}

// ---------------------------------------------------------------------------
// 1. `wrela --help` completeness + `check-spec --zoom summary|full` + badges + BehaviorId invariance
// ---------------------------------------------------------------------------

#[test]
fn cli_help_and_check_spec_zoom_badges_and_behavior_id_invariance() {
    let help = run_wrela(&["--help"]);
    assert!(help.status.success());
    let help_txt = String::from_utf8_lossy(&help.stdout);
    for cmd in [
        "check-spec",
        "probe",
        "imply",
        "lint-spec",
        "compare-specs",
        "diff-shadow",
        "refute",
        "lift-receipt",
        "admit-compiler",
        "admit-checker",
        "compile",
        "serve",
        "dst",
        "obs",
    ] {
        assert!(
            help_txt.contains(cmd),
            "`wrela --help` missing subcommand '{cmd}'"
        );
    }
    assert!(
        !help_txt.contains("install-compiler"),
        "`wrela --help` must not reintroduce unverified install-compiler"
    );

    // 1a. `specs/machines/rmq_pg_worker.wrela` — [PROVED] + [ASSUMED] external vocabs
    let rmq_summary = run_wrela_ok_json(&[
        "check-spec",
        "specs/machines/rmq_pg_worker.wrela",
        "--zoom",
        "summary",
        "--json",
    ]);
    assert_eq!(rmq_summary.req_str("zoom").unwrap(), "summary");
    let rmq_sum_audit = rmq_summary.req_str("english_audit").unwrap();
    assert!(
        rmq_sum_audit.contains("[PROVED]"),
        "missing [PROVED]: {rmq_sum_audit}"
    );
    assert!(
        rmq_sum_audit.contains("[ASSUMED]"),
        "missing [ASSUMED]: {rmq_sum_audit}"
    );
    assert!(rmq_sum_audit.contains("Zoom Level 0"));
    assert!(
        rmq_summary
            .req_object("v3_metadata")
            .unwrap()
            .req_bool("is_v3_plus")
            .unwrap()
    );

    let rmq_full = run_wrela_ok_json(&[
        "check-spec",
        "specs/machines/rmq_pg_worker.wrela",
        "--zoom",
        "full",
        "--json",
    ]);
    assert_eq!(rmq_full.req_str("zoom").unwrap(), "full");
    assert_eq!(
        rmq_summary.req_str("behavior_id").unwrap(),
        rmq_full.req_str("behavior_id").unwrap()
    );
    let rmq_full_audit = rmq_full.req_str("english_audit").unwrap();
    assert!(rmq_full_audit.contains("[PROVED]"));
    assert!(rmq_full_audit.contains("[ASSUMED]"));
    assert!(rmq_full_audit.len() > rmq_sum_audit.len());

    // 1b. `specs/machines/sealed_auction.wrela` — [PROVED], secrets, hyperproperty, deploy telemetry
    let auc_summary = run_wrela_ok_json(&[
        "check-spec",
        "specs/machines/sealed_auction.wrela",
        "--zoom",
        "summary",
        "--json",
    ]);
    assert!(
        auc_summary
            .req_str("english_audit")
            .unwrap()
            .contains("[PROVED]")
    );
    let auc_meta = auc_summary.req_object("v3_metadata").unwrap();
    assert!(auc_meta.req_bool("has_hyperproperty").unwrap());
    assert_eq!(auc_meta.req_u64("recover_steps").unwrap(), 1);
    assert!(!auc_meta.req_array("secret_fields").unwrap().is_empty());
    assert!(auc_meta.req_object("deploy_telemetry").is_ok());

    // 1c. `specs/streams/optics_pbr_cel.wrela` — [PROVED] + [ASSUMED] + [CRITIC] badges!
    let opt_summary = run_wrela_ok_json(&[
        "check-spec",
        "specs/streams/optics_pbr_cel.wrela",
        "--zoom",
        "summary",
        "--json",
    ]);
    let opt_sum_audit = opt_summary.req_str("english_audit").unwrap();
    assert!(
        opt_sum_audit.contains("[PROVED]"),
        "missing [PROVED]: {opt_sum_audit}"
    );
    assert!(
        opt_sum_audit.contains("[ASSUMED]"),
        "missing [ASSUMED]: {opt_sum_audit}"
    );
    assert!(
        opt_sum_audit.contains("[CRITIC]"),
        "missing [CRITIC]: {opt_sum_audit}"
    );

    let opt_full = run_wrela_ok_json(&[
        "check-spec",
        "specs/streams/optics_pbr_cel.wrela",
        "--zoom",
        "full",
        "--json",
    ]);
    let opt_full_audit = opt_full.req_str("english_audit").unwrap();
    assert!(opt_full_audit.contains("[PROVED]"));
    assert!(opt_full_audit.contains("[ASSUMED]"));
    assert!(opt_full_audit.contains("[CRITIC]"));
    let opt_meta = opt_full.req_object("v3_metadata").unwrap();
    assert!(opt_meta.req_bool("has_critic").unwrap());
    assert!(opt_meta.req_bool("productive_stream").unwrap());
    assert_eq!(opt_meta.req_str("spec_kind").unwrap(), "stream");
    assert_eq!(opt_meta.req_u64("deadline_ns").unwrap(), 8_000_000);

    // 1d. BehaviorId invariance when `deploy` block changes (while DeployId changes)!
    let tmp = fresh_temp_dir("bid_inv");
    let orig_src =
        fs::read_to_string(repo_root().join("specs/machines/sealed_auction.wrela")).unwrap();
    let tweaked_src = orig_src
        .replace("budget steps <= 256", "budget steps <= 512")
        .replace("max_size = 2 GiB", "max_size = 4 GiB");
    assert_ne!(orig_src, tweaked_src);
    let tweaked_path = tmp.join("sealed_auction_deploy_changed.wrela");
    fs::write(&tweaked_path, &tweaked_src).unwrap();

    let tweaked_json = run_wrela_ok_json(&[
        "check-spec",
        tweaked_path.to_str().unwrap(),
        "--zoom",
        "summary",
        "--json",
    ]);
    assert_eq!(
        tweaked_json.req_str("behavior_id").unwrap(),
        auc_summary.req_str("behavior_id").unwrap(),
        "BehaviorId MUST be strictly invariant to deploy changes"
    );
    assert_ne!(
        tweaked_json.req_str("deploy_id").unwrap(),
        auc_summary.req_str("deploy_id").unwrap(),
        "DeployId MUST change when deploy budget/telemetry changes"
    );

    // 1e. Text mode default (no --zoom) & invalid --zoom rejected
    let text_out = run_wrela(&[
        "check-spec",
        "specs/streams/optics_pbr_cel.wrela",
        "--zoom",
        "summary",
    ]);
    assert!(text_out.status.success());
    let txt = String::from_utf8_lossy(&text_out.stdout);
    assert!(txt.contains("[PROVED]"));
    assert!(txt.contains("[ASSUMED]"));
    assert!(txt.contains("[CRITIC]"));

    let bad_zoom = run_wrela(&[
        "check-spec",
        "specs/algorithms/search_argmin.wrela",
        "--zoom",
        "invalid",
    ]);
    assert!(!bad_zoom.status.success());

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 2. Live Z3 `probe`, `imply`, and `lint-spec` + nonzero exit + zero `.scratch/` leftovers
// ---------------------------------------------------------------------------

#[test]
fn cli_intent_probe_imply_lint_spec_live_z3_and_zero_scratch_leftovers() {
    let tmp = fresh_temp_dir("intent");
    let scratch_dir = tmp.join(".scratch");
    let cas_dir = tmp.join(".cas");
    fs::create_dir_all(&cas_dir).unwrap();

    // 2a. `wrela probe specs/algorithms/search_argmin.wrela --emit-lean --json`
    let probe_json = run_wrela_ok_json(&[
        "probe",
        "specs/algorithms/search_argmin.wrela",
        "--emit-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(probe_json.req_str("mode").unwrap(), "probe");
    assert_eq!(probe_json.req_str("spec_name").unwrap(), "search_argmin");
    assert!(probe_json.req_u64("z3_queries").unwrap() > 0);
    assert!(probe_json.req_bool("scratch_cleaned").unwrap());
    let findings = probe_json.req_array("findings").unwrap();
    assert!(
        findings.iter().any(|f| {
            f.get("category").and_then(JsonValue::as_str) == Some("tie_policy_load_bearing")
                && f.get("certified").and_then(JsonValue::as_bool) == Some(true)
        }),
        "expected certified tie_policy_load_bearing finding"
    );
    assert!(
        !scratch_dir.exists(),
        ".scratch/ must have zero leftovers after `wrela probe`"
    );

    // 2b. `wrela imply specs/machines/sealed_auction.wrela --json`
    let imply_json = run_wrela_ok_json(&[
        "imply",
        "specs/machines/sealed_auction.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(imply_json.req_str("mode").unwrap(), "imply");
    assert_eq!(imply_json.req_str("spec_name").unwrap(), "SealedAuction");
    assert!(imply_json.req_bool("ok").unwrap());
    assert!(!imply_json.req_array("implications").unwrap().is_empty());
    assert!(!imply_json.req_array("cost_breakdown").unwrap().is_empty());
    assert!(
        !scratch_dir.exists(),
        ".scratch/ must have zero leftovers after `wrela imply`"
    );

    // 2c. `wrela lint-spec cas_seed/cheats/extended/garden_of_eden.wrela --json` -> NONZERO exit!
    let goe_out = run_wrela(&[
        "lint-spec",
        "cas_seed/cheats/extended/garden_of_eden.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !goe_out.status.success(),
        "lint-spec MUST return nonzero exit code on Garden-of-Eden unreachable handler spec"
    );
    let goe_json = parse_json(String::from_utf8_lossy(&goe_out.stdout).trim())
        .expect("lint-spec must still emit structured JSON on stdout when ok == false");
    assert_eq!(goe_json.req_str("mode").unwrap(), "lint");
    assert!(!goe_json.req_bool("ok").unwrap());
    assert!(
        goe_json
            .req_array("garden_of_eden")
            .unwrap()
            .iter()
            .any(|g| g.get("handler").and_then(JsonValue::as_str) == Some("eden_backdoor")),
        "expected eden_backdoor in garden_of_eden output"
    );
    assert!(
        !scratch_dir.exists(),
        ".scratch/ must have zero leftovers even on nonzero lint-spec exit"
    );

    // 2d. `wrela lint-spec cas_seed/cheats/extended/impossible_spec.wrela --emit-lean --json` -> NONZERO exit!
    let imp_out = run_wrela(&[
        "lint-spec",
        "cas_seed/cheats/extended/impossible_spec.wrela",
        "--emit-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !imp_out.status.success(),
        "lint-spec MUST return nonzero exit code on impossible pigeonhole spec"
    );
    let imp_json = parse_json(String::from_utf8_lossy(&imp_out.stdout).trim())
        .expect("lint-spec must emit structured JSON on impossible spec");
    assert!(!imp_json.req_bool("ok").unwrap());
    assert_eq!(imp_json.req_array("unsat_cores").unwrap().len(), 1);
    assert!(
        !scratch_dir.exists(),
        ".scratch/ must have zero leftovers after impossible lint-spec"
    );

    // Pure-verified `.cas/` must remain completely untouched by Intent Engine!
    assert_eq!(fs::read_dir(&cas_dir).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 3. `compare-specs`, `dst --extern-sim`, and `dst --cluster`
// ---------------------------------------------------------------------------

#[test]
fn cli_compare_specs_dst_extern_sim_and_dst_cluster() {
    // 3a. `wrela compare-specs` on identical real binaries -> 0 divergences
    let eq_json = run_wrela_ok_json(&[
        "compare-specs",
        "--bin-a",
        "cas_seed/extended_proofs/bins/rmq_pg_worker.bin",
        "--bin-b",
        "cas_seed/extended_proofs/bins/rmq_pg_worker.bin",
        "--mode",
        "machine",
        "--state-words",
        "2",
        "--steps",
        "12",
        "--seed",
        "42",
        "--json",
    ]);
    assert_eq!(eq_json.req_u64("steps").unwrap(), 12);
    assert_eq!(eq_json.req_u64("equivalent_steps").unwrap(), 12);
    assert_eq!(eq_json.req_u64("diverging_steps").unwrap(), 0);

    // 3b. `wrela compare-specs` on two different real binaries -> detects real divergence!
    let div_json = run_wrela_ok_json(&[
        "compare-specs",
        "--bin-a",
        "cas_seed/extended_proofs/bins/rmq_pg_worker.bin",
        "--bin-b",
        "cas_seed/extended_proofs/bins/sealed_auction.bin",
        "--mode",
        "machine",
        "--state-words",
        "2",
        "--steps",
        "12",
        "--seed",
        "42",
        "--json",
    ]);
    assert!(
        div_json.req_u64("diverging_steps").unwrap() > 0,
        "expected divergence between rmq_pg_worker.bin and sealed_auction.bin"
    );
    assert!(!div_json.req_str("trace_digest").unwrap().is_empty());

    // 3c. `wrela dst --extern-sim` on real `rmq_pg_worker.bin`
    let ext_json = run_wrela_ok_json(&[
        "dst",
        "--extern-sim",
        "--bin",
        "cas_seed/extended_proofs/bins/rmq_pg_worker.bin",
        "--steps",
        "60",
        "--seed",
        "2026",
        "--json",
    ]);
    assert_eq!(ext_json.req_u64("double_write_violations").unwrap(), 0);
    assert_eq!(ext_json.req_u64("ack_before_commit_violations").unwrap(), 0);
    assert!(ext_json.req_u64("deliveries_processed").unwrap() > 0);
    assert!(ext_json.req_u64("fresh_commits").unwrap() > 0);

    // 3d. `wrela dst --cluster --nodes 4 --faulty 1 --ticks 200 --seed 2026 --json`
    let cl1 = run_wrela_ok_json(&[
        "dst",
        "--cluster",
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "200",
        "--seed",
        "2026",
        "--json",
    ]);
    assert_eq!(cl1.req_u64("nodes").unwrap(), 4);
    assert_eq!(cl1.req_u64("faulty").unwrap(), 1);
    assert_eq!(cl1.req_u64("ticks").unwrap(), 200);
    assert_eq!(cl1.req_u64("seed").unwrap(), 2026);
    assert_eq!(cl1.req_u64("safety_violations").unwrap(), 0);

    // Deterministic replay check: same seed yields bit-exact identical trace_digest!
    let cl2 = run_wrela_ok_json(&[
        "dst",
        "--cluster",
        "--nodes",
        "4",
        "--faulty",
        "1",
        "--ticks",
        "200",
        "--seed",
        "2026",
        "--json",
    ]);
    assert_eq!(
        cl1.req_str("trace_digest").unwrap(),
        cl2.req_str("trace_digest").unwrap()
    );
}

// ---------------------------------------------------------------------------
// 4. `serve --shadow` (0 shadow side effects + Core #3 secret scrubbing) + `diff-shadow` + `obs`
// ---------------------------------------------------------------------------

#[test]
fn cli_serve_shadow_zero_side_effects_secret_scrubbing_diff_shadow_and_obs_suite() {
    let root = repo_root();
    let tmp = fresh_temp_dir("serve_obs");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    let primary_spec_path = tmp.join("vault_primary.wrela");
    let shadow_spec_path = tmp.join("vault_shadow_strict.wrela");
    fs::write(
        &primary_spec_path,
        r#"
machine vault_primary {
  state durable count : U64 = 10
  state durable vault_key : U64 = 0
  effect audit(v : U64)
  effect notify(v : U64)
  invariant count >= 0

  on bump(delta : U64, pin : U64) -> Result<U64, Reject> {
    require delta > 0
    next count = count + delta
    emit audit(count)
    reply ok(count)
  }

  budget steps <= 256
  budget effects <= 4
}
"#,
    )
    .unwrap();
    fs::write(
        &shadow_spec_path,
        r#"
machine vault_shadow_strict {
  state durable count : U64 = 10
  state durable vault_key : U64 = 0
  effect audit(v : U64)
  effect notify(v : U64)
  invariant count >= 0

  on bump(delta : U64, pin : U64) -> Result<U64, Reject> {
    require delta >= 5
    next count = count + delta
    emit audit(count)
    emit notify(count)
    reply ok(count + 1)
  }

  budget steps <= 256
  budget effects <= 4
}
"#,
    )
    .unwrap();

    // Primary accepts delta >= 1, emits ONLY `audit`; shadow requires delta >= 5, emits `audit` + `notify`, replies count+1, and mutates secret word 1!
    let primary_words = build_vault_machine_words(1, 0, false, 0);
    let shadow_words = build_vault_machine_words(5, 1, true, 1);
    let _primary_rid = admit_test_machine_into_cas(&cas, &primary_spec_path, &primary_words, kid);
    let shadow_rid = admit_test_machine_into_cas(&cas, &shadow_spec_path, &shadow_words, kid);

    // Capability manifest allows BOTH `audit` and `notify`, so if shadow ever leaked an effect,
    // `notify` would show up in `effects.ndjson`!
    let caps_path = tmp.join("caps.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":["audit","notify"],"allow_tcp_send":false}"#,
    )
    .unwrap();

    // Events: delta=2 (primary ok, shadow reject -> decision divergence!), delta=7 (both ok -> reply & effect divergence!)
    let events_path = tmp.join("events.ndjson");
    fs::write(
        &events_path,
        "{\"handler\":\"bump\",\"args\":[2,999]}\n{\"handler\":\"bump\",\"args\":[7,999]}\n",
    )
    .unwrap();

    let out_log = tmp.join("effects.ndjson");
    let tel_dir = tmp.join("telemetry");
    let secret_sentinel: u64 = 98_765_432_109_876;
    let init_state_csv = format!("10,{secret_sentinel}");
    let shadow_arg = format!("{}@{}", shadow_spec_path.display(), shadow_rid);

    // 4a. Run `wrela serve` with `--shadow <spec>@<receipt_id>`, `--secret-fields 1`,
    //     `--telemetry-max-bytes`, `--telemetry-retention-secs`, `--replay-capture always`, `--telemetry-sink local_ring`
    let serve_json = run_wrela_ok_json(&[
        "serve",
        "--spec",
        primary_spec_path.to_str().unwrap(),
        "--shadow",
        &shadow_arg,
        "--caps",
        caps_path.to_str().unwrap(),
        "--init-state",
        &init_state_csv,
        "--secret-fields",
        "1",
        "--out-log",
        out_log.to_str().unwrap(),
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--telemetry-max-bytes",
        "10485760",
        "--telemetry-retention-secs",
        "86400",
        "--replay-capture",
        "always",
        "--telemetry-sink",
        "local_ring",
        "--events",
        events_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(serve_json.req_u64("total_events").unwrap(), 2);
    assert_eq!(serve_json.req_u64("accepted_events").unwrap(), 2);
    assert_eq!(serve_json.req_u64("effects_dispatched").unwrap(), 2);
    assert_eq!(serve_json.req_str("shadow_mode").unwrap(), "CAPTURE_ONLY");
    assert_eq!(serve_json.req_u64("shadow_count").unwrap(), 1);
    assert_eq!(serve_json.req_u64("shadow_diffs_count").unwrap(), 2);

    // Assert ZERO shadow side effects ever reached `--out-log`!
    let log_text = fs::read_to_string(&out_log).unwrap();
    let log_lines: Vec<&str> = log_text.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(
        log_lines.len(),
        2,
        "only primary's 2 audit effects may be dispatched"
    );
    assert!(
        !log_text.contains("notify"),
        "CAPTURE_ONLY shadow effect `notify` MUST NEVER be dispatched to out-log: {log_text}"
    );

    // Assert Core #3 secret scrubbing: secret sentinel NEVER appears anywhere in telemetry!
    let sentinel_str = secret_sentinel.to_string();
    let shadow_diffs_raw =
        maybe_decompress_zstd(&fs::read(tel_dir.join("shadow_diffs.zst")).unwrap()).unwrap();
    let shadow_diffs_text = String::from_utf8_lossy(&shadow_diffs_raw);
    assert!(
        !shadow_diffs_text.contains(&sentinel_str),
        "secret state word leaked into shadow_diffs.zst!"
    );
    assert!(
        shadow_diffs_text.contains("[REDACTED_SECRET]"),
        "expected [REDACTED_SECRET] marker in shadow_diffs.zst"
    );

    // 4b. `wrela diff-shadow` top-level command (both telemetry-dir and live spec pair!)
    let ds_json = run_wrela_ok_json(&[
        "diff-shadow",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let scorecard = ds_json.req_object("scorecard").unwrap();
    assert_eq!(scorecard.req_u64("total_events_compared").unwrap(), 2);
    assert_eq!(scorecard.req_u64("total_divergent_events").unwrap(), 2);
    assert_eq!(scorecard.req_u64("decision_divergences").unwrap(), 1);
    assert!(scorecard.req_u64("reply_divergences").unwrap() >= 1);

    let live_ds_json = run_wrela_ok_json(&[
        "diff-shadow",
        "--primary-spec",
        primary_spec_path.to_str().unwrap(),
        "--shadow-spec",
        shadow_spec_path.to_str().unwrap(),
        "--events",
        events_path.to_str().unwrap(),
        "--init-state",
        &init_state_csv,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let live_sc = live_ds_json.req_object("scorecard").unwrap();
    assert_eq!(live_sc.req_u64("total_events_compared").unwrap(), 2);
    assert_eq!(live_sc.req_u64("decision_divergences").unwrap(), 1);
    assert!(live_sc.req_u64("effect_sequence_divergences").unwrap() >= 1);
    assert!(live_sc.req_u64("state_divergences").unwrap() >= 1);

    // 4c. `wrela obs top`
    let top_json = run_wrela_ok_json(&[
        "obs",
        "top",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(top_json.req_u64("run_count").unwrap() >= 1);
    assert_eq!(
        top_json
            .req_object("totals")
            .unwrap()
            .req_u64("total_events")
            .unwrap(),
        2
    );
    assert_eq!(top_json.req_u64("shadow_diff_records").unwrap(), 2);
    assert!(top_json.req_u64("replay_slices").unwrap() >= 2);

    // 4d. `wrela obs diffs` & `wrela obs diff-shadow`
    let obs_diffs = run_wrela_ok_json(&[
        "obs",
        "diffs",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(obs_diffs.req_u64("diff_count").unwrap(), 2);
    let diffs_arr = obs_diffs.req_array("diffs").unwrap();
    assert!(
        diffs_arr.iter().any(|d| {
            d.get("effect_sequence_diff")
                .and_then(|e| e.get("diverged"))
                .and_then(JsonValue::as_bool)
                == Some(true)
        }),
        "expected captured effect_sequence_diff.diverged == true in obs diffs"
    );
    assert!(
        diffs_arr
            .iter()
            .any(|d| { d.get("state_diff_diverged").and_then(JsonValue::as_bool) == Some(true) }),
        "expected captured state_diff_diverged == true in obs diffs"
    );

    let obs_ds = run_wrela_ok_json(&[
        "obs",
        "diff-shadow",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(
        obs_ds
            .req_object("scorecard")
            .unwrap()
            .req_u64("total_divergent_events")
            .unwrap(),
        2
    );

    // 4e. Confirm secret was scrubbed in `tel/replays/`, AND run live QEMU `wrela obs replay`
    //     on a non-redacted replay slice captured via `wrela serve --replay-capture always`!
    let replays_dir = tel_dir.join("replays");
    let first_scrubbed_replay = fs::read_dir(&replays_dir)
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .find(|n| !n.ends_with(".tmp"))
        .expect("expected at least one captured replay slice");
    let replay_raw = fs::read_to_string(replays_dir.join(&first_scrubbed_replay)).unwrap();
    assert!(
        !replay_raw.contains(&sentinel_str),
        "secret state word leaked into replay slice!"
    );
    assert!(replay_raw.contains("[REDACTED_SECRET]"));

    // Run a non-secret `wrela serve --replay-capture always` so `wrela obs replay` can
    // execute the full verified RV64IM binary deterministically on live QEMU!
    let tel_replay_dir = tmp.join("telemetry_replay");
    let _serve_replay_json = run_wrela_ok_json(&[
        "serve",
        "--spec",
        primary_spec_path.to_str().unwrap(),
        "--caps",
        caps_path.to_str().unwrap(),
        "--init-state",
        "10,0",
        "--telemetry-dir",
        tel_replay_dir.to_str().unwrap(),
        "--replay-capture",
        "always",
        "--events",
        events_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let live_replays_dir = tel_replay_dir.join("replays");
    let first_live_replay = fs::read_dir(&live_replays_dir)
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .find(|n| !n.ends_with(".tmp"))
        .expect("expected captured replay slice for live obs replay");
    let replay_hash = first_live_replay
        .strip_suffix(".json")
        .unwrap_or(&first_live_replay);
    let replay_json = run_wrela_ok_json(&[
        "obs",
        "replay",
        replay_hash,
        "--primary-spec",
        primary_spec_path.to_str().unwrap(),
        "--spec",
        shadow_spec_path.to_str().unwrap(),
        "--telemetry-dir",
        tel_replay_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(replay_json.req_bool("verified_sha256").unwrap());
    assert_eq!(replay_json.req_str("replay_digest").unwrap(), replay_hash);
    assert_eq!(
        replay_json
            .req_object("original_replay")
            .unwrap()
            .get("matches_recorded_production")
            .and_then(JsonValue::as_bool),
        Some(true),
        "live obs replay must match recorded production execution"
    );
    assert!(
        !replay_json
            .req_object("comparison")
            .unwrap()
            .req_bool("identical")
            .unwrap(),
        "live obs replay comparison against strict shadow spec must detect divergence"
    );

    // 4f. `wrela obs feed`
    let feed_out = tmp.join("feed_export");
    let feed_json = run_wrela_ok_json(&[
        "obs",
        "feed",
        "--out",
        feed_out.to_str().unwrap(),
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(feed_json.req_bool("held_out_isolated").unwrap());
    assert_eq!(feed_json.req_u64("diff_count").unwrap(), 2);
    let bundle_text = fs::read_to_string(feed_json.req_str("bundle_path").unwrap()).unwrap();
    assert!(!bundle_text.contains(&sentinel_str));

    // 4g. `wrela obs prune`
    let prune_json = run_wrela_ok_json(&[
        "obs",
        "prune",
        "--dry-run",
        "--retention-secs",
        "86400",
        "--max-size-bytes",
        "10485760",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(prune_json.req_bool("dry_run").unwrap());

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 5. Audit-E L-3: `wrela run --arg <u64>` in machine mode
// ---------------------------------------------------------------------------

#[test]
fn cli_run_arg_flag_passes_a0_in_machine_mode() {
    let root = repo_root();
    let tmp = fresh_temp_dir("run_arg_l3");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    let spec_path = tmp.join("bit_clearer.wrela");
    fs::write(
        &spec_path,
        r#"
machine bit_clearer {
  state durable taken : Bitset<8> = 0
  on release(s : U64) -> Result<U64, Reject> {
    require s < 8
    require bit(taken, s)
    next taken = clear_bit(taken, s)
    reply ok(s)
  }
  budget steps <= 64
}
"#,
    )
    .unwrap();

    // RV64IM machine binary for `release(s = x13)`:
    // - t0 = state[0], t1 = 1 << a0, checks (t0 & t1) != 0 and a0 < 8
    // - OUT[0] = t0 ^ t1, x10 = 0 (ok), x11 = a0 (reply = s), x12 = 0 (effects)
    // - on reject: OUT[0] = t0, x10 = 1, x11 = 0, x12 = 0
    let mut words = vec![
        enc_ld(5, 10, 0),    // 0: t0 = taken
        enc_sd(16, 5, 0),    // 1: OUT[0] = taken (rollback default)
        enc_addi(6, 0, 8),   // 2: t1 = 8
        0,                   // 3: bgeu x13, x6, reject
        enc_addi(7, 0, 1),   // 4: t2 = 1
        enc_sll(7, 7, 13),   // 5: t2 = 1 << s (a0 = x13!)
        enc_and(28, 5, 7),   // 6: t3 = taken & (1 << s)
        0,                   // 7: beq x28, x0, reject
        enc_xor(5, 5, 7),    // 8: taken' = taken ^ (1 << s)
        enc_sd(16, 5, 0),    // 9: OUT[0] = taken'
        enc_addi(10, 0, 0),  // 10: status = 0 (ok)
        enc_addi(11, 13, 0), // 11: reply = x13 (s)
        enc_addi(12, 0, 0),  // 12: effects = 0
        RET,                 // 13: ret
    ];
    let reject_idx = words.len();
    words.push(enc_addi(10, 0, 1));
    words.push(enc_addi(11, 0, 0));
    words.push(enc_addi(12, 0, 0));
    words.push(RET);
    words[3] = enc_branch(0x7, 13, 6, ((reject_idx - 3) * 4) as i32); // BGEU
    words[7] = enc_branch(0x0, 28, 0, ((reject_idx - 7) * 4) as i32); // BEQ

    let _rid = admit_test_machine_into_cas(&cas, &spec_path, &words, kid);

    // Initial taken = 0x1f (bits 0..4 set). Releasing seat 3 via `--arg 3` clears bit 3 -> 0x17 and replies 3!
    // (Before Audit-E L-3 fix, `--arg 3` was silently ignored and passed a0=0, clearing bit 0 -> 0x1e and replying 0!)
    let run_json = run_wrela_ok_json(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--state",
        "0x1f",
        "--cmd",
        "release",
        "--arg",
        "3",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(run_json.req_u64("status").unwrap(), 0);
    assert_eq!(run_json.req_u64("reply").unwrap(), 3);
    assert_eq!(
        run_json.req_array("post_state").unwrap()[0]
            .as_u64()
            .unwrap(),
        0x17,
        "--arg 3 MUST clear bit 3 (0x1f -> 0x17)"
    );

    // Passing both `--arg` and `--a0` must fail closed!
    let conflict = run_wrela(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--state",
        "0x1f",
        "--cmd",
        "release",
        "--arg",
        "3",
        "--a0",
        "1",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(!conflict.status.success());

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 6. Live 6/6-kernel `wrela refute` + `wrela lift-receipt`
// ---------------------------------------------------------------------------

#[test]
fn cli_live_six_kernel_refute_and_lift_receipt() {
    let root = repo_root();
    let tmp = fresh_temp_dir("refute_lift");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let current_kid = core_kernel_identity_digest(&root).unwrap();

    // 6a. `wrela refute` on `cas_seed/cheats/extended/garden_of_eden.wrela` (real 6/6 kernels!)
    let garden_spec_path = root.join("cas_seed/cheats/extended/garden_of_eden.wrela");
    let defaults = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let garden_checked = check_bytes(&fs::read(&garden_spec_path).unwrap(), &defaults).unwrap();
    let garden_term = garden_checked.emit_wrela_spec_lean();

    // First confirm a `sorry` refutation cheat is REJECTED!
    let sorry_lean = tmp.join("sorry_refute.lean");
    fs::write(
        &sorry_lean,
        format!(
            "import WrelaCore.Constitution.Lift\n\
theorem spec_impossible : WrelaCore.Constitution.Lift.SpecImpossible {garden_term} := sorry\n"
        ),
    )
    .unwrap();
    let bad_refute = run_wrela(&[
        "refute",
        "--spec",
        garden_spec_path.to_str().unwrap(),
        "--solution-lean",
        sorry_lean.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !bad_refute.status.success(),
        "wrela refute MUST reject sorry-backed refutation cheats"
    );

    // Now run a real sorry-free, axiom-free `SpecImpossible` proof through 6/6 kernels!
    let valid_refute_lean = tmp.join("garden_refute.lean");
    let refute_src = format!(
        r#"import WrelaCore.Constitution.Lift

open WrelaCore.Semantics
open WrelaCore.Constitution.Lift

private def gSpec : MachineSpecDef where
  fields :=
    [ {{ wordCount := 1, durable := true, initWords := some [0#64] }}
    , {{ wordCount := 1, durable := true, initWords := some [0#64] }} ]
  invariants := [.cmp .le (.state 0 (.lit 0#64)) (.lit 1#64)]
  effects    := []
  handlers   :=
    [ {{ cmdId := 0, argCount := 0, requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64), .cmp .lt (.state 1 (.lit 0#64)) (.lit 100#64)], updates := [{{ fieldIdx := 1, elemIdx := .lit 0#64, value := .binOp .add (.state 1 (.lit 0#64)) (.lit 1#64) }}], emits := [], reply := .state 1 (.lit 0#64) }}
    , {{ cmdId := 1, argCount := 1, requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64), .cmp .gt (.scalar 0) (.lit 0#64)], updates := [{{ fieldIdx := 1, elemIdx := .lit 0#64, value := .scalar 0 }}], emits := [], reply := .state 1 (.lit 0#64) }} ]
  maxEffects := 0
  budget     := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }}

private theorem gSpec_isDet : machineIsDet gSpec = true := by decide

private theorem gSpec_det_cmd0 (c a0 a1 a2 : U64) :
    denoteMachineDetStep gSpec [0#64, c] 0#64 a0 a1 a2 =
      if BitVec.ult c 100#64 then
        {{ status := 0#64, reply := c + 1#64, postState := [0#64, c + 1#64], effects := [] }}
      else
        machineReject [0#64, c] := by
  have hlu : lookupHandler gSpec.handlers (0#64 : U64).toNat =
      some ({{ cmdId := 0, argCount := 0, requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64), .cmp .lt (.state 1 (.lit 0#64)) (.lit 100#64)], updates := [{{ fieldIdx := 1, elemIdx := .lit 0#64, value := .binOp .add (.state 1 (.lit 0#64)) (.lit 1#64) }}], emits := [], reply := .state 1 (.lit 0#64) }} : HandlerDef) := rfl
  unfold denoteMachineDetStep
  rw [hlu]
  cases h : BitVec.ult c 100#64 <;>
    simp [denoteHandlerDetStep, evalPredsBool, evalPredBool, evalCmp, evalExpr, evalArith,
          readStateField, fieldOffset, EvalEnv.ofMachine, applyUpdates, applySingleUpdate,
          evalEmits, gSpec, machineReject, h]

private theorem gSpec_det_cmd1 (c a0 a1 a2 : U64) :
    denoteMachineDetStep gSpec [0#64, c] 1#64 a0 a1 a2 = machineReject [0#64, c] := rfl

private theorem gSpec_reachable_phase_zero (st : List U64)
    (h : ReachableFromInit gSpec st) : ∃ c : U64, st = [0#64, c] := by
  induction h with
  | init _ => exact ⟨0#64, rfl⟩
  | @step s s' cmd rep args effs _ hstep ih =>
    obtain ⟨c, rfl⟩ := ih
    have hdet := (denoteMachineValid_iff_det gSpec [0#64, c] cmd args.1 args.2.1 args.2.2
      {{ status := 0#64, reply := rep, postState := s', effects := effs }}
      gSpec_isDet).mp hstep.2.2
    by_cases hc0 : cmd.toNat = 0
    · have hcmd0 : cmd = 0#64 := BitVec.eq_of_toNat_eq hc0
      subst hcmd0
      rw [gSpec_det_cmd0] at hdet
      cases hlt : BitVec.ult c 100#64 with
      | false =>
        simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)
      | true =>
        simp only [hlt, ↓reduceIte] at hdet
        exact ⟨c + 1#64, congrArg MachineOutput.postState hdet⟩
    · by_cases hc1 : cmd.toNat = 1
      · have hcmd1 : cmd = 1#64 := BitVec.eq_of_toNat_eq hc1
        subst hcmd1
        rw [gSpec_det_cmd1] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)
      · have hlu : lookupHandler gSpec.handlers cmd.toNat = none := by
          unfold lookupHandler
          simp only [gSpec, List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc1 heq.symm)
          simp [b0, b1]
        have hrej : denoteMachineDetStep gSpec [0#64, c] cmd args.1 args.2.1 args.2.2 =
            machineReject [0#64, c] := by unfold denoteMachineDetStep; rw [hlu]
        rw [hrej] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)

theorem spec_impossible :
    WrelaCore.Constitution.Lift.SpecImpossible {garden_term} := by
  refine Or.inr (fun ⟨_, _, hall⟩ => ?_)
  have h1mem : ({{ cmdId := 1, argCount := 1, requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64), .cmp .gt (.scalar 0) (.lit 0#64)], updates := [{{ fieldIdx := 1, elemIdx := .lit 0#64, value := .scalar 0 }}], emits := [], reply := .state 1 (.lit 0#64) }} : HandlerDef) ∈ gSpec.handlers := by
    simp [gSpec]
  obtain ⟨⟨st, a0, a1, a2, out, hreach, hval, hok, _, _⟩, _⟩ := hall _ h1mem
  obtain ⟨c, rfl⟩ := gSpec_reachable_phase_zero st hreach
  have hdet := (denoteMachineValid_iff_det gSpec [0#64, c] (BitVec.ofNat 64 1)
    a0 a1 a2 out gSpec_isDet).mp hval
  have hrej : (denoteMachineDetStep gSpec [0#64, c] (BitVec.ofNat 64 1) a0 a1 a2).status = 1#64 := rfl
  rw [hdet, hrej] at hok
  exact absurd hok (by decide)
"#
    );
    fs::write(&valid_refute_lean, &refute_src).unwrap();

    let refute_json = run_wrela_ok_json(&[
        "refute",
        "--spec",
        garden_spec_path.to_str().unwrap(),
        "--solution-lean",
        valid_refute_lean.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let r_verdict = refute_json.req_object("verdict").unwrap();
    assert!(r_verdict.req_bool("accepted").unwrap());
    assert!(r_verdict.req_bool("sandboxed").unwrap());
    assert_eq!(r_verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(r_verdict.req_u64("kernels_total").unwrap(), 6);
    assert!(
        cas.verify_refutation_head(
            to_admit_behavior_id(garden_checked.behavior_id),
            Some(current_kid),
            Some(&root),
        )
        .is_ok()
    );

    // 6b. `wrela lift-receipt` on a prior-epoch v2 verified `search_argmin` receipt (6/6 kernels!)
    let argmin_spec_path = root.join("specs/algorithms/search_argmin.wrela");
    let argmin_spec_bytes = fs::read(&argmin_spec_path).unwrap();
    let argmin_checked = check_bytes(&argmin_spec_bytes, &defaults).unwrap();
    let (argmin_bin_bytes, argmin_words) =
        read_program_file(&root.join("cas_seed/extended_proofs/bins/search_argmin_v2.bin"))
            .unwrap();
    let prior_kid = CoreKernelId::new(admit_sha256(b"prior_epoch_v2_cli_lift_test"));
    let cost_bound = AdmitCostBound::from_linear(3, 3, 1, 0, 2, 0, 0, 0);
    let v2_ch_export = b"{\"v2_ch\":1}\n";
    let v2_pf_export = b"{\"v2_pf\":1}\n";
    let v2_receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(argmin_checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(argmin_checked.deploy_id)),
            core_kernel_id: prior_kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(&argmin_spec_bytes)),
            bin_digest: admit_sha256(&argmin_bin_bytes),
            challenge_export_digest: Some(admit_sha256(v2_ch_export)),
            proof_export_digest: Some(admit_sha256(v2_pf_export)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound,
            min_n: 1,
            representative_n: 1024,
            representative_cost: cost_bound.eval(1024),
            code_bytes: argmin_bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&argmin_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_root_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_app(
        &cas,
        &v2_receipt,
        &[
            argmin_bin_bytes.as_slice(),
            argmin_spec_bytes.as_slice(),
            v2_ch_export,
            v2_pf_export,
        ],
    );
    let v2_rid_hex = v2_receipt.receipt_id.to_hex();
    let prior_kid_hex = prior_kid.to_hex();

    // C-3: Omitting `--trusted-source-kernel-id` MUST reject untrusted prior epoch!
    let untrusted_lift = run_wrela(&[
        "lift-receipt",
        "--v2-receipt",
        &v2_rid_hex,
        "--spec",
        argmin_spec_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !untrusted_lift.status.success(),
        "C-3: lift-receipt without --trusted-source-kernel-id MUST reject untrusted prior epoch"
    );

    // C-3: Mismatched `--spec` MUST reject before running Lean!
    let mismatch_lift = run_wrela(&[
        "lift-receipt",
        "--v2-receipt",
        &v2_rid_hex,
        "--trusted-source-kernel-id",
        &prior_kid_hex,
        "--spec",
        garden_spec_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !mismatch_lift.status.success(),
        "C-3: lift-receipt with mismatched --spec MUST fail fast"
    );

    // C-3: Explicit `--trusted-source-kernel-id <prior_kid>` lifts cleanly across 6/6 kernels!
    let lift_json = run_wrela_ok_json(&[
        "lift-receipt",
        "--v2-receipt",
        &v2_rid_hex,
        "--trusted-source-kernel-id",
        &prior_kid_hex,
        "--spec",
        argmin_spec_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let l_verdict = lift_json.req_object("verdict").unwrap();
    assert!(l_verdict.req_bool("accepted").unwrap());
    assert!(l_verdict.req_bool("sandboxed").unwrap());
    assert_eq!(l_verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(l_verdict.req_u64("kernels_total").unwrap(), 6);
    assert_eq!(lift_json.req_str("source_receipt_id").unwrap(), v2_rid_hex);
    assert_eq!(
        lift_json.req_str("target_kernel_id").unwrap(),
        current_kid.to_hex()
    );
    assert!(
        cas.verify_lift_head(
            to_admit_behavior_id(argmin_checked.behavior_id),
            Some(current_kid),
            Some(&root)
        )
        .is_ok()
    );

    // Confirm `--receipt` alias also works cleanly (rejecting invalid digest fast, accepting valid)!
    let bad_alias = run_wrela(&[
        "lift-receipt",
        "--receipt",
        "not_hex",
        "--spec",
        argmin_spec_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
    ]);
    assert!(!bad_alias.status.success());

    // Inspect both newly created head slots via `wrela inspect`!
    let ref_slot = format!("refutation/{}", garden_checked.behavior_id);
    let lift_slot = format!("lift/{}", argmin_checked.behavior_id);
    let _ = run_wrela_ok_json(&[
        "inspect",
        &ref_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    let _ = run_wrela_ok_json(&[
        "inspect",
        &lift_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 7. Live Stage-2 `C.bin` End-to-End: `admit-compiler` (6/6 kernels) + reject cheat +
//    `wrela compile --promote` (ZERO per-program Lean!) on held-out `[7..913]` `argmax` `largest_index` +
//    live `wrela run`!
// ---------------------------------------------------------------------------

#[test]
fn cli_live_stage2_c_compiler_admit_reject_cheat_compile_heldout_and_run() {
    let root = repo_root();
    let tmp = fresh_temp_dir("stage2_c_e2e");
    let c_dir = tmp.join("c_gen");
    let cheat_dir = tmp.join("c_cheat");
    let cas_dir = tmp.join(".cas");
    let cheat_cas_dir = tmp.join(".cas_cheat");

    // 7a. Generate genuine Stage-2 RV64IM compiler `C.bin` via `cas_seed/stage2/gen_c_compiler.py`
    let gen_c = Command::new("python3")
        .args([
            root.join("cas_seed/stage2/gen_c_compiler.py")
                .to_str()
                .unwrap(),
            "--out",
            c_dir.to_str().unwrap(),
        ])
        .output()
        .expect("failed to run gen_c_compiler.py");
    assert!(
        gen_c.status.success(),
        "gen_c_compiler.py failed:\n{}",
        String::from_utf8_lossy(&gen_c.stderr)
    );
    let c_cost = fs::read_to_string(c_dir.join("cost.txt")).unwrap();

    // 7b. Admit `C.bin` via `wrela admit-compiler` across ALL 6/6 independent parallel sandboxed kernels!
    let admit_c_json = run_wrela_ok_json(&[
        "admit-compiler",
        "--bin",
        c_dir.join("prog.bin").to_str().unwrap(),
        "--cost",
        c_cost.trim(),
        "--solution-lean",
        c_dir.join("Solution.lean").to_str().unwrap(),
        "--name",
        "stage2_extremum_c",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let c_verdict = admit_c_json.req_object("verdict").unwrap();
    assert!(c_verdict.req_bool("accepted").unwrap());
    assert!(c_verdict.req_bool("sandboxed").unwrap());
    assert_eq!(c_verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(c_verdict.req_u64("kernels_total").unwrap(), 6);
    assert!(
        cas_dir.join("heads").join("compiler").is_file(),
        "admit-compiler must install .cas/heads/compiler"
    );

    // C-1: Verify `admit-compiler` minted a real `ReceiptKind::CompilerAdmission` receipt!
    let comp_receipt_id = Digest::from_hex(admit_c_json.req_str("receipt_id").unwrap()).unwrap();
    let comp_bin_hex = admit_c_json
        .req_str("compiler_bin_digest")
        .unwrap()
        .to_string();
    let cas_check = CasStore::new(&cas_dir);
    let comp_rcpt = cas_check
        .get_verified_receipt(to_admit_digest(comp_receipt_id))
        .expect("CompilerAdmission receipt must exist and verify in .cas/receipts/");
    assert_eq!(comp_rcpt.body.kind, ReceiptKind::CompilerAdmission);
    assert_eq!(comp_rcpt.body.checker_mode, "root");
    assert!(comp_rcpt.body.sandboxed);
    assert_eq!(comp_rcpt.body.kernels_ok, 6);
    assert!(comp_rcpt.body.challenge_export_digest.is_some());
    assert!(comp_rcpt.body.proof_export_digest.is_some());
    assert!(comp_rcpt.body.solution_source_digest.is_some());

    // 7c. Confirm adversarial always-error cheat (`cheat_c_always_error.py`) is REJECTED by `wrela admit-compiler`!
    let gen_cheat = Command::new("python3")
        .args([
            root.join("cas_seed/stage2/cheat_c_always_error.py")
                .to_str()
                .unwrap(),
            "--out",
            cheat_dir.to_str().unwrap(),
        ])
        .output()
        .expect("failed to run cheat_c_always_error.py");
    assert!(gen_cheat.status.success());
    let cheat_cost = fs::read_to_string(cheat_dir.join("cost.txt")).unwrap();

    let cheat_out = run_wrela(&[
        "admit-compiler",
        "--bin",
        cheat_dir.join("prog.bin").to_str().unwrap(),
        "--cost",
        cheat_cost.trim(),
        "--solution-lean",
        cheat_dir.join("Solution.lean").to_str().unwrap(),
        "--cas",
        cheat_cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !cheat_out.status.success(),
        "wrela admit-compiler MUST REJECT always-error compiler cheat!"
    );
    assert!(
        !cheat_cas_dir.join("heads").join("compiler").exists(),
        "rejected compiler cheat must NEVER create .cas/heads/compiler"
    );

    // 7d. Create a brand-new held-out `[7..913]` `argmax` `largest_index` spec never seen before!
    let heldout_spec = tmp.join("heldout_argmax_7_913.wrela");
    fs::write(
        &heldout_spec,
        r#"spec heldout_argmax_7_913 {
  label "Brand-new held-out argmax over [7..913] with largest_index tie-breaking"
  input xs : Array<U64>[7..913]
  output idx : U64
  ensure idx < len(xs)
  ensure forall j in 0..len(xs): xs[j] <= xs[idx]
  tie largest_index
  budget steps <= 8 * len(xs) + 12
}
"#,
    )
    .unwrap();

    // 7e-0 (H-2): `wrela compile --spec <heldout> --out <dir>` WITHOUT `--admit`/`--promote`
    //      writes ONLY to `--out` and MUST NOT mutate `.cas/`!
    let dry_out_dir = tmp.join("stage2_out_only");
    let compile_no_admit = run_wrela_ok_json(&[
        "compile",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--out",
        dry_out_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(!compile_no_admit.req_bool("admitted").unwrap());
    assert_eq!(compile_no_admit.get("receipt_id"), Some(&JsonValue::Null));
    assert!(dry_out_dir.join("prog.bin").is_file());
    assert!(dry_out_dir.join("cost.csv").is_file());
    let heldout_bid_hex = compile_no_admit.req_str("behavior_id").unwrap();
    assert!(
        !cas_dir
            .join("heads")
            .join("app")
            .join(heldout_bid_hex)
            .exists(),
        "H-2: compile --out without --admit/--promote must NOT mutate .cas/heads/app/"
    );

    // H-2: Symlink at `<out>/prog.bin` MUST be rejected before writing!
    let sym_out_dir = tmp.join("stage2_symlink_out");
    fs::create_dir_all(&sym_out_dir).unwrap();
    let victim_file = tmp.join("victim.bin");
    fs::write(&victim_file, b"DO_NOT_OVERWRITE").unwrap();
    std::os::unix::fs::symlink(&victim_file, sym_out_dir.join("prog.bin")).unwrap();
    let sym_out = run_wrela(&[
        "compile",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--out",
        sym_out_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !sym_out.status.success(),
        "H-2: compile --out must reject symlink at <out>/prog.bin"
    );
    assert_eq!(fs::read(&victim_file).unwrap(), b"DO_NOT_OVERWRITE");

    // 7e. Compile via `wrela compile --spec <heldout> --promote` WITHOUT per-program Lean checking!
    let compile_start = Instant::now();
    let compile_json = run_wrela_ok_json(&[
        "compile",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--promote",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let compile_elapsed = compile_start.elapsed();
    assert_eq!(
        compile_json.req_str("compiler_tier").unwrap(),
        "verified_stage2"
    );
    assert!(!compile_json.req_bool("per_program_lean_invoked").unwrap());
    assert!(compile_json.req_bool("admitted").unwrap());
    assert_eq!(
        compile_json.req_str("checker_mode").unwrap(),
        format!("compiler:{comp_bin_hex}"),
        "C-1: Stage-2 app receipt must stamp checker_mode: compiler:<digest>"
    );
    assert_eq!(compile_json.req_u64("word_count").unwrap(), 15);
    assert!(
        compile_elapsed.as_secs() < 10,
        "Stage-2 C.bin compile must run without Lean in well under 10s (took {:?})",
        compile_elapsed
    );

    // C-1: Inspect the admitted Stage-2 app receipt directly in `.cas/receipts/`!
    let app_receipt_id = Digest::from_hex(compile_json.req_str("receipt_id").unwrap()).unwrap();
    let app_rcpt = cas_check
        .get_verified_receipt(to_admit_digest(app_receipt_id))
        .unwrap();
    assert_eq!(
        app_rcpt.body.checker_mode,
        format!("compiler:{comp_bin_hex}")
    );
    assert_eq!(app_rcpt.body.challenge_export_digest, None);
    assert_eq!(app_rcpt.body.proof_export_digest, None);
    assert_eq!(app_rcpt.body.kernels_ok, comp_rcpt.body.kernels_ok);
    assert_eq!(app_rcpt.body.kernel_names, comp_rcpt.body.kernel_names);

    // 7f. Execute the Stage-2 compiled binary LIVE on qemu-riscv64 via `wrela run`!
    // Array length 8 in [7..913], max=99 tied at indices 1, 3, 5 -> largest_index = 5!
    let run1 = run_wrela_ok_json(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "10,99,50,99,20,99,1,5",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(run1.req_bool("verified").unwrap());
    assert_eq!(
        run1.req_u64("result").unwrap(),
        5,
        "argmax largest_index on [10,99,50,99,20,99,1,5] must return 5"
    );

    // All-equal 7-element array (min boundary 7) -> largest_index = 6!
    let run2 = run_wrela_ok_json(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "77,77,77,77,77,77,77",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(run2.req_u64("result").unwrap(), 6);

    // Out-of-domain input (len 6 < 7) is rejected by pureDomain!
    let run_oob = run_wrela(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "1,2,3,4,5,6",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(!run_oob.status.success());

    // 7g. GC keeps verified Stage-2 compiler + compiled app + chained objects intact!
    let cas = CasStore::new(&cas_dir);
    let _ = fix_put_obj(&cas, b"orphan_gc_blob_stage2");
    let gc_json = run_wrela_ok_json(&["gc", "--cas", cas_dir.to_str().unwrap(), "--json"]);
    assert_eq!(gc_json.req_u64("deleted_objects").unwrap(), 1);
    assert_eq!(gc_json.req_u64("deleted_receipts").unwrap(), 0);
    let run3 = run_wrela_ok_json(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "500,1,2,3,4,5,6",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(run3.req_u64("result").unwrap(), 0);

    // Inspect compiler head slot!
    let comp_inspect = run_wrela_ok_json(&[
        "inspect",
        "compiler",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(comp_inspect.req_str("slot").unwrap(), "compiler");
    assert_eq!(
        HeadSlot::parse_slot_key("compiler").unwrap(),
        HeadSlot::Compiler
    );

    // 7h (M-6): `wrela eval-compiler` WITHOUT `--compiler` executes Stage-2 `C.bin` via QEMU
    //     (never trying to `execve` RV64IM bytes on host Linux!).
    let eval_stage2 = run_wrela(&[
        "eval-compiler",
        "--seed",
        "2026",
        "--count",
        "2",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let eval_stdout = String::from_utf8_lossy(&eval_stage2.stdout);
    let eval_stderr = String::from_utf8_lossy(&eval_stage2.stderr);
    assert!(
        !eval_stderr.contains("Exec format error") && !eval_stdout.contains("Exec format error"),
        "M-6: eval-compiler without --compiler must run Stage-2 C.bin on QEMU, not execve on host! stderr={eval_stderr} stdout={eval_stdout}"
    );
    let eval_json = parse_json(eval_stdout.trim()).expect("eval-compiler must emit valid JSON");
    assert_eq!(
        eval_json.req_str("compiler_tier").unwrap(),
        "verified_stage2"
    );
    assert_eq!(eval_json.req_u64("total").unwrap(), 2);

    // 7i (C-1): Tampering with `.cas/heads/compiler` causes `wrela run` on Stage-2 app to FAIL CLOSED!
    let comp_head_path = cas_dir.join("heads").join("compiler");
    let orig_comp_head = fs::read(&comp_head_path).unwrap();
    fs::write(
        &comp_head_path,
        b"{\"record_digest\":\"00\",\"head_sha256\":\"bad\"}",
    )
    .unwrap();
    let run_tampered = run_wrela(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "500,1,2,3,4,5,6",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !run_tampered.status.success(),
        "C-1: tampered .cas/heads/compiler MUST cause `wrela run` on Stage-2 app to fail closed"
    );
    fs::write(&comp_head_path, &orig_comp_head).unwrap();

    // Verify recovery works if `.cas/heads/compiler` is deleted!
    fs::remove_file(&comp_head_path).unwrap();
    let run_missing_comp = run_wrela(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "500,1,2,3,4,5,6",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(!run_missing_comp.status.success());
    let _ = run_wrela_ok_json(&[
        "recover",
        "--compiler",
        "--receipt",
        &comp_receipt_id.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let run4 = run_wrela_ok_json(&[
        "run",
        "--spec",
        heldout_spec.to_str().unwrap(),
        "--input",
        "500,1,2,3,4,5,6",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(run4.req_u64("result").unwrap(), 0);

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 8. Audit-I C-2 + H-4 + M-1 E2E: Hollow v3+ Fail-Closed, Hostile `--count`,
//    and `deploy telemetry` Synonym Interop (`wrela serve` -> `wrela obs`)
// ---------------------------------------------------------------------------

#[test]
fn cli_audit_i_c2_hollow_v3_rejection_h4_no_panic_and_live_deploy_telemetry_obs_interop() {
    let root = repo_root();
    let tmp = fresh_temp_dir("audit_i_e2e");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 8a (C-2): Unlowered/vocab-only v3+ library (`specs/vocabs/vocab_postgres.wrela`) MUST be
    //     rejected fail-closed by `admit`, `refute`, `compile`, `lift-receipt`, and `try-proof`!
    //     Executable v3+ behavioral specs (`specs/machines/sealed_auction.wrela`) MUST still be rejected
    //     fail-closed on v2-only wire/lift paths (`compile`, `lift-receipt`, `admit --checker <k1>`).
    let dummy_bin = tmp.join("dummy.bin");
    fs::write(
        &dummy_bin,
        encode_program_bytes(&[0x0000_0513, 0x0000_8067]),
    )
    .unwrap();
    let dummy_sol = tmp.join("dummy.lean");
    fs::write(&dummy_sol, "import WrelaCore.Constitution.Bridge\n").unwrap();

    let vocab_spec = "specs/vocabs/vocab_postgres.wrela";
    for (label, args) in [
        (
            "admit",
            vec![
                "admit",
                "--spec",
                vocab_spec,
                "--bin",
                dummy_bin.to_str().unwrap(),
                "--cost",
                "0,4,0,0,0,1,0,0",
                "--solution-lean",
                dummy_sol.to_str().unwrap(),
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
        (
            "refute",
            vec![
                "refute",
                "--spec",
                vocab_spec,
                "--solution-lean",
                dummy_sol.to_str().unwrap(),
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
        (
            "compile",
            vec![
                "compile",
                "--spec",
                vocab_spec,
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
        (
            "lift-receipt",
            vec![
                "lift-receipt",
                "--v2-receipt",
                "0000000000000000000000000000000000000000000000000000000000000000",
                "--spec",
                vocab_spec,
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
        (
            "try-proof",
            vec![
                "try-proof",
                "--spec",
                vocab_spec,
                "--bin",
                dummy_bin.to_str().unwrap(),
                "--cost",
                "0,4,0,0,0,1,0,0",
                "--solution-lean",
                dummy_sol.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
    ] {
        let out = run_wrela(&args);
        assert!(
            !out.status.success(),
            "C-2: `wrela {label}` MUST reject unlowered/vocab-only v3+ spec '{vocab_spec}'"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("v3+ behavioral") || stderr.contains("unlowered/vocab-only"),
            "C-2: expected clear unlowered-v3 error from `wrela {label}`, got: {stderr}"
        );
    }

    let v3_exec_spec = "specs/machines/sealed_auction.wrela";
    for (label, args) in [
        (
            "compile",
            vec![
                "compile",
                "--spec",
                v3_exec_spec,
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
        (
            "lift-receipt",
            vec![
                "lift-receipt",
                "--v2-receipt",
                "0000000000000000000000000000000000000000000000000000000000000000",
                "--spec",
                v3_exec_spec,
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
            ],
        ),
    ] {
        let out = run_wrela(&args);
        assert!(
            !out.status.success(),
            "C-2: v2-only `wrela {label}` MUST still reject executable v3+ spec '{v3_exec_spec}'"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("v3+ behavioral") && stderr.contains("v2"),
            "C-2: expected clear v2-only path error from `wrela {label}`, got: {stderr}"
        );
    }

    // 8b (H-4): `wrela eval-compiler --compiler /bin/true --count 18446744073709551615`
    //     MUST exit cleanly with Err (exit code 1, NOT panic/exit 101)!
    let h4_out = run_wrela(&[
        "eval-compiler",
        "--compiler",
        "/bin/true",
        "--count",
        "18446744073709551615",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !h4_out.status.success(),
        "H-4: u64::MAX --count MUST fail cleanly"
    );
    assert_eq!(
        h4_out.status.code(),
        Some(1),
        "H-4: expected clean exit code 1 (NOT panic exit 101), got {:?}; stderr={}",
        h4_out.status.code(),
        String::from_utf8_lossy(&h4_out.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&h4_out.stderr).contains("panicked"),
        "H-4: must never panic"
    );

    // 8c (M-1 + Live E2E serve --shadow -> obs top|diffs|replay|feed):
    //     Use a real `.wrela` spec with `deploy telemetry { replays = all; sink = local_ring }`
    //     (grammar synonym `"all"` -> `"always"`!) and verify live `wrela serve --shadow` ->
    //     `wrela obs top`, `wrela obs diffs`, `wrela obs replay`, and `wrela obs feed`!
    let deploy_primary = tmp.join("vault_deploy_primary.wrela");
    let deploy_shadow = tmp.join("vault_deploy_shadow.wrela");
    fs::write(
        &deploy_primary,
        r#"
machine vault_deploy_primary {
  state durable count : U64 = 10
  state durable tag : U64 = 0
  effect audit(v : U64)
  effect notify(v : U64)
  invariant count >= 0

  on bump(delta : U64, pin : U64) -> Result<U64, Reject> {
    require delta > 0
    next count = count + delta
    emit audit(count)
    reply ok(count)
  }
}

deploy vault_deploy_primary {
  budget steps <= 256
  budget effects <= 4
  telemetry {
    retention = 1 days
    max_size = 16 MiB
    replays = all
    sink = local_ring
  }
}
"#,
    )
    .unwrap();
    fs::write(
        &deploy_shadow,
        r#"
machine vault_deploy_shadow {
  state durable count : U64 = 10
  state durable tag : U64 = 0
  effect audit(v : U64)
  effect notify(v : U64)
  invariant count >= 0

  on bump(delta : U64, pin : U64) -> Result<U64, Reject> {
    require delta >= 5
    next count = count + delta
    emit audit(count)
    emit notify(count)
    reply ok(count + 1)
  }

  budget steps <= 256
  budget effects <= 4
}
"#,
    )
    .unwrap();

    let p_words = build_vault_machine_words(1, 0, false, 0);
    let s_words = build_vault_machine_words(5, 1, true, 0);
    let _p_rid = admit_test_machine_into_cas(&cas, &deploy_primary, &p_words, kid);
    let s_rid = admit_test_machine_into_cas(&cas, &deploy_shadow, &s_words, kid);

    let caps_path = tmp.join("caps_m1.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":["audit","notify"],"allow_tcp_send":false}"#,
    )
    .unwrap();
    let events_path = tmp.join("events_m1.ndjson");
    fs::write(
        &events_path,
        "{\"handler\":\"bump\",\"args\":[3,0]}\n{\"handler\":\"bump\",\"args\":[8,0]}\n",
    )
    .unwrap();
    let tel_dir = tmp.join("tel_m1_e2e");
    let shadow_arg = format!("{}@{}", deploy_shadow.display(), s_rid);

    // Note: NO `--replay-capture` CLI flag passed — `replays = all` in `deploy telemetry`
    // MUST translate `"all"` -> `"always"` and capture replay slices for every event!
    let serve_out = run_wrela_ok_json(&[
        "serve",
        "--spec",
        deploy_primary.to_str().unwrap(),
        "--shadow",
        &shadow_arg,
        "--caps",
        caps_path.to_str().unwrap(),
        "--init-state",
        "10,0",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--events",
        events_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(serve_out.req_u64("total_events").unwrap(), 2);
    assert_eq!(serve_out.req_u64("shadow_diffs_count").unwrap(), 2);

    let top = run_wrela_ok_json(&[
        "obs",
        "top",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(top.req_u64("replay_slices").unwrap() >= 2);
    assert_eq!(top.req_u64("shadow_diff_records").unwrap(), 2);

    let diffs = run_wrela_ok_json(&[
        "obs",
        "diffs",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(diffs.req_u64("diff_count").unwrap(), 2);

    let first_replay = fs::read_dir(tel_dir.join("replays"))
        .unwrap()
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .find(|n| !n.ends_with(".tmp"))
        .expect("M-1: deploy telemetry `replays = all` must capture replay slices");
    let replay_hash = first_replay.strip_suffix(".json").unwrap_or(&first_replay);
    let replay = run_wrela_ok_json(&[
        "obs",
        "replay",
        replay_hash,
        "--primary-spec",
        deploy_primary.to_str().unwrap(),
        "--spec",
        deploy_shadow.to_str().unwrap(),
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(replay.req_bool("verified_sha256").unwrap());

    let feed_out = tmp.join("feed_m1");
    let feed = run_wrela_ok_json(&[
        "obs",
        "feed",
        "--out",
        feed_out.to_str().unwrap(),
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(feed.req_u64("diff_count").unwrap(), 2);
    assert!(feed.req_u64("replay_count").unwrap() >= 2);

    let _ = fs::remove_dir_all(&tmp);
}

// ---------------------------------------------------------------------------
// 9. Bridge-3: Native End-to-End v3/v4/v5 `try-proof`, `admit --promote`,
//    `BehaviorId`/`DeployId` Separation, Adversarial Cheat Rejection,
//    Vocab Fail-Closed, K1-Checker Fail-Closed, and Native v3 `refute`!
// ---------------------------------------------------------------------------

fn build_v3_bytes_len_solution_lean(
    spec_term: &str,
    deploy_term: &str,
    cost: &CostBound,
) -> String {
    let cost_literal = cost.to_lean_literal();
    format!(
        r#"import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec

def candidateWords : List (BitVec 32) := [0x00058513#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_literal}

theorem candidate_words_exact :
    candidateWords = [0x00058513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact :
    candidateCostBound = {cost_literal} := rfl

private theorem enc_addi_eq : encode (.ADDI .x10 .x11 0#12) = 0x00058513#32 := by decide
private theorem enc_jalr_eq : encode (.JALR .x0 .x1 0#12) = 0x00008067#32 := by decide

private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  intro w hw
  simp only [candidateWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · rw [← enc_addi_eq]; exact isSeedWord_encode (.ADDI .x10 .x11 0#12) trivial
  · rw [← enc_jalr_eq]; exact isSeedWord_encode (.JALR .x0 .x1 0#12) trivial

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) candidateWords candidateCostBound := by
  refine totalCorrectExtSpec_pure_of_noSeed (by decide) (by decide) rfl candidateWords_noSeed ⟨trivial, (fun _ hm => by cases hm)⟩ ?_
  intro inp hdom
  rcases inp with _ | ⟨v, _ | _⟩
  · cases hdom.2.2.1.1
  · cases v with
    | bytes bs =>
      let d : ExtPureSpec :=
        {{ name := "bytes_len_v3", params := [], structs := [], enums := [], defs := [], vocabs := [],
           inputs := [{{ name := "data", ty := .bytes 1 4 }}],
           outputs := [{{ name := "n", ty := .u64 }}],
           entropies := [], requires := [],
           ensures := [.binOp .eq (.var "n") (.len (.var "data"))],
           tie := .any, hypers := [] }}
      let init0 := initExtPureState d candidateWords [.bytes bs] none
      have hc0 : init0.code init0.pc = some (encode (.ADDI .x10 .x11 0#12)) := by
        rw [enc_addi_eq]
        simpa [init0, initExtPureState, candidateWords] using loadWords_at CODE_BASE candidateWords 0 (by decide)
      have hc1 : init0.code (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [enc_jalr_eq]
        simpa [init0, initExtPureState, candidateWords] using loadWords_at CODE_BASE candidateWords 1 (by decide)
      have hs0 := step_ADDI init0 .x10 .x11 0#12 hc0
      let s1 := ((init0.setReg .x10 (init0.getReg .x11 + BitVec.signExtend 64 0#12)).setPC
        (init0.pc + 4#64)).addCost {{ alu := 1 }}
      have hs1pc : s1.pc = CODE_BASE + 4#64 := rfl
      have hs1c : s1.code s1.pc = some (encode (.JALR .x0 .x1 0#12)) := by
        rw [hs1pc]; simpa [s1] using hc1
      have hs1x1 : s1.getReg .x1 = HALT_ADDR := by
        simp [s1, init0, initExtPureState, MachineState.getReg, MachineState.setReg]
      have halign : isAlignedPC ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
        rw [hs1x1]; decide
      have hs1 := step_JALR s1 .x0 .x1 0#12 hs1c halign
      let s2 := ((s1.setReg .x0 (s1.pc + 4#64)).setPC
        ((s1.getReg .x1 + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64)).addCost {{ branch := 1 }}
      have hstepN : stepN 2 init0 = some s2 := by
        unfold stepN
        rw [hs0]
        dsimp only
        unfold stepN
        rw [hs1]
        rfl
      have hpc2 : s2.pc = HALT_ADDR := by
        simp only [s2, MachineState.pc_addCost, MachineState.pc_setPC, hs1x1]
        decide
      have hx11 : init0.regs .x11 = BitVec.ofNat 64 bs.length := rfl
      have hx10 : s2.getReg .x10 = BitVec.ofNat 64 bs.length := by
        have hse0 : BitVec.signExtend 64 0#12 = 0#64 := by decide
        simp [s2, s1, MachineState.getReg, MachineState.setReg, hx11, hse0]
      have hdec : decodeExtPureOut d s2 = some [.u64 (BitVec.ofNat 64 bs.length)] := by
        simp [decodeExtPureOut, d, isExtSingleScalarType, EXT_TYPE_FUEL, decodeExtVal, decodeExtValAux,
              hx10]
      have hcost : s2.cost.le (candidateCostBound.eval (extPureInputSize d [.bytes bs])) := by
        unfold CostVec.le
        simp [s2, s1, init0, initExtPureState, CostVec.zero, MachineState.addCost,
              candidateCostBound, CostBound.eval, AxisBound.eval]
      have hspec : extPureSpecHolds d [.bytes bs] [.u64 (BitVec.ofNat 64 bs.length)] none := by
        refine ⟨⟨rfl, fun i hi _ => ?_⟩, ?_⟩
        · have hi0 : i = 0 := by simp [d] at hi; omega
          subst hi0
          rfl
        · intro ens hens
          simp only [d, List.mem_singleton] at hens
          subst hens
          simp only [evalExtPred, EXT_EVAL_FUEL, evalExtPredValAux, extPureEnv, d]
          have hq : extExprHasTypedQuantIn [] EXT_QUANT_SCAN_FUEL (ExtExpr.binOp .eq (.var "n") (.len (.var "data"))) = false := by decide
          simp [hq, evalExtExpr, extEntropyBindings, ExtEnv.lookup, evalExtParams, lookupStr, extValEqAux]
      have hblen : 1 ≤ bs.length ∧ bs.length ≤ 4 := by
        have hty := hdom.2.2.1.2 0 (by simp) (by simp)
        simp [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] at hty
        omega
      have hencMem : (extPureEncodeInputs d [.bytes bs]).1.length ≤ EXT_IN_MAX_WORDS := by
        rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;>
          simp [d, extPureEncodeInputs, extPureEncodeInputs.go, encodeExtVal, encodeExtValAux,
                EXT_TYPE_FUEL, isExtMemoryArgType, isExtSingleScalarType,
                WrelaCore.Core.DataAndStreams.packBytesToU64,
                WrelaCore.Core.DataAndStreams.packChunksLE, EXT_IN_MAX_WORDS] at hblen ⊢
      have hencMeta : (extPureEncodeInputs d [.bytes bs]).2.length ≤ 5 := by
        simp [d, extPureEncodeInputs, extPureEncodeInputs.go, isExtMemoryArgType,
              isExtSingleScalarType, EXT_TYPE_FUEL, ExtType.unwrapGraded]
      exact ⟨hencMem, hencMeta, 2, s2, [.u64 (BitVec.ofNat 64 bs.length)], hstepN, hpc2, hcost, hdec, hspec⟩
    | _ =>
      have hty := hdom.2.2.1.2 0 (by simp) (by simp)
      simp [ExtVal.hasType, EXT_TYPE_FUEL, ExtVal.hasTypeBool] at hty
  · cases hdom.2.2.1.1

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ({spec_term}) ({deploy_term}) candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  intro n hlo hhi
  simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
        WrelaCore.Semantics.BudgetExpr.eval, candidateCostBound, WrelaCore.Semantics.ceilDiv]

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ({spec_term}) := by
  refine ⟨by decide, by decide, (fun _ _ _ hr => by cases hr), ?_, ?_⟩
  · refine ⟨[.bytes [0]], none, [.u64 1#64], rfl, ?_, ?_⟩
    · refine ⟨by decide, (fun _ hp => by cases hp), ⟨rfl, fun i hi _ => ?_⟩, (fun _ hr => by cases hr)⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
    · refine ⟨⟨rfl, fun i hi _ => ?_⟩, ?_⟩
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        rfl
      · intro ens hens
        simp only [List.mem_singleton] at hens
        subst hens
        simp only [evalExtPred, EXT_EVAL_FUEL, evalExtPredValAux, extPureEnv]
        have hq : extExprHasTypedQuantIn [] EXT_QUANT_SCAN_FUEL (ExtExpr.binOp .eq (.var "n") (.len (.var "data"))) = false := by decide
        simp [hq, evalExtExpr, extEntropyBindings, ExtEnv.lookup, evalExtParams, lookupStr, extValEqAux]
  · refine ⟨[.bytes [0]], none, [.u64 0#64], rfl, ?_, ⟨rfl, fun i hi _ => ?_⟩, ?_⟩
    · refine ⟨by decide, (fun _ hp => by cases hp), ⟨rfl, fun i hi _ => ?_⟩, (fun _ hr => by cases hr)⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rfl
    · intro hbad
      have h0 := hbad.2 _ (List.mem_singleton.mpr rfl)
      simp only [evalExtPred, EXT_EVAL_FUEL, evalExtPredValAux, extPureEnv] at h0
      have hq : extExprHasTypedQuantIn [] EXT_QUANT_SCAN_FUEL (ExtExpr.binOp .eq (.var "n") (.len (.var "data"))) = false := by decide
      simp [hq, evalExtExpr, extEntropyBindings, ExtEnv.lookup, evalExtParams, lookupStr, extValEqAux] at h0
"#
    )
}

#[test]
fn cli_live_v3_native_try_proof_admit_deploy_separation_cheats_and_refute() {
    let root = repo_root();
    let defaults = fs::read(root.join("wrela/defaults.wrela")).unwrap();
    let tmp = fresh_temp_dir("bridge3_v3_native_e2e");
    let cas_dir = tmp.join(".cas");
    let cheat_cas_dir = tmp.join(".cas_cheats");
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 9a. Vocab-only library (`specs/vocabs/vocab_postgres.wrela`) MUST be rejected fail-closed
    //     by `admit`, `try-proof`, and `refute` with ZERO `.cas/` pollution!
    let dummy_bin = tmp.join("dummy.bin");
    fs::write(
        &dummy_bin,
        encode_program_bytes(&[0x0000_0513, 0x0000_8067]),
    )
    .unwrap();
    let dummy_sol = tmp.join("dummy.lean");
    fs::write(&dummy_sol, "import WrelaCore.Constitution.ExtendedSpec\n").unwrap();
    for args in [
        vec![
            "admit",
            "--spec",
            "specs/vocabs/vocab_postgres.wrela",
            "--bin",
            dummy_bin.to_str().unwrap(),
            "--cost",
            "0,4,0,0,0,1,0,0",
            "--solution-lean",
            dummy_sol.to_str().unwrap(),
            "--cas",
            cheat_cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ],
        vec![
            "try-proof",
            "--spec",
            "specs/vocabs/vocab_postgres.wrela",
            "--bin",
            dummy_bin.to_str().unwrap(),
            "--cost",
            "0,4,0,0,0,1,0,0",
            "--solution-lean",
            dummy_sol.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ],
        vec![
            "refute",
            "--spec",
            "specs/vocabs/vocab_postgres.wrela",
            "--solution-lean",
            dummy_sol.to_str().unwrap(),
            "--cas",
            cheat_cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ],
    ] {
        let out = run_wrela(&args);
        assert!(
            !out.status.success(),
            "vocab-only spec must fail closed for `wrela {}`",
            args[0]
        );
    }
    assert!(
        !cheat_cas_dir.exists(),
        "rejected vocab-only commands must not pollute .cas/"
    );

    // 9b. Real self-contained v3 `Bytes[1..4]` spec LIVE E2E: `try-proof`, `admit --promote`,
    //     `wrela ls`, `wrela inspect`, and `BehaviorId`/`DeployId` separation!
    let spec_v1_src = r#"spec bytes_len_v3 {
  label "Return byte length of a Bytes[1..4] buffer"
  input data : Bytes[1..4]
  output n : U64
  ensure n == len(data)
}

deploy bytes_len_v3 {
  budget steps <= 64
}
"#;
    let spec_v1_path = tmp.join("bytes_len_v3_d1.wrela");
    fs::write(&spec_v1_path, spec_v1_src).unwrap();
    let checked_v1 = check_bytes(spec_v1_src.as_bytes(), &defaults).unwrap();
    assert!(checked_v1.v3_meta.has_v3_plus_behavior);
    assert!(checked_v1.lowered_v3.is_some());

    // RV64IM binary: `addi x10, x11, 0; ret`
    let good_words = [0x0005_8513u32, RET];
    let good_bin_path = tmp.join("bytes_len_v3.bin");
    fs::write(&good_bin_path, encode_program_bytes(&good_words)).unwrap();

    let cost1 = CostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0);
    let sol1_src = build_v3_bytes_len_solution_lean(
        &checked_v1.emit_v3_spec_lean().unwrap(),
        &checked_v1.emit_v3_deploy_budget_lean().unwrap(),
        &cost1,
    );
    let sol1_path = tmp.join("BytesLenSol1.lean");
    fs::write(&sol1_path, &sol1_src).unwrap();

    // (i) `wrela try-proof` passes with zero `sorry` and fails when `sorry` is injected!
    let tp_ok = run_wrela_ok_json(&[
        "try-proof",
        "--spec",
        spec_v1_path.to_str().unwrap(),
        "--bin",
        good_bin_path.to_str().unwrap(),
        "--cost",
        "0,4,0,0,0,1,0,0",
        "--solution-lean",
        sol1_path.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(tp_ok.req_bool("ok").unwrap());

    let sorry_sol_path = tmp.join("BytesLenSorry.lean");
    let sorry_sol_src = format!(
        "import WrelaCore.Constitution.ExtendedSpec\n\
def candidateWords : List (BitVec 32) := [0x00058513#32, 0x00008067#32]\n\
def candidateCostBound : WrelaCore.Constitution.CostBound := {}\n\
theorem candidate_total_correct : WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({}) candidateWords candidateCostBound := sorry\n",
        cost1.to_lean_literal(),
        checked_v1.emit_v3_spec_lean().unwrap()
    );
    fs::write(&sorry_sol_path, &sorry_sol_src).unwrap();
    let tp_sorry = run_wrela(&[
        "try-proof",
        "--spec",
        spec_v1_path.to_str().unwrap(),
        "--bin",
        good_bin_path.to_str().unwrap(),
        "--cost",
        "0,4,0,0,0,1,0,0",
        "--solution-lean",
        sorry_sol_path.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !tp_sorry.status.success(),
        "wrela try-proof MUST fail when solution uses `sorry`"
    );

    // (ii) `wrela admit --promote` passes ALL 6/6 independent parallel sandboxed kernels!
    let admit1 = run_wrela_ok_json(&[
        "admit",
        "--spec",
        spec_v1_path.to_str().unwrap(),
        "--bin",
        good_bin_path.to_str().unwrap(),
        "--cost",
        "0,4,0,0,0,1,0,0",
        "--solution-lean",
        sol1_path.to_str().unwrap(),
        "--promote",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let v1_verdict = admit1.req_object("verdict").unwrap();
    assert!(v1_verdict.req_bool("accepted").unwrap());
    assert!(v1_verdict.req_bool("sandboxed").unwrap());
    assert_eq!(v1_verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(v1_verdict.req_u64("kernels_total").unwrap(), 6);
    assert!(admit1.req_bool("was_genesis").unwrap());
    let bid_hex = checked_v1.behavior_id.to_hex();
    assert_eq!(admit1.req_str("behavior_id").unwrap(), bid_hex);

    // Verify via `wrela ls` and `wrela inspect app/<v3_behavior_id>`!
    let ls1 = run_wrela_ok_json(&[
        "ls",
        "--spec",
        spec_v1_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let app_slot = format!("app/{bid_hex}");
    assert!(
        ls1.req_array("verified_heads")
            .unwrap()
            .iter()
            .any(|h| h.get("slot").and_then(JsonValue::as_str) == Some(app_slot.as_str())),
        "wrela ls must show admitted v3 head {app_slot}"
    );
    let insp1 = run_wrela_ok_json(&[
        "inspect",
        &app_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(insp1.req_str("slot").unwrap(), app_slot);
    assert_eq!(insp1.req_array("lineage").unwrap().len(), 1);
    assert_eq!(
        insp1
            .req_object("target")
            .unwrap()
            .req_str("deploy_id")
            .unwrap(),
        checked_v1.deploy_id.to_hex()
    );

    // (iii) BehaviorId/DeployId separation in `.cas/`: mutate `deploy` budget (`64 -> 32`)
    //       with strictly tighter cost bound (`0,1,0,0,0,1,0,0`) -> SAME BehaviorId slot, updated DeployId!
    let spec_v2_src = spec_v1_src.replace("budget steps <= 64", "budget steps <= 32");
    assert_ne!(spec_v1_src, spec_v2_src);
    let spec_v2_path = tmp.join("bytes_len_v3_d2.wrela");
    fs::write(&spec_v2_path, &spec_v2_src).unwrap();
    let checked_v2 = check_bytes(spec_v2_src.as_bytes(), &defaults).unwrap();
    assert_eq!(
        checked_v2.behavior_id, checked_v1.behavior_id,
        "mutating deploy budget MUST preserve v3 BehaviorId"
    );
    assert_ne!(
        checked_v2.deploy_id, checked_v1.deploy_id,
        "mutating deploy budget MUST change v3 DeployId"
    );

    let cost2 = CostBound::from_linear(0, 1, 0, 0, 0, 1, 0, 0);
    let sol2_src = build_v3_bytes_len_solution_lean(
        &checked_v2.emit_v3_spec_lean().unwrap(),
        &checked_v2.emit_v3_deploy_budget_lean().unwrap(),
        &cost2,
    );
    let sol2_path = tmp.join("BytesLenSol2.lean");
    fs::write(&sol2_path, &sol2_src).unwrap();

    let admit2 = run_wrela_ok_json(&[
        "admit",
        "--spec",
        spec_v2_path.to_str().unwrap(),
        "--bin",
        good_bin_path.to_str().unwrap(),
        "--cost",
        "0,1,0,0,0,1,0,0",
        "--solution-lean",
        sol2_path.to_str().unwrap(),
        "--promote",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    assert!(!admit2.req_bool("was_genesis").unwrap());
    assert_eq!(admit2.req_str("behavior_id").unwrap(), bid_hex);
    assert!(
        admit2
            .get("promoted_head_record")
            .is_some_and(|v| v.as_str().is_some())
    );

    let insp2 = run_wrela_ok_json(&[
        "inspect",
        &app_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(insp2.req_str("slot").unwrap(), app_slot);
    assert_eq!(
        insp2.req_array("lineage").unwrap().len(),
        2,
        "monotone promotion under mutated deploy must append lineage on the SAME BehaviorId slot"
    );
    assert_eq!(
        insp2
            .req_object("target")
            .unwrap()
            .req_str("deploy_id")
            .unwrap(),
        checked_v2.deploy_id.to_hex(),
        "promoted head must record the updated DeployId"
    );

    // (iv) Adversarial cheat rejection directly under `wrela admit` -> ZERO `.cas/` pollution!
    //      (1) Wrong binary (`addi x10, x0, 0; ret`) on `bytes_len_v3`
    //      (2) `cas_seed/cheats/extended/secret_branch_leak.wrela`
    //      (3) `cas_seed/cheats/extended/non_productive_stream.wrela`
    let wrong_bin_path = tmp.join("wrong_zero.bin");
    fs::write(&wrong_bin_path, encode_program_bytes(&[0x0000_0513, RET])).unwrap();
    for (cheat_label, cheat_spec, cheat_bin, cheat_sol) in [
        (
            "wrong_binary",
            spec_v1_path.to_str().unwrap(),
            wrong_bin_path.to_str().unwrap(),
            sol1_path.to_str().unwrap(),
        ),
        (
            "secret_branch_leak",
            "cas_seed/cheats/extended/secret_branch_leak.wrela",
            wrong_bin_path.to_str().unwrap(),
            dummy_sol.to_str().unwrap(),
        ),
        (
            "non_productive_stream",
            "cas_seed/cheats/extended/non_productive_stream.wrela",
            wrong_bin_path.to_str().unwrap(),
            dummy_sol.to_str().unwrap(),
        ),
    ] {
        let out = run_wrela(&[
            "admit",
            "--spec",
            cheat_spec,
            "--bin",
            cheat_bin,
            "--cost",
            "0,4,0,0,0,1,0,0",
            "--solution-lean",
            cheat_sol,
            "--promote",
            "--cas",
            cheat_cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ]);
        assert!(
            !out.status.success(),
            "adversarial cheat '{cheat_label}' MUST fail under `wrela admit`"
        );
    }
    assert!(
        !cheat_cas_dir.exists(),
        "rejected adversarial cheats MUST leave ZERO `.cas/` pollution"
    );

    // (v) `wrela admit --checker <k1_hash>` MUST fail closed on executable v3+ spec!
    let k1_cas = CasStore::new(&cas_dir);
    let k1_bin_bytes = encode_program_bytes(&[0x0000_0513, RET]);
    let k1_bin_digest = admit_sha256(&k1_bin_bytes);
    let k1_ch = b"{\"in\":1}\n";
    let k1_pf = b"{\"in\":2}\n";
    let k1_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::CheckerAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: k1_bin_digest,
            challenge_export_digest: Some(admit_sha256(k1_ch)),
            proof_export_digest: Some(admit_sha256(k1_pf)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: AdmitCostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0).eval(1),
            code_bytes: k1_bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&[0x0000_0513, RET], false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_root_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_checker(&k1_cas, &k1_rcpt, &[k1_bin_bytes.as_slice(), k1_ch, k1_pf]);
    let k1_hex = k1_bin_digest.to_hex();
    let k1_v3_reject = run_wrela(&[
        "admit",
        "--spec",
        spec_v1_path.to_str().unwrap(),
        "--bin",
        good_bin_path.to_str().unwrap(),
        "--cost",
        "0,4,0,0,0,1,0,0",
        "--checker",
        &k1_hex,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
    ]);
    assert!(
        !k1_v3_reject.status.success(),
        "`wrela admit --checker <k1_hash>` MUST fail closed on v3+ behavioral specs"
    );
    let k1_err = String::from_utf8_lossy(&k1_v3_reject.stderr);
    assert!(
        k1_err.contains("v3+ behavioral") && k1_err.contains("v2"),
        "expected clear v2-only K1 rejection message, got: {k1_err}"
    );

    // 9c. Real v3 behavioral impossible spec (`Bytes[2..2]` with contradictory `b[0] < b[1] && b[1] < b[0]`)
    //     LIVE through `wrela refute` -> 6/6 paranoid kernels -> `.cas/heads/refutation/<behavior_id>` -> `wrela inspect`!
    let v3_imp_src = r#"spec impossible_bytes_v3_cli {
  label "Contradictory Bytes[2..2] ordering specification for CLI refute E2E"
  input b : Bytes[2..2]
  output ok : U64
  ensure b[0] < b[1] && b[1] < b[0]
}

deploy impossible_bytes_v3_cli {
  budget steps <= 64
}
"#;
    let v3_imp_path = tmp.join("impossible_bytes_v3_cli.wrela");
    fs::write(&v3_imp_path, v3_imp_src).unwrap();
    let imp_checked = check_bytes(v3_imp_src.as_bytes(), &defaults).unwrap();
    let imp_spec_term = imp_checked.emit_v3_spec_lean().unwrap();

    let imp_sol_path = tmp.join("ImpossibleBytesV3Refute.lean");
    let imp_sol_src = format!(
        r#"import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Constitution.ExtendedSpec

theorem spec_impossible :
    WrelaCore.Constitution.ExtendedSpec.SpecImpossibleExt ({imp_spec_term}) := by
  refine Or.inl ⟨[.bytes [0, 0]], ?_, ?_⟩
  · refine ⟨by decide, (fun _ hp => by cases hp), ⟨rfl, fun i hi _ => ?_⟩, (fun _ hr => by cases hr)⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  · intro out hvalid
    have hens := extPureSpecHolds_implies_ensures hvalid
    rcases out with _ | ⟨ov, _ | _⟩
    · cases hens.1.1
    · have h0 := hens.2 _ (List.mem_singleton.mpr rfl)
      simp only [evalExtPred, EXT_EVAL_FUEL, evalExtPredValAux, extPureEnv] at h0
      have hq : extExprHasTypedQuantIn [] EXT_QUANT_SCAN_FUEL
          (ExtExpr.binOp .and
            (ExtExpr.binOp .lt ((ExtExpr.var "b").index (.u64Lit 0#64)) ((ExtExpr.var "b").index (.u64Lit 1#64)))
            (ExtExpr.binOp .lt ((ExtExpr.var "b").index (.u64Lit 1#64)) ((ExtExpr.var "b").index (.u64Lit 0#64)))) = false := by decide
      simp [hq, evalExtExpr, extEntropyBindings, ExtEnv.lookup, evalExtParams,
            lookupStr, extValOrd, extValToNat?] at h0
    · cases hens.1.1
"#
    );
    fs::write(&imp_sol_path, &imp_sol_src).unwrap();

    let refute_json = run_wrela_ok_json(&[
        "refute",
        "--spec",
        v3_imp_path.to_str().unwrap(),
        "--solution-lean",
        imp_sol_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        root.to_str().unwrap(),
        "--json",
    ]);
    let r_verdict = refute_json.req_object("verdict").unwrap();
    assert!(r_verdict.req_bool("accepted").unwrap());
    assert!(r_verdict.req_bool("sandboxed").unwrap());
    assert_eq!(r_verdict.req_u64("kernels_ok").unwrap(), 6);
    assert_eq!(r_verdict.req_u64("kernels_total").unwrap(), 6);

    let ref_slot = format!("refutation/{}", imp_checked.behavior_id);
    assert_eq!(refute_json.req_str("slot").unwrap(), ref_slot);
    let insp_ref = run_wrela_ok_json(&[
        "inspect",
        &ref_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(insp_ref.req_str("slot").unwrap(), ref_slot);
    assert_eq!(
        insp_ref
            .req_object("target")
            .unwrap()
            .req_str("kind")
            .unwrap(),
        "refutation_admission"
    );

    // Confirm `resolve_composition_style_for_checked` handles v3/v4/v5 `compose` vs non-compose kinds!
    assert_eq!(
        wrela_cli::resolve_composition_style_for_checked(&checked_v1, None).unwrap(),
        CompositionStyle::Standalone
    );
    assert!(
        wrela_cli::resolve_composition_style_for_checked(
            &checked_v1,
            Some(CompositionStyle::Fused)
        )
        .is_err()
    );
    for non_compose in [
        "specs/streams/dbsp_running_sum.wrela",
        "specs/algorithms/rle_codec.wrela",
        "specs/machines/session_escrow.wrela",
        "specs/targets/crn_majority.wrela",
    ] {
        let checked_nc =
            check_bytes(&fs::read(root.join(non_compose)).unwrap(), &defaults).unwrap();
        assert_eq!(
            wrela_cli::resolve_composition_style_for_checked(&checked_nc, None).unwrap(),
            CompositionStyle::Standalone,
            "{non_compose} must default to Standalone"
        );
    }
    let v4_compose_checked = check_bytes(
        &fs::read(root.join("specs/machines/bft_payment_cluster.wrela")).unwrap(),
        &defaults,
    )
    .unwrap();
    assert!(matches!(
        v4_compose_checked.lowered_v3,
        Some(wrela_spec::LoweredExtendedSpec::Compose(_))
    ));
    assert_eq!(
        wrela_cli::resolve_composition_style_for_checked(&v4_compose_checked, None).unwrap(),
        CompositionStyle::Fused
    );
    assert_eq!(
        wrela_cli::resolve_composition_style_for_checked(
            &v4_compose_checked,
            Some(CompositionStyle::Modular)
        )
        .unwrap(),
        CompositionStyle::Modular
    );
    assert!(
        wrela_cli::resolve_composition_style_for_checked(
            &v4_compose_checked,
            Some(CompositionStyle::Standalone)
        )
        .is_err()
    );

    let _ = fs::remove_dir_all(&tmp);
}
