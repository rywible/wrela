//! Comprehensive end-to-end integration tests for `wrela` CLI subcommands:
//! `check-spec`, Z3 Intent Engine (`probe`, `imply`, `lint-spec`), `compare-specs`,
//! `dst --extern-sim` & `dst --cluster`, `serve --shadow` (0 shadow side effects +
//! secret scrubbing), `obs` & `diff-shadow`, `wrela run --arg`, and fail-closed hardening.

mod common;
use common::fix_admit_app;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound, ReceiptBody,
    ReceiptKind, ReceiptTelemetry, classify_rv64_niche, maybe_decompress_zstd,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::sha256 as admit_sha256;
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id, to_spec_digest};
use wrela_spec::{Digest, check_bytes};

static EXT_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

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
    let seq = EXT_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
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
        ReceiptBody::executable_rv64(
            ReceiptKind::AppAdmission,
            Some(to_admit_behavior_id(checked.behavior_id)),
            Some(to_admit_deploy_id(checked.deploy_id)),
            wrela_admit::cas::TargetDescriptor::rv64im_default(),
            admit_sha256(&bin_bytes),
            bin_bytes.len() as u64,
            checked.max_effects(),
            kid,
            TargetConeId::empty(),
            Vec::new(),
            "root".to_string(),
            true,
            Some(admit_sha256(&spec_bytes)),
            None,
            None,
            None,
            Vec::new(),
            cost_bound,
            checked.size_range().0,
            rep_n,
            CompositionStyle::Standalone,
            classify_rv64_niche(words, false, CompositionStyle::Standalone),
            6,
            6,
            six_root_kernels(),
            None,
            None,
            None,
        ),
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

    // 1a. Authored vocab-import machine — [PROVED] + [ASSUMED] external vocabs
    let tmp_rmq = fresh_temp_dir("authored_rmq_zoom");
    let rmq_fixture = tmp_rmq.join("rmq_pg_worker_authored.wrela");
    fs::write(
        &rmq_fixture,
        r#"
import Postgres
import RabbitMQ

machine rmq_pg_worker {
  label "Idempotent worker persisting RabbitMQ deliveries to Postgres with commit-before-ACK"
  use vocab Postgres
  use vocab RabbitMQ
  param max_msg_id : U64 = 64
  state durable processed_ids : Bitset<64> = 0
  state durable write_count : Array<U64>[64]
  invariant forall m in 0..max_msg_id: write_count[m] <= 1
  on ack_duplicate(delivery_tag : U64, msg_id : U64) -> Result<Unit, Reject> {
    require delivery_tag > 0
    require msg_id < max_msg_id
    require bit(processed_ids, msg_id)
    emit rmq_ack(delivery_tag)
    reply ok(())
  }
}
"#,
    )
    .unwrap();
    let rmq_fixture_str = rmq_fixture.to_str().unwrap();
    let rmq_summary =
        run_wrela_ok_json(&["check-spec", rmq_fixture_str, "--zoom", "summary", "--json"]);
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
            .req_object("ext_metadata")
            .unwrap()
            .req_bool("is_v3_plus")
            .unwrap()
    );

    let rmq_full = run_wrela_ok_json(&["check-spec", rmq_fixture_str, "--zoom", "full", "--json"]);
    assert_eq!(rmq_full.req_str("zoom").unwrap(), "full");
    assert_eq!(
        rmq_summary.req_str("behavior_id").unwrap(),
        rmq_full.req_str("behavior_id").unwrap()
    );
    let rmq_full_audit = rmq_full.req_str("english_audit").unwrap();
    assert!(rmq_full_audit.contains("[PROVED]"));
    assert!(rmq_full_audit.contains("[ASSUMED]"));
    assert!(rmq_full_audit.len() > rmq_sum_audit.len());
    let _ = fs::remove_dir_all(&tmp_rmq);

    // Canonical `specs/machines/rmq_pg_worker.wrela` checks cleanly via `wrela check-spec`
    let rmq_canon =
        run_wrela_ok_json(&["check-spec", "specs/machines/rmq_pg_worker.wrela", "--json"]);
    assert_eq!(rmq_canon.req_str("spec_version").unwrap(), "canonical");
    assert_eq!(rmq_canon.req_str("name").unwrap(), "rmq_pg_worker");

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
    let auc_meta = auc_summary.req_object("ext_metadata").unwrap();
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
    let opt_meta = opt_full.req_object("ext_metadata").unwrap();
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
// 6. Fail-closed non-canonical rejection, u64::MAX no-panic, and live deploy telemetry obs interop
// ---------------------------------------------------------------------------

#[test]
fn cli_hardening_no_panic_and_live_deploy_telemetry_obs_interop() {
    let root = repo_root();
    let tmp = fresh_temp_dir("hardening_e2e");
    let cas_dir = tmp.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&root).unwrap();

    // 6a: Non-canonical specs MUST be rejected fail-closed by `admit` and `try-proof`!
    let dummy_bin = tmp.join("dummy.bin");
    fs::write(
        &dummy_bin,
        encode_program_bytes(&[0x0000_0513, 0x0000_8067]),
    )
    .unwrap();
    let dummy_sol = tmp.join("dummy.lean");
    fs::write(&dummy_sol, "import WrelaCore.Core.Canonical\n").unwrap();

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
            "`wrela {label}` MUST reject non-canonical spec '{vocab_spec}'"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("canonical"),
            "expected clear canonical error from `wrela {label}`, got: {stderr}"
        );
    }

    // 6b: `wrela eval-compiler --compiler /bin/true --count 18446744073709551615`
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
