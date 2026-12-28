//! End-to-end CLI integration tests for `--certify-lean` and epistemic badge honesty
//! across `wrela probe`, `wrela imply`, and `wrela lint-spec`.
//!
//! Verifies:
//! 1. Without `--certify-lean`, ZERO `[PROVED]` badges appear anywhere in JSON output
//!    across `probe`, `imply`, and `lint-spec` (inductive Z3 UNSAT checks emit
//!    `[SMT-UNSAT-CORE]` and bounded checks emit `[SMT-BOUNDED]`).
//! 2. With `--certify-lean`, `wrela` invokes real hardened `bwrap` + Lean 4 elaboration
//!    and awards `[PROVED]` strictly on Lean-certified witnesses/refutations, leaving
//!    zero `.scratch/` leftovers and zero writes to `.cas/`.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::json::JsonValue;
use wrela_policy::intent::parse_intent_json;

static CERT_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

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
    let seq = CERT_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!(
        "wrela_intent_certify_{tag}_{}_{seq}",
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

fn parse_stdout_json(out: &Output, label: &str) -> JsonValue {
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_intent_json(stdout.trim()).unwrap_or_else(|e| {
        panic!(
            "failed to parse JSON for {label}: {e}\nexit={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

fn collect_badges(val: &JsonValue, out: &mut Vec<String>) {
    match val {
        JsonValue::Object(entries) => {
            for (k, v) in entries {
                if k == "badge"
                    && let JsonValue::Str(badge) = v
                {
                    out.push(badge.clone());
                }
                collect_badges(v, out);
            }
        }
        JsonValue::Array(items) => {
            for item in items {
                collect_badges(item, out);
            }
        }
        _ => {}
    }
}

fn assert_zero_proved_badges(doc: &JsonValue, label: &str) {
    let badges = doc
        .get("badges")
        .unwrap_or_else(|| panic!("{label}: missing 'badges' object"));
    assert_eq!(
        badges.get("proved").and_then(JsonValue::as_u64),
        Some(0),
        "{label}: expected badges.proved == 0 without --certify-lean, got {badges:?}"
    );
    let lean_cert = doc
        .get("lean_certification")
        .unwrap_or_else(|| panic!("{label}: missing 'lean_certification' object"));
    assert_eq!(
        lean_cert.get("enabled").and_then(JsonValue::as_bool),
        Some(false),
        "{label}: expected lean_certification.enabled == false without --certify-lean"
    );
    let mut all_badges = Vec::new();
    collect_badges(doc, &mut all_badges);
    assert!(
        !all_badges.iter().any(|b| b == "[PROVED]"),
        "{label}: found uncertified [PROVED] badge without --certify-lean: {all_badges:?}"
    );
}

fn assert_real_bwrap_lean_certified(doc: &JsonValue, label: &str, min_proved: u64) {
    let lean_cert = doc
        .get("lean_certification")
        .unwrap_or_else(|| panic!("{label}: missing 'lean_certification' object"));
    assert_eq!(
        lean_cert.get("enabled").and_then(JsonValue::as_bool),
        Some(true),
        "{label}: expected lean_certification.enabled == true"
    );
    assert_eq!(
        lean_cert.get("sandboxed").and_then(JsonValue::as_bool),
        Some(true),
        "{label}: expected lean_certification.sandboxed == true (real bwrap)"
    );
    let checked = lean_cert
        .get("checked")
        .and_then(JsonValue::as_u64)
        .unwrap_or(0);
    let certified = lean_cert
        .get("certified")
        .and_then(JsonValue::as_u64)
        .unwrap_or(0);
    let failed = lean_cert
        .get("failed")
        .and_then(JsonValue::as_u64)
        .unwrap_or(u64::MAX);
    assert!(
        checked >= 1 && certified >= 1 && failed == 0,
        "{label}: expected real Lean 4 certification (checked={checked}, certified={certified}, failed={failed})"
    );
    let proved = doc
        .get("badges")
        .and_then(|b| b.get("proved"))
        .and_then(JsonValue::as_u64)
        .unwrap_or(0);
    assert!(
        proved >= min_proved,
        "{label}: expected badges.proved >= {min_proved} after --certify-lean, got {proved}"
    );
    let mut all_badges = Vec::new();
    collect_badges(doc, &mut all_badges);
    assert!(
        all_badges.iter().any(|b| b == "[PROVED]"),
        "{label}: expected at least one [PROVED] item after --certify-lean"
    );
}

#[test]
fn cli_probe_badge_honesty_and_certify_lean() {
    let tmp = fresh_temp_dir("probe");
    let scratch_dir = tmp.join(".scratch");
    let cas_dir = tmp.join(".cas");
    fs::create_dir_all(&cas_dir).unwrap();

    // 1. Default `wrela probe` without `--certify-lean`: ZERO `[PROVED]` badges
    let out_uncert = run_wrela(&[
        "probe",
        "specs/algorithms/search_argmin.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        out_uncert.status.success(),
        "probe without --certify-lean failed: {}",
        String::from_utf8_lossy(&out_uncert.stderr)
    );
    let json_uncert = parse_stdout_json(&out_uncert, "probe_uncert");
    assert_zero_proved_badges(&json_uncert, "probe_uncert");
    assert!(json_uncert.req_bool("scratch_cleaned").unwrap());
    assert!(
        !scratch_dir.exists(),
        ".scratch/ must have zero leftovers after uncertified probe"
    );

    // 2. `wrela probe --certify-lean`: real `bwrap` + Lean 4 awards `[PROVED]`
    let out_cert = run_wrela(&[
        "probe",
        "specs/algorithms/search_argmin.wrela",
        "--certify-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        out_cert.status.success(),
        "probe --certify-lean failed: {}",
        String::from_utf8_lossy(&out_cert.stderr)
    );
    let json_cert = parse_stdout_json(&out_cert, "probe_cert");
    assert_real_bwrap_lean_certified(&json_cert, "probe_cert", 1);
    let findings = json_cert.req_array("findings").unwrap();
    assert!(
        findings.iter().any(|f| {
            f.get("badge").and_then(JsonValue::as_str) == Some("[PROVED]")
                && f.get("lean_certified").and_then(JsonValue::as_bool) == Some(true)
        }),
        "expected at least one Lean-certified [PROVED] finding in probe --certify-lean"
    );
    assert!(
        !scratch_dir.exists(),
        ".scratch/ must have zero leftovers after certified probe"
    );

    // 3. Human-readable summary surfaces badges and Lean certification counts cleanly
    let out_human = run_wrela(&[
        "probe",
        "specs/algorithms/search_argmin.wrela",
        "--certify-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
    ]);
    assert!(
        out_human.status.success(),
        "human probe --certify-lean failed: {}",
        String::from_utf8_lossy(&out_human.stderr)
    );
    let human_stdout = String::from_utf8_lossy(&out_human.stdout);
    assert!(
        human_stdout.contains("lean-cert (bwrap=true):") && human_stdout.contains("[PROVED]="),
        "human probe summary missing lean-cert/badges line:\n{human_stdout}"
    );
    assert!(!scratch_dir.exists());
    assert_eq!(fs::read_dir(&cas_dir).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_imply_badge_honesty_and_certify_lean() {
    let tmp = fresh_temp_dir("imply");
    let scratch_dir = tmp.join(".scratch");
    let cas_dir = tmp.join(".cas");
    fs::create_dir_all(&cas_dir).unwrap();

    // 1. `wrela imply specs/machines/sealed_auction.wrela --json` (no --certify-lean):
    //    inductive_invariant / irreversible_latch / monotonic_state MUST be [SMT-UNSAT-CORE], NEVER [PROVED].
    let out_auc = run_wrela(&[
        "imply",
        "specs/machines/sealed_auction.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        out_auc.status.success(),
        "imply sealed_auction failed: {}",
        String::from_utf8_lossy(&out_auc.stderr)
    );
    let json_auc = parse_stdout_json(&out_auc, "imply_sealed_auction_uncert");
    assert_zero_proved_badges(&json_auc, "imply_sealed_auction_uncert");
    let implications = json_auc.req_array("implications").unwrap();
    for cat in [
        "inductive_invariant",
        "irreversible_latch",
        "monotonic_state",
    ] {
        assert!(
            implications.iter().any(|i| {
                i.get("category").and_then(JsonValue::as_str) == Some(cat)
                    && i.get("badge").and_then(JsonValue::as_str) == Some("[SMT-UNSAT-CORE]")
            }),
            "expected {cat} downgraded to [SMT-UNSAT-CORE]: {implications:?}"
        );
    }
    assert!(!scratch_dir.exists());

    // 2. `wrela imply specs/machines/bft_payment_cluster.wrela --json` (no --certify-lean):
    //    value_conservation MUST be [SMT-UNSAT-CORE], ZERO [PROVED] badges.
    let out_bft = run_wrela(&[
        "imply",
        "specs/machines/bft_payment_cluster.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(!out_bft.status.success());
    let json_bft = parse_stdout_json(&out_bft, "imply_bft_uncert");
    assert_zero_proved_badges(&json_bft, "imply_bft_uncert");
    assert!(
        json_bft.req_array("implications").unwrap().iter().any(|i| {
            i.get("category").and_then(JsonValue::as_str) == Some("value_conservation")
                && i.get("badge").and_then(JsonValue::as_str) == Some("[SMT-UNSAT-CORE]")
        }),
        "expected value_conservation downgraded to [SMT-UNSAT-CORE]"
    );
    assert!(!scratch_dir.exists());

    // 3. `wrela imply cas_seed/cheats/extended/secret_branch_leak.wrela`:
    //    without `--certify-lean` -> 0 `[PROVED]`; with `--certify-lean` -> real `bwrap` + Lean 4 `[PROVED]`.
    let out_leak_uncert = run_wrela(&[
        "imply",
        "cas_seed/cheats/extended/secret_branch_leak.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(!out_leak_uncert.status.success());
    let json_leak_uncert = parse_stdout_json(&out_leak_uncert, "imply_leak_uncert");
    assert_zero_proved_badges(&json_leak_uncert, "imply_leak_uncert");
    assert!(!scratch_dir.exists());

    let out_leak_cert = run_wrela(&[
        "imply",
        "cas_seed/cheats/extended/secret_branch_leak.wrela",
        "--certify-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(!out_leak_cert.status.success());
    let json_leak_cert = parse_stdout_json(&out_leak_cert, "imply_leak_cert");
    assert_real_bwrap_lean_certified(&json_leak_cert, "imply_leak_cert", 1);
    assert!(
        json_leak_cert
            .req_array("impossibilities")
            .unwrap()
            .iter()
            .any(|imp| {
                imp.get("badge").and_then(JsonValue::as_str) == Some("[PROVED]")
                    && imp.get("lean_certified").and_then(JsonValue::as_bool) == Some(true)
            }),
        "expected Lean-certified [PROVED] secret leak impossibility"
    );
    assert!(!scratch_dir.exists());
    assert_eq!(fs::read_dir(&cas_dir).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_lint_spec_badge_honesty_and_certify_lean() {
    let tmp = fresh_temp_dir("lint");
    let scratch_dir = tmp.join(".scratch");
    let cas_dir = tmp.join(".cas");
    fs::create_dir_all(&cas_dir).unwrap();

    // 1. `wrela lint-spec cas_seed/cheats/extended/garden_of_eden.wrela --json` WITHOUT `--certify-lean`:
    //    inductively unreachable `eden_backdoor` MUST emit `[SMT-UNSAT-CORE]`, ZERO `[PROVED]`.
    let out_goe_uncert = run_wrela(&[
        "lint-spec",
        "cas_seed/cheats/extended/garden_of_eden.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(!out_goe_uncert.status.success());
    let json_goe_uncert = parse_stdout_json(&out_goe_uncert, "lint_goe_uncert");
    assert_zero_proved_badges(&json_goe_uncert, "lint_goe_uncert");
    assert!(
        json_goe_uncert
            .req_array("garden_of_eden")
            .unwrap()
            .iter()
            .any(|g| {
                g.get("handler").and_then(JsonValue::as_str) == Some("eden_backdoor")
                    && g.get("inductively_proved_unreachable")
                        .and_then(JsonValue::as_bool)
                        == Some(true)
                    && g.get("badge").and_then(JsonValue::as_str) == Some("[SMT-UNSAT-CORE]")
            }),
        "expected inductively unreachable eden_backdoor downgraded to [SMT-UNSAT-CORE]"
    );
    assert!(!scratch_dir.exists());

    // 2. `wrela lint-spec cas_seed/cheats/extended/garden_of_eden.wrela --certify-lean --json`:
    //    real `bwrap` + Lean 4 certifies `eden_backdoor` and `step` and awards `[PROVED]`.
    let out_goe_cert = run_wrela(&[
        "lint-spec",
        "cas_seed/cheats/extended/garden_of_eden.wrela",
        "--certify-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(!out_goe_cert.status.success());
    let json_goe_cert = parse_stdout_json(&out_goe_cert, "lint_goe_cert");
    assert_real_bwrap_lean_certified(&json_goe_cert, "lint_goe_cert", 2);
    assert!(
        json_goe_cert
            .req_array("garden_of_eden")
            .unwrap()
            .iter()
            .any(|g| {
                g.get("handler").and_then(JsonValue::as_str) == Some("eden_backdoor")
                    && g.get("badge").and_then(JsonValue::as_str) == Some("[PROVED]")
                    && g.get("lean_certified").and_then(JsonValue::as_bool) == Some(true)
            }),
        "expected Lean-certified [PROVED] eden_backdoor under --certify-lean"
    );
    assert!(!scratch_dir.exists());

    // 3. `wrela lint-spec specs/machines/seats.wrela` WITHOUT vs WITH `--certify-lean`:
    let out_seats_uncert = run_wrela(&[
        "lint-spec",
        "specs/machines/seats.wrela",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        out_seats_uncert.status.success(),
        "lint-spec seats without --certify-lean failed: {}",
        String::from_utf8_lossy(&out_seats_uncert.stderr)
    );
    let json_seats_uncert = parse_stdout_json(&out_seats_uncert, "lint_seats_uncert");
    assert_zero_proved_badges(&json_seats_uncert, "lint_seats_uncert");
    assert!(!scratch_dir.exists());

    let out_seats_cert = run_wrela(&[
        "lint-spec",
        "specs/machines/seats.wrela",
        "--certify-lean",
        "--scratch-dir",
        scratch_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        out_seats_cert.status.success(),
        "lint-spec seats --certify-lean failed: {}",
        String::from_utf8_lossy(&out_seats_cert.stderr)
    );
    let json_seats_cert = parse_stdout_json(&out_seats_cert, "lint_seats_cert");
    assert_real_bwrap_lean_certified(&json_seats_cert, "lint_seats_cert", 2);
    assert!(!scratch_dir.exists());
    assert_eq!(fs::read_dir(&cas_dir).unwrap().count(), 0);

    let _ = fs::remove_dir_all(&tmp);
}
