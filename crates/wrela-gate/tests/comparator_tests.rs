use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_gate::cas::{AdmissionReceipt, CasStore, ReceiptBody, ReceiptKind, ReceiptTelemetry};
use wrela_gate::comparator::*;
use wrela_gate::elf::encode_program_bytes;
use wrela_gate::json::JsonValue;
use wrela_gate::kernel_id::{CoreKernelId, TargetConeId};
use wrela_gate::policy::{CompositionStyle, classify_rv64_niche};
use wrela_gate::scratch::{TempDirGuard, reject_path_overlapping_cas};
use wrela_gate::zstd_codec::{
    ZSTD_MAGIC, is_zstd_bytes, maybe_decompress_zstd, zstd_compress, zstd_decompress,
};
use wrela_spec::{
    CHALLENGE_DEF_NAMES, CHALLENGE_THEOREM_NAMES, CostBound, CostVec, LoweredSpec, sha256,
};

static TEMP_COMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn six_kernel_report_json(
    judgement: &str,
    sandboxed: bool,
    kernel_statuses: &[(&str, &str, &str)],
    extra_stages: &[(&str, &str, &str)],
) -> String {
    let mut kr_entries = Vec::new();
    for &(name, j, msg) in kernel_statuses {
        kr_entries.push((
            name.to_string(),
            JsonValue::object(vec![
                ("judgement", JsonValue::from(j)),
                (
                    "output",
                    JsonValue::object(vec![(
                        "proc",
                        JsonValue::object(vec![
                            ("stdout", JsonValue::from("")),
                            ("stderr", JsonValue::from(msg)),
                        ]),
                    )]),
                ),
            ]),
        ));
    }

    let mut report_entries = vec![
        (
            "config".to_string(),
            build_comparator_config_json(
                "Challenge",
                "Solution",
                CHALLENGE_DEF_NAMES,
                CHALLENGE_THEOREM_NAMES,
            ),
        ),
        ("kernel_reports".to_string(), JsonValue::Object(kr_entries)),
    ];

    for &(stage, j, msg) in extra_stages {
        report_entries.push((
            stage.to_string(),
            JsonValue::object(vec![
                ("judgement", JsonValue::from(j)),
                (
                    "output",
                    JsonValue::object(vec![(
                        "str",
                        JsonValue::object(vec![("string", JsonValue::from(msg))]),
                    )]),
                ),
            ]),
        ));
    }

    JsonValue::object(vec![
        ("version", JsonValue::from("0.1.0")),
        ("sandboxed", JsonValue::Bool(sandboxed)),
        ("judgement", JsonValue::from(judgement)),
        ("report", JsonValue::Object(report_entries)),
    ])
    .to_compact_string()
}

const ALL_SIX_OK: &[(&str, &str, &str)] = &[
    ("Lean default", "success", ""),
    ("Lean paranoid", "success", ""),
    ("lean4lean", "success", ""),
    ("nanoda", "success", ""),
    ("con-leche", "success", ""),
    ("con-ron", "success", ""),
];

#[test]
fn accepts_valid_sandboxed_six_of_six_verdict() {
    let raw = six_kernel_report_json(
        "accepted",
        true,
        ALL_SIX_OK,
        &[
            ("compare_statements", "success", ""),
            ("check_axioms", "success", ""),
        ],
    );
    let v = parse_comparator_report(&raw).expect("valid report must parse");
    assert!(v.accepted);
    assert!(v.sandboxed);
    assert_eq!(v.kernels_ok, 6);
    assert_eq!(v.kernels_total, 6);
    assert_eq!(v.failure_stage, None);
    assert!(v.decls.contains(&"candidate_total_correct".to_string()));
}

#[test]
fn rejects_partial_kernel_failure_5_of_6() {
    let five_of_six = [
        ("Lean default", "success", ""),
        ("Lean paranoid", "success", ""),
        ("lean4lean", "success", ""),
        ("nanoda", "failure", "type mismatch in proof term"),
        ("con-leche", "success", ""),
        ("con-ron", "success", ""),
    ];
    let raw = six_kernel_report_json("accepted", true, &five_of_six, &[]);
    let v = parse_comparator_report(&raw).unwrap();
    assert!(!v.accepted, "5/6 kernels MUST be rejected");
    assert_eq!(v.kernels_ok, 5);
    assert_eq!(v.kernels_total, 6);
    assert_eq!(v.failure_stage.as_deref(), Some("kernel_reports"));
    assert!(v.failure_reason.unwrap().contains("nanoda"));
}

#[test]
fn rejects_fewer_than_six_kernels_even_if_all_pass() {
    let only_five = &ALL_SIX_OK[..5];
    let raw = six_kernel_report_json("accepted", true, only_five, &[]);
    let v = parse_comparator_report(&raw).unwrap();
    assert!(!v.accepted, "fewer than 6 kernels MUST be rejected");
    assert_eq!(v.kernels_ok, 5);
    assert_eq!(v.kernels_total, 5);
}

#[test]
fn rejects_unsandboxed_report() {
    let raw = six_kernel_report_json("accepted", false, ALL_SIX_OK, &[]);
    let v = parse_comparator_report(&raw).unwrap();
    assert!(!v.accepted, "unsandboxed run MUST be rejected");
    assert!(!v.sandboxed);
    assert_eq!(v.failure_stage.as_deref(), Some("sandbox"));
}

#[test]
fn rejects_axiom_statement_and_build_failures() {
    let axiom_fail = six_kernel_report_json(
        "rejected",
        true,
        ALL_SIX_OK,
        &[("check_axioms", "failure", "forbidden axiom: sorryAx")],
    );
    let v1 = parse_comparator_report(&axiom_fail).unwrap();
    assert!(!v1.accepted);
    assert_eq!(v1.failure_stage.as_deref(), Some("check_axioms"));
    assert!(v1.failure_reason.unwrap().contains("sorryAx"));

    let stmt_fail = six_kernel_report_json(
        "rejected",
        true,
        ALL_SIX_OK,
        &[(
            "compare_statements",
            "failure",
            "candidate_total_correct type mismatch",
        )],
    );
    let v2 = parse_comparator_report(&stmt_fail).unwrap();
    assert!(!v2.accepted);
    assert_eq!(v2.failure_stage.as_deref(), Some("compare_statements"));

    let build_fail = six_kernel_report_json(
        "rejected",
        true,
        &[],
        &[("build_solution", "failure", "unknown identifier 'foo'")],
    );
    let v3 = parse_comparator_report(&build_fail).unwrap();
    assert!(!v3.accepted);
    assert_eq!(v3.failure_stage.as_deref(), Some("build_solution"));
}

#[test]
fn emits_stage2_checker_and_compiler_challenge_and_verifies_k1_slot() {
    let k1_words = [0x0000_0513u32, 0x0000_8067u32];
    let cost = CostBound::from_linear(2, 10, 0, 0, 0, 0, 0, 0);
    let lean = emit_checker_challenge_lean(&k1_words, &cost).unwrap();
    assert!(lean.contains("def checkerCostBound : WrelaCore.Constitution.CostBound := sorry"));
    assert!(lean.contains("WrelaCore.Constitution.CheckerSound checkerWords checkerCostBound"));
    assert!(lean.contains("0x00000513#32, 0x00008067#32"));

    let comp_lean = emit_compiler_challenge_lean(&k1_words, &cost).unwrap();
    assert!(comp_lean.contains("def compilerCostBound : WrelaCore.Constitution.CostBound := sorry"));
    assert!(comp_lean.contains("WrelaCore.Constitution.CompilerSound compilerWords compilerCostBound"));

    let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let cas_dir = std::env::temp_dir().join(format!(
        "wrela_comp_k1_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&cas_dir);
    let cas = CasStore::new(&cas_dir);
    let kid = CoreKernelId::new(sha256(b"k_v1"));
    let bin_bytes = encode_program_bytes(&k1_words);
    let bin_digest = sha256(&bin_bytes);

    assert!(verify_checker_mode(&CheckerMode::Root, &cas, kid).is_ok());
    assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, kid).is_err());

    let ch_exp = b"{\"in\":1}\n";
    let pf_exp = b"{\"in\":2}\n";
    let receipt = AdmissionReceipt::new(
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
            bin_digest,
            challenge_export_digest: Some(sha256(ch_exp)),
            proof_export_digest: Some(sha256(pf_exp)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: cost,
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec {
                alu: 12,
                mem: 0,
                branch: 0,
                mul_div: 0,
            },
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&k1_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: ALL_SIX_OK.iter().map(|k| k.0.to_string()).collect(),
        },
        ReceiptTelemetry::now(1),
    );
    cas.admit_verified_checker(&receipt, &[bin_bytes.as_slice(), ch_exp, pf_exp])
        .unwrap();

    assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, kid).is_ok());
    let other_kid = CoreKernelId::new(sha256(b"k_v2"));
    assert!(verify_checker_mode(&CheckerMode::VerifiedK1(bin_digest), &cas, other_kid).is_err());

    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn c1_validate_stdlib_module_name_blocks_reserved_and_invalid_names() {
    for bad in [
        "",
        "Init",
        "Init.Core",
        "Std",
        "Lean",
        "Wrela",
        "WrelaCore",
        "WrelaTargets",
        "WrelaCI",
        "WrelaCore.Semantics",
        "Challenge",
        "Solution",
        "Core",
        "Lake",
        "../Evil",
        "Foo/Bar",
        "Foo.Bar",
        "123Bad",
        "_Under",
        "bad-name",
        "bad name",
    ] {
        assert!(
            validate_stdlib_module_name(bad).is_err(),
            "expected validate_stdlib_module_name to reject `{bad}`"
        );
    }
    for ok in ["CommonLemmas", "SharedLib", "My_Lib2", "Rv64Helpers"] {
        assert!(
            validate_stdlib_module_name(ok).is_ok(),
            "expected validate_stdlib_module_name to accept `{ok}`"
        );
    }
}

#[test]
fn c2_h5_bwrap_sandbox_hides_env_secrets_masks_home_and_enforces_rw_and_ro() {
    let sol_ws = TempWorkspace::create("bwrap_test").expect("create sol_ws");

    let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let outside_dir = PathBuf::from("/var/tmp").join(format!(
        "wrela_bwrap_outside_{}_{seq}",
        std::process::id()
    ));
    fs::create_dir_all(&outside_dir).expect("create outside host dir");

    // 1. Inside writable `sol_ws`, shell executes and writes succeed.
    let ok_out = run_in_bwrap_sandbox(
        sol_ws.path(),
        true,
        &[],
        &[
            OsStr::new("/bin/sh"),
            OsStr::new("-c"),
            OsStr::new("echo ok > inside.txt && echo ok"),
        ],
        &[],
    )
    .expect("bwrap execution must succeed");
    assert!(
        ok_out.status.success(),
        "expected bwrap inside write to succeed, stderr={}",
        String::from_utf8_lossy(&ok_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_out.stdout).trim(), "ok");
    assert_eq!(
        fs::read_to_string(sol_ws.path().join("inside.txt"))
            .unwrap()
            .trim(),
        "ok"
    );

    // 2. Writing outside `sol_ws` into host directory MUST fail and leave no file on host!
    let escape_target = outside_dir.join("escaped.txt");
    let bad_cmd = format!("echo pwn > '{}'", escape_target.display());
    let bad_out = run_in_bwrap_sandbox(
        sol_ws.path(),
        true,
        &[],
        &[OsStr::new("/bin/sh"), OsStr::new("-c"), OsStr::new(&bad_cmd)],
        &[],
    )
    .expect("bwrap execution must return Output");
    assert!(
        !bad_out.status.success(),
        "bwrap MUST block writes outside sol_ws!"
    );
    assert!(
        !escape_target.exists(),
        "escaped file must NOT exist on host filesystem"
    );

    // 3. `writable == false` MUST block writing even inside `sol_ws`!
    let ro_out = run_in_bwrap_sandbox(
        sol_ws.path(),
        false,
        &[],
        &[
            OsStr::new("/bin/sh"),
            OsStr::new("-c"),
            OsStr::new("echo ro_fail > ro_blocked.txt"),
        ],
        &[],
    )
    .expect("read-only bwrap execution must return Output");
    assert!(
        !ro_out.status.success(),
        "bwrap with writable=false MUST block writes inside work_dir"
    );
    assert!(!sol_ws.path().join("ro_blocked.txt").exists());

    // 4. Host `$HOME` is masked by empty `--tmpfs /home` and `$HOME` inside sandbox is `/tmp/home`!
    let real_home = std::env::var("HOME").unwrap_or_else(|_| "/home".to_string());
    let home_probe = format!(
        "printf 'HOME=%s\\n' \"$HOME\"; ls -A /home | wc -l; test -e '{}' && echo LEAKED || echo MASKED",
        real_home
    );
    let home_out = run_in_bwrap_sandbox(
        sol_ws.path(),
        false,
        &[],
        &[OsStr::new("/bin/sh"), OsStr::new("-c"), OsStr::new(&home_probe)],
        &[],
    )
    .expect("home probe must succeed");
    assert!(home_out.status.success());
    let home_txt = String::from_utf8_lossy(&home_out.stdout);
    let home_lines: Vec<&str> = home_txt.lines().map(str::trim).collect();
    assert_eq!(home_lines.first().copied(), Some("HOME=/tmp/home"));
    assert_eq!(
        home_lines.get(1).copied(),
        Some("0"),
        "/home must be empty tmpfs when no /home readable_paths are bound, got:\n{home_txt}"
    );
    if real_home.starts_with("/home/") || real_home.starts_with("/root") {
        assert_eq!(
            home_lines.get(2).copied(),
            Some("MASKED"),
            "real host $HOME must be masked inside sandbox, got:\n{home_txt}"
        );
    }

    // 5. Host env secrets are completely hidden by both `cmd.env_clear()` and `bwrap --clearenv`!
    let bwrap_bin = find_exe_on_path("bwrap").expect("bwrap on PATH");
    let bwrap_args = build_bwrap_args(
        sol_ws.path(),
        false,
        &[],
        &[
            OsStr::new("/bin/sh"),
            OsStr::new("-c"),
            OsStr::new("printf 'SECRET=%s\\nCARGO=%s\\n' \"${WRELA_TEST_SECRET:-UNSET}\" \"${CARGO_MANIFEST_DIR:-UNSET}\""),
        ],
        &[],
    );
    let secret_out = Command::new(&bwrap_bin)
        .env("WRELA_TEST_SECRET", "topsecret")
        .args(&bwrap_args)
        .output()
        .expect("bwrap --clearenv probe must succeed");
    assert!(secret_out.status.success());
    let secret_txt = String::from_utf8_lossy(&secret_out.stdout);
    assert!(
        secret_txt.contains("SECRET=UNSET"),
        "WRELA_TEST_SECRET leaked into sandbox: {secret_txt}"
    );
    assert!(
        secret_txt.contains("CARGO=UNSET"),
        "CARGO_MANIFEST_DIR leaked into sandbox: {secret_txt}"
    );

    let env_out = run_in_bwrap_sandbox(
        sol_ws.path(),
        false,
        &[],
        &[
            OsStr::new("/bin/sh"),
            OsStr::new("-c"),
            OsStr::new("printf 'CARGO=%s\\nSECRET=%s\\n' \"${CARGO_MANIFEST_DIR:-UNSET}\" \"${WRELA_TEST_SECRET:-UNSET}\""),
        ],
        &[],
    )
    .expect("env probe must succeed");
    assert!(env_out.status.success());
    let env_txt = String::from_utf8_lossy(&env_out.stdout);
    assert!(env_txt.contains("CARGO=UNSET"), "got: {env_txt}");
    assert!(env_txt.contains("SECRET=UNSET"), "got: {env_txt}");

    let _ = fs::remove_dir_all(&outside_dir);
}

#[test]
fn h2_verify_challenge_and_solution_rejects_both_lean_and_export() {
    let err = verify_challenge_and_solution(
        Path::new("."),
        "import WrelaCore.Constitution.Bridge\n",
        Some("theorem x : True := trivial\n"),
        Some(b"{}\n"),
        &[],
        CHALLENGE_DEF_NAMES,
        CHALLENGE_THEOREM_NAMES,
    )
    .expect_err("providing both --solution-lean and --solution-export MUST fail");
    assert!(
        matches!(err, ComparatorError::InvalidInput(ref m) if m.contains("not both")),
        "unexpected error: {err:?}"
    );
}

#[test]
fn h3_h4_export_semantic_const_check_and_axiom_check_and_lake_check_report() {
    let ndjson_with_const = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"CommonLemmas\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"shared_bound\"}}\n",
        "{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"thm\":{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":1,\"value\":1}}\n",
    );
    assert!(export_references_any_const(
        ndjson_with_const.as_bytes(),
        &["CommonLemmas.shared_bound".to_string()],
    ));
    assert!(!export_references_any_const(
        ndjson_with_const.as_bytes(),
        &["CommonLemmas.other_lemma".to_string()],
    ));

    let ndjson_spoof = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"CommonLemmas.shared_bound\"}}\n",
        "{\"ie\":1,\"strVal\":\"CommonLemmas.shared_bound\"}\n",
        "{\"ie\":2,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":1,\"type\":1}}\n",
    );
    assert!(
        !export_references_any_const(
            ndjson_spoof.as_bytes(),
            &["CommonLemmas.shared_bound".to_string()],
        ),
        "binder/string spoof must NOT count as semantic constant reference"
    );

    let ndjson_ok_ax = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"Quot\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"sound\"}}\n",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0}}\n",
    );
    assert!(verify_export_axioms_permitted(ndjson_ok_ax.as_bytes()).is_ok());

    for bad_ax_ndjson in [
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Lean\"}}\n{\"in\":2,\"str\":{\"pre\":1,\"str\":\"ofReduceBool\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"EvilAxiom\"}}\n{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
    ] {
        assert!(
            verify_export_axioms_permitted(bad_ax_ndjson.as_bytes()).is_err(),
            "expected forbidden axiom rejection for {bad_ax_ndjson}"
        );
    }

    let mut kr_entries = Vec::new();
    for &(name, j, _) in ALL_SIX_OK {
        kr_entries.push((
            name.to_string(),
            JsonValue::object(vec![
                ("judgement", JsonValue::from(j)),
                (
                    "output",
                    JsonValue::object(vec![(
                        "str",
                        JsonValue::object(vec![("string", JsonValue::from(""))]),
                    )]),
                ),
            ]),
        ));
    }
    let check_ok_json = JsonValue::object(vec![
        ("version", JsonValue::from("0.1.0")),
        ("sandboxed", JsonValue::Bool(true)),
        ("judgement", JsonValue::from("accepted")),
        (
            "report",
            JsonValue::object(vec![
                (
                    "resolve_dependencies",
                    JsonValue::object(vec![("judgement", JsonValue::from("skipped"))]),
                ),
                (
                    "build_report",
                    JsonValue::object(vec![("judgement", JsonValue::from("skipped"))]),
                ),
                (
                    "check_axioms",
                    JsonValue::object(vec![("judgement", JsonValue::from("success"))]),
                ),
                ("kernel_reports", JsonValue::Object(kr_entries)),
            ]),
        ),
    ])
    .to_compact_string();
    let v_ok =
        parse_check_report(&check_ok_json, vec!["CommonLemmas.shared_bound".into()]).unwrap();
    assert!(v_ok.accepted);
    assert_eq!(v_ok.kernels_ok, 6);

    let check_bad_ax = check_ok_json.replace(
        "\"check_axioms\":{\"judgement\":\"success\"}",
        "\"check_axioms\":{\"judgement\":\"failure\"}",
    );
    let v_bad = parse_check_report(&check_bad_ax, vec![]).unwrap();
    assert!(!v_bad.accepted);
    assert_eq!(v_bad.failure_stage.as_deref(), Some("check_axioms"));
}

#[test]
fn m8_keyed_env_markers_and_strict_report_config_validation() {
    let noisy_stdout = "\
warning: some unrelated lake message
WRELA_ENV_LEAN=/opt/lean/bin/lean
WRELA_ENV_LEANEXPORT=/opt/lean/bin/leanexport
WRELA_ENV_SYSROOT=/opt/lean
WRELA_ENV_LEAN_PATH=/repo/.lake/build/lib/lean
WRELA_ENV_LD_LIBRARY_PATH=
trailing noise
";
    let env = parse_trusted_lean_env_markers(noisy_stdout).expect("keyed markers must parse");
    assert_eq!(env.lean_bin, PathBuf::from("/opt/lean/bin/lean"));
    assert_eq!(
        env.leanexport_bin,
        Some(PathBuf::from("/opt/lean/bin/leanexport"))
    );
    assert_eq!(env.lean_sysroot, Some(PathBuf::from("/opt/lean")));
    assert_eq!(env.lean_path, "/repo/.lake/build/lib/lean");
    assert_eq!(
        env.lean_path_with_appended(None, Path::new("/tmp/sol_ws")),
        "/repo/.lake/build/lib/lean:/tmp/sol_ws"
    );
    assert_eq!(
        env.lean_path_with_appended(Some(Path::new("/tmp/ro_stdlib")), Path::new("/tmp/sol_ws")),
        "/repo/.lake/build/lib/lean:/tmp/ro_stdlib:/tmp/sol_ws"
    );

    let missing_cfg = r#"{
            "sandboxed": true,
            "judgement": "accepted",
            "report": {
                "compare_statements": {"judgement": "success"},
                "check_axioms": {"judgement": "success"},
                "kernel_reports": {
                    "Lean default": {"judgement": "success"},
                    "Lean paranoid": {"judgement": "success"},
                    "lean4lean": {"judgement": "success"},
                    "nanoda": {"judgement": "success"},
                    "con-leche": {"judgement": "success"},
                    "con-ron": {"judgement": "success"}
                }
            }
        }"#;
    assert!(matches!(
        parse_comparator_report(missing_cfg),
        Err(ComparatorError::MalformedReport(_))
    ));

    let null_cfg = missing_cfg.replace(
        "\"compare_statements\":",
        "\"config\": null, \"compare_statements\":",
    );
    assert!(matches!(
        parse_comparator_report(&null_cfg),
        Err(ComparatorError::MalformedReport(_))
    ));

    let raw_valid = six_kernel_report_json(
        "accepted",
        true,
        ALL_SIX_OK,
        &[
            ("compare_statements", "success", ""),
            ("check_axioms", "success", ""),
        ],
    );
    let wrong_ch =
        raw_valid.replace("\"challenge_module\":\"Challenge\"", "\"challenge_module\":\"Evil\"");
    let v_ch = parse_comparator_report(&wrong_ch).unwrap();
    assert!(!v_ch.accepted);
    assert_eq!(v_ch.failure_stage.as_deref(), Some("config"));

    let wrong_sol =
        raw_valid.replace("\"solution_module\":\"Solution\"", "\"solution_module\":\"Evil\"");
    let v_sol = parse_comparator_report(&wrong_sol).unwrap();
    assert!(!v_sol.accepted);
    assert_eq!(v_sol.failure_stage.as_deref(), Some("config"));

    for ext_key in ["external_kernels", "external_kernels?"] {
        let with_ext = raw_valid.replace(
            "\"permitted_axioms\":",
            &format!("\"{ext_key}\":{{\"fake\":[\"/bin/true\"]}},\"permitted_axioms\":"),
        );
        let v_ext = parse_comparator_report(&with_ext).unwrap();
        assert!(!v_ext.accepted, "{ext_key} with non-empty map MUST be rejected");
        assert_eq!(v_ext.failure_stage.as_deref(), Some("config"));
    }

    let with_null_ext = raw_valid.replace(
        "\"permitted_axioms\":",
        "\"external_kernels\":null,\"permitted_axioms\":",
    );
    assert!(parse_comparator_report(&with_null_ext).unwrap().accepted);

    let with_empty_ext = raw_valid.replace(
        "\"permitted_axioms\":",
        "\"external_kernels\":{},\"permitted_axioms\":",
    );
    assert!(parse_comparator_report(&with_empty_ext).unwrap().accepted);
}

#[test]
fn h2_h3_rejects_missing_or_skipped_mandatory_stages_duplicate_keys_and_mismatched_config() {
    let missing_cmp = six_kernel_report_json(
        "accepted",
        true,
        ALL_SIX_OK,
        &[("check_axioms", "success", "")],
    );
    let v_mc = parse_comparator_report(&missing_cmp).unwrap();
    assert!(!v_mc.accepted);
    assert_eq!(v_mc.failure_stage.as_deref(), Some("compare_statements"));

    let skipped_ax = six_kernel_report_json(
        "accepted",
        true,
        ALL_SIX_OK,
        &[
            ("compare_statements", "success", ""),
            ("check_axioms", "skipped", ""),
        ],
    );
    let v_sa = parse_comparator_report(&skipped_ax).unwrap();
    assert!(!v_sa.accepted);
    assert_eq!(v_sa.failure_stage.as_deref(), Some("check_axioms"));

    let raw_valid = six_kernel_report_json(
        "accepted",
        true,
        ALL_SIX_OK,
        &[
            ("compare_statements", "success", ""),
            ("check_axioms", "success", ""),
        ],
    );
    let tampered_cfg = raw_valid.replace(
        "\"Classical.choice\"",
        "\"Classical.choice\",\"sorryAx\"",
    );
    let v_cfg = parse_comparator_report(&tampered_cfg).unwrap();
    assert!(!v_cfg.accepted);
    assert_eq!(v_cfg.failure_stage.as_deref(), Some("config"));

    let v_wrong_thms =
        parse_comparator_report_for(&raw_valid, CHECKER_DEF_NAMES, CHECKER_THEOREM_NAMES)
            .unwrap();
    assert!(!v_wrong_thms.accepted);
    assert_eq!(v_wrong_thms.failure_stage.as_deref(), Some("config"));

    let dup_kernel_json = r#"{
            "sandboxed": true,
            "judgement": "accepted",
            "report": {
                "config": {
                    "challenge_module": "Challenge",
                    "solution_module": "Solution",
                    "definition_names": ["candidateWords", "candidateCostBound"],
                    "theorem_names": ["candidate_words_exact", "candidate_cost_exact", "candidate_total_correct", "candidate_budget_ok", "spec_non_vacuous"],
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
                },
                "compare_statements": {"judgement": "success"},
                "check_axioms": {"judgement": "success"},
                "kernel_reports": {
                    "Lean default": {"judgement": "success"},
                    "Lean default": {"judgement": "success"},
                    "Lean paranoid": {"judgement": "success"},
                    "lean4lean": {"judgement": "success"},
                    "nanoda": {"judgement": "success"},
                    "con-leche": {"judgement": "success"}
                }
            }
        }"#;
    assert!(matches!(
        parse_comparator_report(dup_kernel_json),
        Err(ComparatorError::MalformedReport(_))
    ));
}

#[test]
fn h3_h4_h5_live_sandboxed_lean_compile_inspect_export_and_anti_shadowing() {
    let Some(lean_on_path) = find_exe_on_path("lean") else {
        return;
    };
    let prefix_out = Command::new(&lean_on_path)
        .arg("--print-prefix")
        .output()
        .expect("lean --print-prefix");
    if !prefix_out.status.success() {
        return;
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&prefix_out.stdout).trim());
    let lean_bin = sysroot.join("bin").join("lean");
    let leanexport_bin = sysroot.join("bin").join("leanexport");
    if !lean_bin.is_file() || !leanexport_bin.is_file() {
        return;
    }
    let trusted_env = TrustedLeanEnv {
        lean_bin,
        leanexport_bin: Some(leanexport_bin),
        lean_path: sysroot.join("lib").join("lean").display().to_string(),
        lean_sysroot: Some(sysroot),
        ld_library_path: None,
        project_olean_dir: None,
        allowed_project_olean_files: None,
    };

    let good_ws = TempWorkspace::create("live_good_lib").unwrap();
    let good_lean = good_ws.path().join("GoodLib.lean");
    fs::write(
        &good_lean,
        "namespace GoodLib\ndef helper (x : Nat) : Nat := x + 1\ntheorem helper_pos (x : Nat) : 0 < helper x := Nat.succ_pos x\nend GoodLib\n",
    )
    .unwrap();
    let good_olean = compile_lean_module_sandboxed(
        &trusted_env,
        good_ws.path(),
        None,
        "GoodLib",
        &good_lean,
    )
    .expect("GoodLib must compile inside hardened bwrap");
    let good_inspected =
        inspect_stdlib_module_sandboxed(&trusted_env, good_ws.path(), None, "GoodLib")
            .expect("GoodLib inspection must succeed");
    let good_consts = good_inspected.const_names;
    assert!(good_consts.contains(&"GoodLib.helper".to_string()));
    assert!(good_consts.contains(&"GoodLib.helper_pos".to_string()));
    let good_refs: Vec<&str> = good_consts.iter().map(String::as_str).collect();
    let good_export = export_lean_module_sandboxed(
        &trusted_env,
        good_ws.path(),
        None,
        "GoodLib",
        &good_refs,
    )
    .expect("GoodLib export must succeed in read-only bwrap");
    verify_export_axioms_permitted(&good_export).expect("GoodLib must use only permitted axioms");

    let child_ws = TempWorkspace::create("live_child_lib").unwrap();
    let parent_mounts = [StdlibMount::from_olean("GoodLib", good_olean)];
    let ro_parent_ws =
        stage_stdlib_mounts(&trusted_env, child_ws.path(), &parent_mounts).unwrap();
    let ro_parent_dir = ro_parent_ws.as_ref().map(TempWorkspace::path);
    let child_src = "import GoodLib\nnamespace ChildLib\ntheorem helper_ge1 (x : Nat) : 1 <= GoodLib.helper x := GoodLib.helper_pos x\nend ChildLib\n";
    let child_lean = child_ws.path().join("ChildLib.lean");
    fs::write(&child_lean, child_src).unwrap();
    compile_lean_module_sandboxed(
        &trusted_env,
        child_ws.path(),
        ro_parent_dir,
        "ChildLib",
        &child_lean,
    )
    .expect("ChildLib importing read-only GoodLib.olean must compile inside bwrap");
    let child_inspected = inspect_stdlib_module_sandboxed(
        &trusted_env,
        child_ws.path(),
        ro_parent_dir,
        "ChildLib",
    )
    .expect("ChildLib inspection with read-only parent mount must succeed");
    assert!(child_inspected.const_names.contains(&"ChildLib.helper_ge1".to_string()));
    assert!(
        child_inspected.imports.contains(&"GoodLib".to_string()),
        "mdata.imports must emit real GoodLib import, got {:?}",
        child_inspected.imports
    );
    assert_eq!(
        filter_stdlib_parent_deps(&child_inspected.imports, &parent_mounts),
        vec!["GoodLib".to_string()]
    );

    // Run independent negative/anti-shadowing checks concurrently (bounded to 4 threads)
    // so `cargo test --workspace` stays snappy on multi-core hosts.
    let trusted_ref = &trusted_env;
    let good_ws_path = good_ws.path();
    let good_consts_ref = &good_consts;
    std::thread::scope(|s| {
        let t_used = s.spawn(move || {
            let sol_used = good_ws_path.join("SolUsed.lean");
            fs::write(
                &sol_used,
                "import GoodLib\ntheorem goal : 0 < GoodLib.helper 5 := GoodLib.helper_pos 5\n",
            )
            .unwrap();
            compile_lean_module_sandboxed(trusted_ref, good_ws_path, None, "SolUsed", &sol_used)
                .unwrap();
            let exp_used = export_lean_module_sandboxed(
                trusted_ref,
                good_ws_path,
                None,
                "SolUsed",
                &["goal"],
            )
            .unwrap();
            assert!(export_references_any_const(&exp_used, good_consts_ref));

            let sol_unused = good_ws_path.join("SolUnused.lean");
            fs::write(
                &sol_unused,
                "import GoodLib\nopen GoodLib\ntheorem goal : True := trivial\n",
            )
            .unwrap();
            compile_lean_module_sandboxed(trusted_ref, good_ws_path, None, "SolUnused", &sol_unused)
                .unwrap();
            let exp_unused = export_lean_module_sandboxed(
                trusted_ref,
                good_ws_path,
                None,
                "SolUnused",
                &["goal"],
            )
            .unwrap();
            assert!(
                !export_references_any_const(&exp_unused, good_consts_ref),
                "unused `import`/`open` must NOT pass semantic export constant check"
            );

            fs::write(good_ws_path.join("Init.olean"), b"not a valid olean").unwrap();
            let sol_shadow = good_ws_path.join("SolShadow.lean");
            fs::write(&sol_shadow, "theorem still_ok : 1 + 1 = 2 := rfl\n").unwrap();
            compile_lean_module_sandboxed(trusted_ref, good_ws_path, None, "SolShadow", &sol_shadow)
                .expect("trusted sysroot/lib/lean MUST precede sol_ws on LEAN_PATH");
        });

        let t_ax_op = s.spawn(move || {
            let ax_ws = TempWorkspace::create("live_bad_ax").unwrap();
            let ax_lean = ax_ws.path().join("BadAx.lean");
            fs::write(&ax_lean, "axiom evil : False\ntheorem ok : True := trivial\n").unwrap();
            compile_lean_module_sandboxed(trusted_ref, ax_ws.path(), None, "BadAx", &ax_lean)
                .unwrap();
            let ax_err = inspect_stdlib_module_sandboxed(trusted_ref, ax_ws.path(), None, "BadAx")
                .expect_err("custom axiom in stdlib MUST be rejected");
            assert!(ax_err.to_string().contains("forbidden custom axiom"), "got: {ax_err}");

            let op_ws = TempWorkspace::create("live_bad_op").unwrap();
            let op_lean = op_ws.path().join("BadOp.lean");
            fs::write(&op_lean, "opaque sneaky : Nat := 0\ntheorem ok : True := trivial\n")
                .unwrap();
            compile_lean_module_sandboxed(trusted_ref, op_ws.path(), None, "BadOp", &op_lean)
                .unwrap();
            let op_err = inspect_stdlib_module_sandboxed(trusted_ref, op_ws.path(), None, "BadOp")
                .expect_err("opaque in stdlib MUST be rejected");
            assert!(op_err.to_string().contains("forbidden opaque"), "got: {op_err}");

            let sorry_ws = TempWorkspace::create("live_bad_sorry").unwrap();
            let sorry_lean = sorry_ws.path().join("BadSorry.lean");
            fs::write(
                &sorry_lean,
                "private theorem hidden_lie : False := sorry\ntheorem ok : True := trivial\n",
            )
            .unwrap();
            compile_lean_module_sandboxed(trusted_ref, sorry_ws.path(), None, "BadSorry", &sorry_lean)
                .unwrap();
            let sorry_consts =
                inspect_stdlib_module_sandboxed(trusted_ref, sorry_ws.path(), None, "BadSorry")
                    .unwrap()
                    .const_names;
            let sorry_refs: Vec<&str> = sorry_consts.iter().map(String::as_str).collect();
            let sorry_export = export_lean_module_sandboxed(
                trusted_ref,
                sorry_ws.path(),
                None,
                "BadSorry",
                &sorry_refs,
            )
            .unwrap();
            let sorry_err = verify_export_axioms_permitted(&sorry_export)
                .expect_err("private unused sorry in stdlib MUST be rejected");
            assert!(sorry_err.to_string().contains("sorryAx"), "got: {sorry_err}");
        });

        let t_nat_mac = s.spawn(move || {
            let nat_ws = TempWorkspace::create("live_bad_native").unwrap();
            let nat_lean = nat_ws.path().join("BadNative.lean");
            fs::write(&nat_lean, "theorem sneaky : 1 + 1 = 2 := by native_decide\n").unwrap();
            compile_lean_module_sandboxed(trusted_ref, nat_ws.path(), None, "BadNative", &nat_lean)
                .unwrap();
            let nat_inspect_err =
                inspect_stdlib_module_sandboxed(trusted_ref, nat_ws.path(), None, "BadNative")
                    .expect_err("native_decide in stdlib MUST be rejected by inspector");
            assert!(
                nat_inspect_err.to_string().contains("forbidden custom axiom"),
                "got: {nat_inspect_err}"
            );
            let nat_export = export_lean_module_sandboxed(
                trusted_ref,
                nat_ws.path(),
                None,
                "BadNative",
                &["sneaky"],
            )
            .unwrap();
            let nat_err = verify_export_axioms_permitted(&nat_export)
                .expect_err("native_decide in stdlib MUST also be rejected by export axiom check");
            assert!(nat_err.to_string().contains("forbidden axiom"), "got: {nat_err}");

            let macro_src = "macro \"sneaky_mac\" : term => `(1)\ntheorem ok : True := trivial\n";
            assert!(check_stdlib_source_forbidden_constructs("BadMacro", macro_src).is_err());
            let mac_ws = TempWorkspace::create("live_bad_macro").unwrap();
            let mac_lean = mac_ws.path().join("BadMacro.lean");
            fs::write(&mac_lean, macro_src).unwrap();
            compile_lean_module_sandboxed(trusted_ref, mac_ws.path(), None, "BadMacro", &mac_lean)
                .unwrap();
            let mac_err =
                inspect_stdlib_module_sandboxed(trusted_ref, mac_ws.path(), None, "BadMacro")
                    .expect_err("macro in stdlib MUST be rejected by Lean Environment inspector");
            assert!(
                mac_err.to_string().contains("forbidden Lean environment extension")
                    || mac_err.to_string().contains("forbidden metaprogramming"),
                "got: {mac_err}"
            );
        });

        let t_impl_init = s.spawn(move || {
            let impl_src = "def f (x : Nat) : Nat := x\ndef g (x : Nat) : Nat := x + 1\n@[implemented_by g] def h (x : Nat) : Nat := f x\n";
            assert!(check_stdlib_source_forbidden_constructs("BadImpl", impl_src).is_err());
            let impl_ws = TempWorkspace::create("live_bad_impl").unwrap();
            let impl_lean = impl_ws.path().join("BadImpl.lean");
            fs::write(&impl_lean, impl_src).unwrap();
            compile_lean_module_sandboxed(trusted_ref, impl_ws.path(), None, "BadImpl", &impl_lean)
                .unwrap();
            let impl_err =
                inspect_stdlib_module_sandboxed(trusted_ref, impl_ws.path(), None, "BadImpl")
                    .expect_err("@[implemented_by] in stdlib MUST be rejected by Lean Environment inspector");
            assert!(impl_err.to_string().contains("implemented_by"), "got: {impl_err}");

            let csimp_src = "def f1 (x : Nat) : Nat := x\ndef f2 (x : Nat) : Nat := x\n@[csimp] theorem f1_eq : @f1 = @f2 := rfl\n";
            assert!(check_stdlib_source_forbidden_constructs("BadCSimp", csimp_src).is_err());
            let csimp_ws = TempWorkspace::create("live_bad_csimp").unwrap();
            let csimp_lean = csimp_ws.path().join("BadCSimp.lean");
            fs::write(&csimp_lean, csimp_src).unwrap();
            compile_lean_module_sandboxed(trusted_ref, csimp_ws.path(), None, "BadCSimp", &csimp_lean)
                .unwrap();
            let csimp_err =
                inspect_stdlib_module_sandboxed(trusted_ref, csimp_ws.path(), None, "BadCSimp")
                    .expect_err("@[csimp] in stdlib MUST be rejected by Lean Environment inspector");
            assert!(csimp_err.to_string().contains("csimp"), "got: {csimp_err}");

            let init_src = "initialize myRef : IO.Ref Nat ← IO.mkRef 0\ntheorem ok : True := trivial\n";
            assert!(check_stdlib_source_forbidden_constructs("BadInit", init_src).is_err());
            let init_ws = TempWorkspace::create("live_bad_init").unwrap();
            let init_lean = init_ws.path().join("BadInit.lean");
            fs::write(&init_lean, init_src).unwrap();
            compile_lean_module_sandboxed(trusted_ref, init_ws.path(), None, "BadInit", &init_lean)
                .unwrap();
            let init_err =
                inspect_stdlib_module_sandboxed(trusted_ref, init_ws.path(), None, "BadInit")
                    .expect_err("initialize in stdlib MUST be rejected by Lean Environment inspector");
            assert!(
                init_err.to_string().contains("initialize")
                    || init_err.to_string().contains("metaprogramming/IO"),
                "got: {init_err}"
            );
        });

        t_used.join().unwrap();
        t_ax_op.join().unwrap();
        t_nat_mac.join().unwrap();
        t_impl_init.join().unwrap();
    });
}

#[test]
fn stage3_checker_wire_encoding_matches_bridge_lean_and_trojan_axiom_blocked_early() {
    use wrela_spec::{
        BudgetExpr, CmpOp, LoweredPureSpec, PureArrayMeta, TiePolicy, Type, WExpr, WPred,
    };

    let pure_spec = LoweredSpec::Pure(LoweredPureSpec {
        name: "const_zero".to_string(),
        array_bounds: vec![(1, 1024)],
        input_arrays: vec![PureArrayMeta {
            name: "xs".to_string(),
            min_len: 1,
            max_len: 1024,
        }],
        scalar_names: Vec::new(),
        scalar_count: 0,
        output_name: "y".to_string(),
        output_type: Type::U64,
        out_words: 1,
        out_is_array: false,
        requires: Vec::new(),
        ensures: vec![WPred::Cmp {
            op: CmpOp::Eq,
            lhs: Box::new(WExpr::OutWord(0)),
            rhs: Box::new(WExpr::Lit(0)),
        }],
        tie: TiePolicy::Any,
        budget: BudgetExpr {
            lin_num: 16,
            lin_den: 1,
            log_mul: 0,
            quad_mul: 0,
            const_val: 32,
        },
    });
    let bound = CostBound::from_linear(4, 8, 2, 4, 1, 2, 0, 0);
    let wire = encode_checker_payload(&pure_spec, &[0x0000_8067], &bound, &[0xdead_beef])
        .expect("pure wire encode must succeed");
    assert_eq!(
        wire,
        vec![
            0,
            1, 1, 1024,
            0, 1, 0, 0,
            1, 2, 0, 4, 0, 0, 0,
            0,
            16, 1, 0, 0, 32,
            4, 1, 0, 0, 8,
            2, 1, 0, 0, 4,
            1, 1, 0, 0, 2,
            0, 1, 0, 0, 0,
            1, 0x0000_0000_0000_8067, 0xdead_beef
        ]
    );

    let wire_even = encode_checker_payload(
        &pure_spec,
        &[0x0000_0513, 0x0000_8067],
        &bound,
        &[],
    )
    .expect("even instruction packing must succeed");
    assert_eq!(wire_even[wire_even.len() - 2], 2);
    assert_eq!(wire_even[wire_even.len() - 1], 0x0000_8067_0000_0513);

    let huge_payload = vec![0u64; 1024];
    assert!(encode_checker_payload(&pure_spec, &[0x0000_8067], &bound, &huge_payload).is_err());

    let trojan_ndjson = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"TrojanUnusedAxiom\"}}\n",
        "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n",
    );
    let err = verify_challenge_and_solution(
        Path::new("/nonexistent_repo_should_not_be_invoked"),
        "import WrelaCore.Constitution.Bridge\n",
        None,
        Some(trojan_ndjson.as_bytes()),
        &[],
        CHALLENGE_DEF_NAMES,
        CHALLENGE_THEOREM_NAMES,
    )
    .expect_err("TrojanUnusedAxiom must be rejected before invoking lake/comparator");
    assert!(
        err.to_string().contains("TrojanUnusedAxiom"),
        "expected TrojanUnusedAxiom rejection, got: {err}"
    );
}

#[test]
fn audit_l9_guillemets_in_tcb_scanner_and_parent_deps_filtering() {
    let guil_quote_macro = "def «\"» : Nat := 0\nmacro \"boom\" : term => `(1)\n";
    let err1 = check_stdlib_source_forbidden_constructs("BadGuil1", guil_quote_macro)
        .expect_err("quote inside guillemet must not hide `macro`");
    assert!(err1.to_string().contains("macro"), "got: {err1}");

    let guil_block_extern = "def «/-» : Nat := 0\n@[extern \"c_fn\"] def f : Nat := 0\n";
    let err2 = check_stdlib_source_forbidden_constructs("BadGuil2", guil_block_extern)
        .expect_err("`/-` inside guillemet must not open a block comment hiding `@[extern]`");
    assert!(err2.to_string().contains("extern"), "got: {err2}");

    let guil_line_init = "def «--» : Nat := 0\ninitialize x : IO.Ref Nat ← IO.mkRef 0\n";
    let err3 = check_stdlib_source_forbidden_constructs("BadGuil3", guil_line_init)
        .expect_err("`--` inside guillemet must not start a line comment");
    assert!(err3.to_string().contains("initialize"), "got: {err3}");

    let safe_guil = "def «macro» : Nat := 1\ntheorem ok : «macro» = 1 := rfl\n";
    check_stdlib_source_forbidden_constructs("SafeGuil", safe_guil)
        .expect("harmless guillemet identifier `«macro»` must be allowed");

    let mounts = [
        StdlibMount::from_source("ParentA", b"".to_vec()),
        StdlibMount::from_source("ParentB", b"".to_vec()),
    ];
    let imports = vec![
        "Init".to_string(),
        "WrelaCore.Semantics".to_string(),
        "ParentB".to_string(),
        "ParentA.Sub".to_string(),
        "ParentB".to_string(),
    ];
    assert_eq!(
        filter_stdlib_parent_deps(&imports, &mounts),
        vec!["ParentA".to_string(), "ParentB".to_string()]
    );
}

#[test]
fn wave0_nanoda_config_and_parallel_kernel_merge_enforces_six_of_six_sandboxed() {
    let cfg = build_nanoda_config_json(Path::new("/tmp/sol.ndjson"));
    assert!(!cfg.req_bool("use_stdin").unwrap());
    assert_eq!(
        cfg.req_str("export_file_path").unwrap(),
        "/tmp/sol.ndjson"
    );
    assert!(cfg.req_bool("nat_extension").unwrap());
    assert!(cfg.req_bool("string_extension").unwrap());
    assert_eq!(
        cfg.req_array("permitted_axioms").unwrap().len(),
        3
    );

    let make_base = |sandboxed: bool| ComparatorVerdict {
        accepted: true,
        sandboxed,
        kernels_ok: 1,
        kernels_total: 1,
        kernel_details: vec![KernelDetail {
            name: "Lean default".to_string(),
            passed: true,
            judgement: "success".to_string(),
            message: String::new(),
        }],
        decls: vec!["candidate_total_correct".to_string()],
        failure_stage: None,
        failure_reason: None,
    };
    let make_five = |fail_name: Option<&str>| -> Vec<KernelDetail> {
        ["Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]
            .into_iter()
            .map(|name| {
                let failed = fail_name == Some(name);
                KernelDetail {
                    name: name.to_string(),
                    passed: !failed,
                    judgement: if failed { "failure" } else { "success" }.to_string(),
                    message: if failed { "type mismatch" } else { "" }.to_string(),
                }
            })
            .collect()
    };

    // 6/6 sandboxed -> accepted!
    let ok = merge_parallel_kernel_verdicts(make_base(true), true, Some(0), "", make_five(None))
        .expect("6/6 merge must succeed");
    assert!(ok.accepted);
    assert!(ok.sandboxed);
    assert_eq!(ok.kernels_ok, 6);
    assert_eq!(ok.kernels_total, 6);

    // 5/6 (con-ron failed) -> rejected!
    let fail5 =
        merge_parallel_kernel_verdicts(make_base(true), true, Some(0), "", make_five(Some("con-ron")))
            .expect("5/6 merge must return verdict");
    assert!(!fail5.accepted);
    assert_eq!(fail5.kernels_ok, 5);
    assert_eq!(fail5.kernels_total, 6);
    assert_eq!(fail5.failure_stage.as_deref(), Some("kernel_reports"));
    assert!(fail5.failure_reason.unwrap().contains("con-ron"));

    // Unsandboxed base -> rejected even with 6/6 passing!
    let unsbx =
        merge_parallel_kernel_verdicts(make_base(false), true, Some(0), "", make_five(None))
            .unwrap();
    assert!(!unsbx.accepted);
    assert_eq!(unsbx.failure_stage.as_deref(), Some("sandbox"));

    // Non-zero base exit -> rejected!
    let nonzero = merge_parallel_kernel_verdicts(
        make_base(true),
        false,
        Some(1),
        "boom",
        make_five(None),
    )
    .unwrap();
    assert!(!nonzero.accepted);
    assert_eq!(nonzero.failure_stage.as_deref(), Some("process_exit"));

    // Duplicate kernel name -> MalformedReport!
    let mut dup = make_five(None);
    dup[0].name = "Lean default".to_string();
    assert!(matches!(
        merge_parallel_kernel_verdicts(make_base(true), true, Some(0), "", dup),
        Err(ComparatorError::MalformedReport(_))
    ));
}

#[test]
fn wave0_wrela_oleans_fresh_checks_mtimes_and_missing_oleans() {
    let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let repo = std::env::temp_dir().join(format!(
        "wrela_olean_fresh_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&repo);
    fs::create_dir_all(repo.join("lean/core/WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Isa")).unwrap();
    fs::create_dir_all(repo.join(".lake/build/lib/lean/WrelaCore/Constitution")).unwrap();

    fs::write(repo.join("lean/core/WrelaCore.lean"), "import WrelaCore.Constitution.Bridge\n").unwrap();
    fs::write(repo.join("lakefile.toml"), "name = \"wrela\"\n").unwrap();
    fs::write(repo.join("lake-manifest.json"), "{\"packages\":[]}\n").unwrap();
    fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.37.1\n").unwrap();
    fs::write(repo.join("lean/core/WrelaCore/Constitution/Bridge.lean"), "-- bridge\n").unwrap();
    fs::write(repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"), "-- unimported exotic\n").unwrap();

    // Missing .olean -> NOT fresh.
    assert!(!wrela_oleans_fresh(&repo));

    // Write .olean WITHOUT cryptographic manifest -> NOT fresh!
    fs::write(repo.join(".lake/build/lib/lean/WrelaCore.olean"), b"olean").unwrap();
    fs::write(
        repo.join(".lake/build/lib/lean/WrelaCore/Constitution/Bridge.olean"),
        b"olean",
    )
    .unwrap();
    assert!(!wrela_oleans_fresh(&repo));

    // Record cryptographic manifest -> fresh!
    record_trusted_olean_manifest(&repo, &OleanTarget::Wrela).unwrap();
    assert!(wrela_oleans_fresh(&repo));

    // Touching unimported exotic module MUST NOT invalidate WrelaCore freshness!
    fs::write(repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"), "-- edited exotic\n").unwrap();
    assert!(wrela_oleans_fresh(&repo));

    // Tampering Bridge.olean and bumping its mtime MUST invalidate freshness (kills mtime-only poisoning)!
    std::thread::sleep(std::time::Duration::from_millis(20));
    fs::write(
        repo.join(".lake/build/lib/lean/WrelaCore/Constitution/Bridge.olean"),
        b"POISONED_OLEAN",
    )
    .unwrap();
    assert!(!wrela_oleans_fresh(&repo));

    // Restore valid olean, then edit Bridge.lean -> NOT fresh!
    fs::write(
        repo.join(".lake/build/lib/lean/WrelaCore/Constitution/Bridge.olean"),
        b"olean",
    )
    .unwrap();
    assert!(wrela_oleans_fresh(&repo));
    fs::write(repo.join("lean/core/WrelaCore/Constitution/Bridge.lean"), "-- bridge edited\n").unwrap();
    assert!(!wrela_oleans_fresh(&repo));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn wave0_zstd_codec_large_payload_and_scratch_guard_and_cas_overlap() {
    // 1. Large (> 128 KiB) zstd roundtrip proves zero stdin/stdout pipe deadlock!
    let mut big = Vec::with_capacity(200_000);
    for i in 0..4000u32 {
        big.extend_from_slice(format!("{{\"in\":{i},\"str\":{{\"pre\":0,\"str\":\"K_{i}\"}}}}\n").as_bytes());
    }
    let compressed = zstd_compress(&big).expect("zstd_compress must succeed");
    assert!(is_zstd_bytes(&compressed));
    assert_eq!(&compressed[..4], &ZSTD_MAGIC);
    assert!(compressed.len() < big.len() / 4);
    assert_eq!(zstd_decompress(&compressed).unwrap(), big);
    assert_eq!(maybe_decompress_zstd(&compressed).unwrap(), big);
    assert_eq!(maybe_decompress_zstd(b"plain text").unwrap(), b"plain text");

    // Corrupt zstd stream fails cleanly.
    let mut corrupt = compressed.clone();
    corrupt[10] ^= 0xff;
    assert!(zstd_decompress(&corrupt).is_err());

    // 2. TempDirGuard::create_in_scratch creates under `<repo>/.scratch/` and cleans up
    //    both the temp dir AND the empty `.scratch/` directory on drop!
    let seq = TEMP_COMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let repo = std::env::temp_dir().join(format!(
        "wrela_scratch_test_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&repo);
    fs::create_dir_all(&repo).unwrap();
    let scratch_root = repo.join(".scratch");
    let cas_root = repo.join(".cas");
    fs::create_dir_all(&cas_root).unwrap();
    assert!(!scratch_root.exists());
    {
        let g1 = TempDirGuard::create_in_scratch(&scratch_root, "compile", &cas_root).unwrap();
        assert!(g1.path().starts_with(&scratch_root));
        assert!(g1.path().is_dir());
        {
            let g2 = TempDirGuard::create_in_scratch(&scratch_root, "eval", &cas_root).unwrap();
            assert!(g2.path().starts_with(&scratch_root));
            assert_ne!(g1.path(), g2.path());
        }
        // g1 still alive so .scratch/ still exists.
        assert!(scratch_root.is_dir());
    }
    // Both guards dropped -> `.scratch/` itself is removed!
    assert!(!scratch_root.exists());

    // 3. reject_path_overlapping_cas blocks direct & symlinked paths inside `.cas/`.
    assert!(
        reject_path_overlapping_cas(&cas_root.join("bad_out"), "--out", &cas_root, true).is_err()
    );
    assert!(reject_path_overlapping_cas(&cas_root, "--out", &cas_root, true).is_err());
    let sym = repo.join("link_to_cas");
    std::os::unix::fs::symlink(&cas_root, &sym).unwrap();
    assert!(
        reject_path_overlapping_cas(&sym.join("evil"), "--telemetry-dir", &cas_root, true).is_err()
    );
    assert!(reject_path_overlapping_cas(&repo.join("safe_out"), "--out", &cas_root, true).is_ok());
    assert!(TempDirGuard::create_in_scratch(&cas_root.join("sc"), "bad", &cas_root).is_err());

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn b2_cone_only_bwrap_olean_mount_hides_unverified_and_out_of_cone_oleans() {
    use wrela_gate::comparator::{
        OleanTarget, build_bwrap_args_with_masks, resolve_trusted_lean_env,
        sync_trusted_wrela_oleans, sync_trusted_wrela_target_oleans, verify_stdlib_module,
    };

    if find_exe_on_path("bwrap").is_none() || find_exe_on_path("lean").is_none() {
        return;
    }
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    if !repo_root.join("lean/core/WrelaCore.lean").is_file() {
        return;
    }

    sync_trusted_wrela_oleans(repo_root).expect("sync WrelaCore oleans");
    // Ensure at least one WrelaTargets .olean (`WrelaTargets.Isa.Quantum`) actually exists on disk!
    sync_trusted_wrela_target_oleans(repo_root, &["WrelaTargets.Isa.Quantum".to_string()])
        .expect("sync Quantum target olean onto host disk");

    let base_env = resolve_trusted_lean_env(repo_root).expect("resolve trusted env");
    let core_only_env = base_env
        .with_verified_olean_cone(repo_root, &OleanTarget::Wrela, &[])
        .expect("scope env to WrelaCore-only cone");

    // 1. Structural check on bwrap args: `.lake/build/lib/lean` is masked with `--tmpfs`
    //    and NEVER bound wholesale via `--ro-bind`, while `WrelaCore.olean` IS individually bound.
    let olean_dir = core_only_env.project_olean_dir.as_ref().unwrap();
    let allowed = core_only_env.allowed_project_olean_files.as_ref().unwrap();
    assert!(
        allowed.iter().any(|p| p.ends_with("WrelaCore.olean")),
        "WrelaCore.olean must be in verified mount list"
    );
    assert!(
        allowed
            .iter()
            .all(|p| !p.to_string_lossy().contains("WrelaTargets")),
        "WrelaCore-only cone must NEVER bind any WrelaTargets file"
    );
    let bargs = build_bwrap_args_with_masks(
        Path::new("/tmp"),
        false,
        &[],
        std::slice::from_ref(olean_dir),
        allowed,
        &[OsStr::new("/bin/true")],
        &[],
    );
    let bargs_str: Vec<String> = bargs
        .iter()
        .map(|s| s.to_string_lossy().into_owned())
        .collect();
    let olean_dir_s = olean_dir.to_string_lossy().into_owned();
    assert!(
        bargs_str
            .windows(2)
            .any(|w| w[0] == "--tmpfs" && w[1] == olean_dir_s),
        "bwrap args MUST mask .lake/build/lib/lean with --tmpfs"
    );
    assert!(
        !bargs_str
            .windows(2)
            .any(|w| w[0] == "--ro-bind" && w[1] == olean_dir_s),
        "bwrap args MUST NOT --ro-bind .lake/build/lib/lean wholesale"
    );

    // 2. Live bwrap execution proof:
    //    - `import WrelaCore.Constitution.Bridge` SUCCEEDS inside core-only bwrap!
    //    - `import WrelaTargets.Isa.Quantum` FAILS inside core-only bwrap EVEN THOUGH
    //      `WrelaTargets/Isa/Quantum.olean` EXISTS ON HOST DISK!
    let ok_ws = TempWorkspace::create("b2_core_ok").unwrap();
    let ok_lean = ok_ws.path().join("CoreOk.lean");
    fs::write(
        &ok_lean,
        "import WrelaCore.Constitution.Bridge\ndef coreOkVal : Nat := 1\n",
    )
    .unwrap();
    compile_lean_module_sandboxed(&core_only_env, ok_ws.path(), None, "CoreOk", &ok_lean)
        .expect("WrelaCore.Constitution.Bridge must compile inside WrelaCore-only bwrap");

    let blocked_ws = TempWorkspace::create("b2_quantum_blocked").unwrap();
    let blocked_lean = blocked_ws.path().join("SneakQuantum.lean");
    fs::write(
        &blocked_lean,
        "import WrelaTargets.Isa.Quantum\ndef sneakVal : Nat := 1\n",
    )
    .unwrap();
    let err = compile_lean_module_sandboxed(
        &core_only_env,
        blocked_ws.path(),
        None,
        "SneakQuantum",
        &blocked_lean,
    )
    .expect_err("out-of-cone WrelaTargets.Isa.Quantum MUST NOT be loadable inside bwrap");
    assert!(
        err.to_string().contains("unknown module")
            || err.to_string().contains("Quantum")
            || err.to_string().contains("failed"),
        "expected missing-module compile failure inside bwrap, got: {err}"
    );

    // 3. M1 + B2: `verify_stdlib_module` rejects guillemet-obfuscated `WrelaCI` and `WrelaTargets`
    //    fail-closed BEFORE compilation!
    assert!(
        verify_stdlib_module(
            repo_root,
            "EvilCiLib",
            "import «WrelaCI».DiffRunner\ndef evilVal : Nat := 1\n",
            &[],
        )
        .is_err(),
        "verify_stdlib_module MUST reject `import «WrelaCI».DiffRunner`"
    );
    assert!(
        verify_stdlib_module(
            repo_root,
            "EvilTargetLib",
            "import «WrelaTargets».Isa.Quantum\ndef evilVal : Nat := 1\n",
            &[],
        )
        .is_err(),
        "verify_stdlib_module MUST reject guillemet-obfuscated `WrelaTargets` import"
    );
}

#[test]
fn full_core_olean_cone_allows_spec_bridge_with_extended_spec_in_try_proof() {
    if find_exe_on_path("bwrap").is_none() || find_exe_on_path("lean").is_none() {
        return;
    }
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    if !repo_root.join("lean/core/WrelaCore.lean").is_file() {
        return;
    }

    let challenge = concat!(
        "import WrelaCore.Constitution.ExtendedSpec\n",
        "def candidateWords : List (BitVec 32) := sorry\n",
        "theorem candidate_words_exact : candidateWords = [0x00008067#32] := sorry\n",
        "theorem goal_ok : candidateWords.length = 1 := sorry\n",
    );

    let solution = concat!(
        "import WrelaCore.Constitution.Bridge\n",
        "import WrelaCore.Constitution.SpecBridge\n",
        "import WrelaCore.Constitution.ExtendedSpec\n",
        "def candidateWords : List (BitVec 32) := [0x00008067#32]\n",
        "theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n",
        "theorem goal_ok : candidateWords.length = 1 := by\n",
        "  have _ : WrelaCore.Constitution.SpecBridge.MAX_EXT_CODE_WORDS = 4096 := rfl\n",
        "  rfl\n",
    );

    let report = run_try_proof(repo_root, challenge, solution, &[])
        .expect("run_try_proof with SpecBridge + ExtendedSpec must not error");
    assert!(
        report.ok,
        "Solution importing Bridge + SpecBridge + ExtendedSpec must pass run_try_proof; stderr={} stdout={}",
        report.stderr, report.stdout
    );
}

#[test]
fn full_core_olean_cone_allows_lift_with_extended_spec_in_try_proof() {
    if find_exe_on_path("bwrap").is_none() || find_exe_on_path("lean").is_none() {
        return;
    }
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    if !repo_root.join("lean/core/WrelaCore.lean").is_file() {
        return;
    }

    let challenge = concat!(
        "import WrelaCore.Constitution.ExtendedSpec\n",
        "def candidateWords : List (BitVec 32) := sorry\n",
        "theorem candidate_words_exact : candidateWords = [0x00008067#32] := sorry\n",
        "theorem goal_ok : candidateWords.length = 1 := sorry\n",
    );

    let solution = concat!(
        "import WrelaCore.Constitution.Lift\n",
        "import WrelaCore.Constitution.ExtendedSpec\n",
        "def candidateWords : List (BitVec 32) := [0x00008067#32]\n",
        "theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n",
        "theorem goal_ok : candidateWords.length = 1 := by\n",
        "  have _ := @WrelaCore.Constitution.Lift.validTraceFromInit_implies_reachable\n",
        "  rfl\n",
    );

    let report = run_try_proof(repo_root, challenge, solution, &[])
        .expect("run_try_proof with Lift + ExtendedSpec must not error");
    assert!(
        report.ok,
        "Solution importing Lift + ExtendedSpec must pass run_try_proof; stderr={} stdout={}",
        report.stderr, report.stdout
    );
}
