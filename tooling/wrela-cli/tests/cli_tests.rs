mod common;
use common::{
    fix_admit_app, fix_admit_checker, fix_admit_compiler, fix_ensure_layout, fix_install_prooflib,
};

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound,
    CostVec as AdmitCostVec, HeadSlot, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    classify_rv64_niche,
};
use wrela_admit::elf::{ElfMode, encode_program_bytes};
use wrela_admit::json::parse_json;
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{
    BehaviorId as AdmitBehaviorId, Digest as AdmitDigest, sha256 as admit_sha256,
};
use wrela_cli::cli::{
    ParsedFlags, load_and_check_spec, min_n_for_spec, representative_n_for_spec,
    verify_kernel_id_unchanged,
};
use wrela_cli::cmd_distill::{
    charge_unpaid_parent_stdlib_modules, parse_refactored_entries, validate_append_baseline_reuse,
};
use wrela_cli::compiler_exec::{ensure_regular_file, invoke_compiler, materialize_compiler};
use wrela_cli::{
    DIFF_RUNNER_TIMEOUT, extract_flag_value, load_stdlib_modules_for_proof,
    map_deploy_telemetry_policy, resolve_composition_style, run_rv64_diff_runner_sandboxed,
};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id, to_spec_digest};
use wrela_policy::cas_admin::CasAdminExt;
use wrela_policy::policy::{DistillPair, MdlReport, check_mdl_distill};
use wrela_policy::procgen::generate_specs;

static BIN_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn make_temp_dir(tag: &str) -> PathBuf {
    let seq = BIN_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = env::temp_dir().join(format!("wrela_cli_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn make_fake_tcb_workspace(tag: &str) -> PathBuf {
    let dir = make_temp_dir(tag);
    let real_defaults = include_bytes!("../../../wrela/defaults.wrela");
    let files: &[(&str, &[u8])] = &[
        ("lean-toolchain", b"leanprover/lean4:v4.37.1\n"),
        ("lakefile.toml", b"name = \"wrela\"\n"),
        ("lake-manifest.json", b"{\"version\":\"1.1.0\"}\n"),
        ("lean/core/WrelaCore.lean", b"import WrelaCore.Constitution.Bridge\n"),
        (
            "Cargo.toml",
            b"[workspace]\nmembers = [\"tcb/wrela-admit\", \"runtime/wrela-serve-core\", \"tooling/wrela-spec\", \"tooling/wrela-sidecars\", \"tooling/wrela-policy\", \"tooling/wrela-dst\", \"tooling/wrela-obs\", \"tooling/wrela-cli\"]\n",
        ),
        ("Cargo.lock", b"version = 4\n"),
        (".cargo/config.toml", b"[build]\n"),
        ("tcb/wrela-admit/Cargo.toml", b"[package]\nname = \"wrela-admit\"\n"),
        ("runtime/wrela-serve-core/Cargo.toml", b"[package]\nname = \"wrela-serve-core\"\n"),
        ("tooling/wrela-spec/Cargo.toml", b"[package]\nname = \"wrela-spec\"\n"),
        ("tooling/wrela-sidecars/Cargo.toml", b"[package]\nname = \"wrela-sidecars\"\n"),
        ("tooling/wrela-policy/Cargo.toml", b"[package]\nname = \"wrela-policy\"\n"),
        ("tooling/wrela-dst/Cargo.toml", b"[package]\nname = \"wrela-dst\"\n"),
        ("tooling/wrela-obs/Cargo.toml", b"[package]\nname = \"wrela-obs\"\n"),
        ("tooling/wrela-cli/Cargo.toml", b"[package]\nname = \"wrela-cli\"\n"),
        ("wrela/GRAMMAR.md", b"# grammar\n"),
        ("wrela/GRAMMAR_V4.md", b"# grammar v4\n"),
        ("docs/V3_V4_GRAMMAR_SPEC.md", b"# v3 v4 grammar\n"),
        ("wrela/defaults.wrela", real_defaults),
        ("lean/core/WrelaCore/Isa/Rv64.lean", b"-- isa\n"),
        ("lean/core/WrelaCore/Semantics.lean", b"-- semantics\n"),
        ("lean/core/WrelaCore/Constitution/Defaults.lean", b"-- defaults\n"),
        ("lean/core/WrelaCore/Constitution/Bridge.lean", b"-- bridge\n"),
        ("lean/targets/WrelaTargets/Isa/Quantum.lean", b"-- target\n"),
        ("tcb/wrela-admit/src/lib.rs", b"pub mod cas;\n"),
        ("tooling/wrela-spec/src/lib.rs", b"pub fn s() {}\n"),
        ("runtime/wrela-serve-core/src/lib.rs", b"pub fn serve() {}\n"),
        ("tooling/wrela-sidecars/src/lib.rs", b"pub fn sidecars() {}\n"),
        ("tooling/wrela-policy/src/lib.rs", b"pub mod policy;\n"),
        ("tooling/wrela-dst/src/lib.rs", b"pub fn dst() {}\n"),
        ("tooling/wrela-obs/src/lib.rs", b"pub fn obs() {}\n"),
        ("tooling/wrela-cli/src/main.rs", b"fn main() {}\n"),
        ("tooling/wrela-cli/src/lib.rs", b"pub fn run() {}\n"),
    ];
    for (rel, bytes) in files {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, bytes).unwrap();
    }
    dir
}

fn run_cli_args(args: &[&str]) -> Result<(), String> {
    let bin = compiled_wrela_bin().ok_or_else(|| "compiled wrela binary not found".to_string())?;
    let out = Command::new(&bin)
        .args(args)
        .output()
        .map_err(|e| format!("failed to spawn wrela: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let msg = stderr.trim();
        Err(msg.strip_prefix("error: ").unwrap_or(msg).to_string())
    }
}

fn compiled_wrela_bin() -> Option<PathBuf> {
    if let Some(p) = option_env!("CARGO_BIN_EXE_wrela") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let exe = env::current_exe().ok()?;
    let deps_dir = exe.parent()?;
    let target_dir = deps_dir.parent()?;
    let bin = target_dir.join("wrela");
    bin.is_file().then_some(bin)
}

#[test]
fn cli_help_and_eval_bin_pure_and_machine_on_qemu() {
    run_cli_args(&["--help"]).expect("in-process --help must succeed");

    let tmp = make_temp_dir("eval");

    let pure_words = [
        0x0005_3283u32,
        0x00b2_82b3u32,
        0x00c2_8533u32,
        0x0000_8067u32,
    ];
    let pure_bin = tmp.join("pure.bin");
    fs::write(&pure_bin, encode_program_bytes(&pure_words)).unwrap();

    run_cli_args(&[
        "eval-bin",
        "--bin",
        pure_bin.to_str().unwrap(),
        "--mode",
        "pure",
        "--input",
        "40,99",
        "--arg",
        "5",
        "--json",
    ])
    .expect("in-process eval-bin pure must succeed");

    let mach_words = [
        0x0005_3283u32,
        0x0012_e293u32,
        0x0058_3023u32,
        0x0000_0513u32,
        0x0070_0593u32,
        0x0000_0613u32,
        0x0000_8067u32,
    ];
    let mach_bin = tmp.join("mach.bin");
    fs::write(&mach_bin, encode_program_bytes(&mach_words)).unwrap();

    run_cli_args(&[
        "eval-bin",
        "--bin",
        mach_bin.to_str().unwrap(),
        "--mode",
        "machine",
        "--input",
        "2",
        "--cmd",
        "0",
        "--out-words",
        "1",
        "--json",
    ])
    .expect("in-process eval-bin machine must succeed");

    if let Some(bin) = compiled_wrela_bin() {
        let help = Command::new(&bin).arg("--help").output().unwrap();
        assert!(help.status.success());
        let help_txt = String::from_utf8_lossy(&help.stdout);
        assert!(help_txt.contains("check-spec"));
        assert!(help_txt.contains("eval-bin"));
        assert!(help_txt.contains("admit-checker"));
        assert!(help_txt.contains("obs"));
        assert!(!help_txt.contains("install-compiler"));

        let out = Command::new(&bin)
            .args([
                "eval-bin",
                "--bin",
                pure_bin.to_str().unwrap(),
                "--mode",
                "pure",
                "--input",
                "40,99",
                "--arg",
                "5",
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "eval-bin pure failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let parsed = parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
        assert_eq!(parsed.req_u64("result").unwrap(), 40 + 2 + 5);
        assert!(!parsed.req_bool("verified").unwrap());

        let out_m = Command::new(&bin)
            .args([
                "eval-bin",
                "--bin",
                mach_bin.to_str().unwrap(),
                "--mode",
                "machine",
                "--input",
                "2",
                "--cmd",
                "0",
                "--out-words",
                "1",
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            out_m.status.success(),
            "eval-bin machine failed: {}",
            String::from_utf8_lossy(&out_m.stderr)
        );
        let pm = parse_json(&String::from_utf8_lossy(&out_m.stdout)).unwrap();
        assert_eq!(pm.req_u64("status").unwrap(), 0);
        assert_eq!(pm.req_u64("reply").unwrap(), 7);
        assert_eq!(pm.req_array("post_state").unwrap()[0].as_u64(), Some(3));
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn cli_run_enforces_verified_cas_lineage_sha256_and_kernel_id() {
    let repo = make_fake_tcb_workspace("run_verified");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);

    let spec_src = "\
spec demo_sum {
  input xs: Array<U64>[1..8]
  output total: U64
  ensure total == sum(xs)
  budget steps <= 16 * len(xs) + 32
}
";
    let spec_path = repo.join("demo_sum.wrela");
    fs::write(&spec_path, spec_src).unwrap();
    let (spec_bytes, checked) = load_and_check_spec(&spec_path, &repo).unwrap();
    let kid = core_kernel_identity_digest(&repo).unwrap();

    let sum_words = [
        0x0000_0293u32,
        0x0000_0313u32,
        0x00b3_7e63u32,
        0x0033_1393u32,
        0x0075_03b3u32,
        0x0003_be03u32,
        0x01c2_82b3u32,
        0x0013_0313u32,
        0xfe9f_f06fu32,
        0x0002_8513u32,
        0x0000_8067u32,
    ];

    let bin_bytes = encode_program_bytes(&sum_words);
    let bin_digest = admit_sha256(&bin_bytes);
    let spec_digest = admit_sha256(&spec_bytes);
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
            spec_digest: Some(spec_digest),
            bin_digest,
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(5, 4, 1, 0, 2, 2, 0, 0),
            min_n: 1,
            representative_n: 8,
            representative_cost: AdmitCostVec {
                alu: 44,
                mem: 8,
                branch: 18,
                mul_div: 0,
            },
            code_bytes: bin_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&sum_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: vec![
                "Lean default".to_string(),
                "Lean paranoid".to_string(),
                "lean4lean".to_string(),
                "nanoda".to_string(),
                "con-leche".to_string(),
                "con-ron".to_string(),
            ],
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(5),
    );
    fix_admit_app(
        &cas,
        &receipt,
        &[bin_bytes.as_slice(), spec_bytes.as_slice()],
    );

    run_cli_args(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--input",
        "10,20,30,40",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .expect("verified wrela run must succeed");

    if let Some(bin) = compiled_wrela_bin() {
        let run_ok = Command::new(&bin)
            .args([
                "run",
                "--spec",
                spec_path.to_str().unwrap(),
                "--input",
                "10,20,30,40",
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                repo.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            run_ok.status.success(),
            "verified wrela run failed: {}",
            String::from_utf8_lossy(&run_ok.stderr)
        );
        let parsed = parse_json(&String::from_utf8_lossy(&run_ok.stdout)).unwrap();
        assert_eq!(parsed.req_u64("result").unwrap(), 100);
        assert!(parsed.req_bool("verified").unwrap());
    }

    let err_bypass = run_cli_args(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--bin",
        "/tmp/nope.bin",
        "--input",
        "1,2",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("--bin bypass on wrela run must fail");
    assert!(err_bypass.contains("eval-bin"));

    let err_dom = run_cli_args(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--input",
        "1,2,3,4,5,6,7,8,9",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("out-of-domain pure input must fail");
    assert!(err_dom.contains("pureDomain"), "got: {err_dom}");

    let tight_spec_path = repo.join("demo_sum_tight.wrela");
    fs::write(
        &tight_spec_path,
        spec_src.replace("16 * len(xs) + 32", "8 * len(xs) + 16"),
    )
    .unwrap();
    let err_budget = run_cli_args(&[
        "run",
        "--spec",
        tight_spec_path.to_str().unwrap(),
        "--input",
        "10,20,30",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("budget mismatch must fail without --allow-budget-mismatch");
    assert!(err_budget.contains("deploy_id"), "got: {err_budget}");

    run_cli_args(&[
        "run",
        "--spec",
        tight_spec_path.to_str().unwrap(),
        "--input",
        "10,20,30",
        "--allow-budget-mismatch",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect("--allow-budget-mismatch must allow running verified binary across budget change");

    let obj_path = cas.object_path(bin_digest);
    let orig = fs::read(&obj_path).unwrap();
    fs::write(&obj_path, b"corrupted").unwrap();
    let err_tampered = run_cli_args(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--input",
        "10,20",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("tampered verified binary must fail");
    assert!(err_tampered.contains("corrupt verified object"));
    fs::write(&obj_path, &orig).unwrap();

    fs::write(
        repo.join("lean/core/WrelaCore/Isa/Rv64.lean"),
        b"-- modified isa\n",
    )
    .unwrap();
    let err_stale = run_cli_args(&[
        "run",
        "--spec",
        spec_path.to_str().unwrap(),
        "--input",
        "10,20",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("stale kernel_id must fail");
    assert!(err_stale.contains("kernel_id mismatch"));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn cli_pure_verified_cas_ephemeral_scratch_compile_distill_obs_and_gc() {
    let repo = make_fake_tcb_workspace("full_cli_flow");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);

    let spec1_path = repo.join("s1.wrela");
    let spec2_path = repo.join("s2.wrela");
    fs::write(
        &spec1_path,
        "spec s1 {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
    )
    .unwrap();
    fs::write(
        &spec2_path,
        "spec s2 {\n  input xs: Array<U64>[1..16]\n  output y: U64\n  ensure y < len(xs)\n  ensure forall j in 0..len(xs): xs[y] <= xs[j]\n  tie smallest_index\n}\n",
    )
    .unwrap();

    run_cli_args(&[
        "check-spec",
        spec1_path.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .unwrap();
    run_cli_args(&["kernel-id", "--root", repo.to_str().unwrap(), "--json"]).unwrap();

    // 1. Removed v2 commands/flags MUST be rejected!
    let compiler_script = repo.join("mock_compiler.sh");
    fs::write(
        &compiler_script,
        "#!/bin/sh\nset -e\nmkdir -p \"$3\"\nprintf '\\023\\005\\000\\000\\147\\200\\000\\000' > \"$3/prog.bin\"\n",
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt as _;
    let mut perms = fs::metadata(&compiler_script).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&compiler_script, perms).unwrap();

    let err_inst = run_cli_args(&[
        "install-compiler",
        compiler_script.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("install-compiler must be removed in v3.0");
    assert!(err_inst.contains("unknown subcommand"), "got: {err_inst}");

    let err_prune = run_cli_args(&[
        "gc",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--prune-unverified",
    ])
    .expect_err("gc --prune-unverified must be removed in v3.0");
    assert!(err_prune.contains("unknown flag"), "got: {err_prune}");

    // 2. `wrela compile` without `--out` uses external `--compiler` and ephemeral `.scratch/`,
    //    never writes to `.cas/`, and cleanly removes `.scratch/` on exit!
    run_cli_args(&[
        "compile",
        spec1_path.to_str().unwrap(),
        "--compiler",
        compiler_script.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .unwrap();
    assert!(
        !cas_dir.exists(),
        "ephemeral compile must NEVER create or write inside .cas/"
    );
    assert!(
        !repo.join(".scratch").exists(),
        "ephemeral compile must remove .scratch/ completely on exit"
    );

    // Passing `--out` inside `.cas/` MUST be rejected!
    let err_out_cas = run_cli_args(&[
        "compile",
        spec1_path.to_str().unwrap(),
        "--compiler",
        compiler_script.to_str().unwrap(),
        "--out",
        cas_dir.join("evil_out").to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("compile --out inside .cas/ must be rejected");
    assert!(err_out_cas.contains("CAS"), "got: {err_out_cas}");

    // 3. `wrela obs top` works and rejects `--telemetry-dir` inside `.cas/`.
    let tel_dir = repo.join(".wrela-runtime").join("telemetry");
    run_cli_args(&[
        "obs",
        "top",
        "--telemetry-dir",
        tel_dir.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .unwrap();
    assert!(
        run_cli_args(&[
            "obs",
            "top",
            "--telemetry-dir",
            cas_dir.join("bad_tel").to_str().unwrap(),
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
        ])
        .is_err()
    );

    // 4. `wrela distill`:
    let lib_path = repo.join("CommonLemmas.lean");
    let shared = "\
theorem shared_bound (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) :\n\
    a + b <= c + d := by\n\
  have h13 : a <= c := Nat.le_trans h1 h2\n\
  have h24 : b <= d := Nat.le_trans h2 h3\n\
  exact Nat.add_le_add h13 h24\n";
    fs::write(&lib_path, shared).unwrap();
    let b1_path = repo.join("b1.lean");
    let b2_path = repo.join("b2.lean");
    let r1_path = repo.join("r1.lean");
    let r2_path = repo.join("r2.lean");
    fs::write(&b1_path, format!("{shared}theorem p1 : True := trivial\n")).unwrap();
    fs::write(&b2_path, format!("{shared}theorem p2 : True := trivial\n")).unwrap();
    fs::write(
        &r1_path,
        "import CommonLemmas\ntheorem p1 := CommonLemmas.shared_bound\n",
    )
    .unwrap();
    fs::write(
        &r2_path,
        "import CommonLemmas\ntheorem p2 := CommonLemmas.shared_bound\n",
    )
    .unwrap();

    let base_arg = format!(
        "{}:{}, {}:{}",
        spec1_path.display(),
        b1_path.display(),
        spec2_path.display(),
        b2_path.display()
    );
    let ref_arg = format!(
        "{}:{}, {}:{}",
        spec1_path.display(),
        r1_path.display(),
        spec2_path.display(),
        r2_path.display()
    );

    let bad_lib = repo.join("Init.lean");
    fs::write(&bad_lib, shared).unwrap();
    let err_reserved = run_cli_args(&[
        "distill",
        "--lib",
        bad_lib.to_str().unwrap(),
        "--baseline",
        &base_arg,
        "--refactored",
        &ref_arg,
        "--dry-run",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("distill must reject Init.lean");
    assert!(err_reserved.contains("reserved module"));

    let err_unverified = run_cli_args(&[
        "distill",
        "--lib",
        lib_path.to_str().unwrap(),
        "--baseline",
        &base_arg,
        "--refactored",
        &ref_arg,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("non-dry-run distill must reject unverified baselines");
    assert!(err_unverified.contains("admitted verified baseline"));

    run_cli_args(&[
        "distill",
        "--lib",
        lib_path.to_str().unwrap(),
        "--baseline",
        &base_arg,
        "--refactored",
        &ref_arg,
        "--dry-run",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .unwrap();

    let (_, c1) = load_and_check_spec(&spec1_path, &repo).unwrap();
    let (_, c2) = load_and_check_spec(&spec2_path, &repo).unwrap();
    let mdl_rep = check_mdl_distill(
        "CommonLemmas",
        shared,
        &[
            DistillPair {
                behavior_id: c1.behavior_id,
                baseline_proof: fs::read_to_string(&b1_path).unwrap(),
                refactored_proof: fs::read_to_string(&r1_path).unwrap(),
            },
            DistillPair {
                behavior_id: c2.behavior_id,
                baseline_proof: fs::read_to_string(&b2_path).unwrap(),
                refactored_proof: fs::read_to_string(&r2_path).unwrap(),
            },
        ],
    )
    .unwrap();
    let kid = core_kernel_identity_digest(&repo).unwrap();
    fix_install_prooflib(
        &cas,
        "CommonLemmas",
        shared.as_bytes(),
        b"fake_common_lemmas_olean",
        b"{\"mod\":\"CommonLemmas\"}\n",
        vec!["CommonLemmas.shared_bound".to_string()],
        Vec::new(),
        mdl_rep.lib_size as u64,
        vec![
            to_admit_behavior_id(c1.behavior_id),
            to_admit_behavior_id(c2.behavior_id),
        ],
        mdl_rep.before_total as u64,
        mdl_rep.after_total as u64,
        mdl_rep.saved_units as u64,
        vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ],
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );

    run_cli_args(&["prooflib", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
    run_cli_args(&[
        "inspect",
        "prooflib",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ])
    .unwrap();
    run_cli_args(&["ls", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
    run_cli_args(&["gc", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
    assert!(cas.read_verified_prooflib().unwrap().is_some());
    assert!(!cas_dir.join("unverified").exists());

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn cli_m3_machine_domain_m6_recover_flag_l3_compiler_kid_and_refactored_parser() {
    let repo = make_fake_tcb_workspace("sec_cli_regressions");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&repo).unwrap();

    let seats_spec = "\
machine s8 {
  param cap : U64 = 8
  state durable taken : Bitset<8> = 0
  invariant popcount(taken) <= cap
  on reserve() -> Result<U64, Reject> {
    pick s in 0..cap where !bit(taken, s) tie smallest
    next taken = set_bit(taken, s)
    reply ok(s)
  }
  on release(s : U64) -> Result<Unit, Reject> {
    require s < cap
    require bit(taken, s)
    next taken = clear_bit(taken, s)
    reply ok(())
  }
}
deploy s8 { budget steps <= 128 }
";
    let seats_path = repo.join("s8.wrela");
    fs::write(&seats_path, seats_spec).unwrap();
    let (seats_bytes, seats_checked) = load_and_check_spec(&seats_path, &repo).unwrap();
    let dummy_words = [0x0000_0513u32, 0x0000_8067u32];
    let dummy_bin = encode_program_bytes(&dummy_words);
    let seats_receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(seats_checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(seats_checked.deploy_id)),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(&seats_bytes)),
            bin_digest: admit_sha256(&dummy_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: AdmitCostVec {
                alu: 10,
                mem: 0,
                branch: 0,
                mul_div: 0,
            },
            code_bytes: dummy_bin.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&dummy_words, false, CompositionStyle::Standalone),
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
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_app(
        &cas,
        &seats_receipt,
        &[dummy_bin.as_slice(), seats_bytes.as_slice()],
    );

    let err_bit = run_cli_args(&[
        "run",
        "--spec",
        seats_path.to_str().unwrap(),
        "--input",
        "0x100",
        "--cmd",
        "0",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("bit >= cap must fail machineDomain");
    assert!(err_bit.contains("machineDomain"), "got: {err_bit}");

    let err_len = run_cli_args(&[
        "run",
        "--spec",
        seats_path.to_str().unwrap(),
        "--input",
        "0,1",
        "--cmd",
        "0",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("len != 1 must fail seats machineDomain");
    assert!(err_len.contains("machineDomain"), "got: {err_len}");

    let err_ow = run_cli_args(&[
        "run",
        "--spec",
        seats_path.to_str().unwrap(),
        "--input",
        "0",
        "--cmd",
        "0",
        "--out-words",
        "2",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("out-words != 1 must fail seats machineDomain");
    assert!(err_ow.contains("machineDomain"), "got: {err_ow}");

    let ledger_path = repo.join("l4.wrela");
    fs::write(
        &ledger_path,
        include_str!("../../../specs/machines/ledger.wrela"),
    )
    .unwrap();
    let (ledger_bytes, ledger_checked) = load_and_check_spec(&ledger_path, &repo).unwrap();
    let ledger_receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(ledger_checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(ledger_checked.deploy_id)),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(&ledger_bytes)),
            bin_digest: admit_sha256(&dummy_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::zero(),
            min_n: 4,
            representative_n: 4,
            representative_cost: AdmitCostVec {
                alu: 10,
                mem: 0,
                branch: 0,
                mul_div: 0,
            },
            code_bytes: dummy_bin.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&dummy_words, false, CompositionStyle::Standalone),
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
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_app(
        &cas,
        &ledger_receipt,
        &[dummy_bin.as_slice(), ledger_bytes.as_slice()],
    );
    let err_l_len = run_cli_args(&[
        "run",
        "--spec",
        ledger_path.to_str().unwrap(),
        "--input",
        "10,20,30",
        "--cmd",
        "0",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("len != accounts must fail ledger machineDomain");
    assert!(err_l_len.contains("machineDomain"), "got: {err_l_len}");
    let err_l_ow = run_cli_args(&[
        "run",
        "--spec",
        ledger_path.to_str().unwrap(),
        "--input",
        "10,20,30,40",
        "--cmd",
        "0",
        "--out-words",
        "2",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("out-words != accounts must fail ledger machineDomain");
    assert!(err_l_ow.contains("machineDomain"), "got: {err_l_ow}");

    let rid_hex = seats_receipt.receipt_id.to_hex();
    let err_rec = run_cli_args(&[
        "recover",
        "--spec",
        seats_path.to_str().unwrap(),
        "--receipt",
        &rid_hex,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("recover must refuse healthy head without --force-rollback");
    assert!(err_rec.contains("--force-rollback"), "got: {err_rec}");

    run_cli_args(&[
        "recover",
        "--spec",
        seats_path.to_str().unwrap(),
        "--receipt",
        &rid_hex,
        "--force-rollback",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect("recover --force-rollback must succeed");

    let parsed =
        parse_refactored_entries("s1.wrela:r1.lean,s2.wrela:p2.bin:4,8,1,2,2,1,0,0:r2.lean")
            .expect("refactored parser must handle mixed 2-field and 4-field entries");
    assert_eq!(parsed.len(), 2);
    assert_eq!(parsed[0].spec_path, PathBuf::from("s1.wrela"));
    assert_eq!(parsed[0].bin_path, None);
    assert_eq!(parsed[0].proof_path, PathBuf::from("r1.lean"));
    assert_eq!(parsed[1].spec_path, PathBuf::from("s2.wrela"));
    assert_eq!(parsed[1].bin_path, Some(PathBuf::from("p2.bin")));
    assert_eq!(parsed[1].cost_spec.as_deref(), Some("4,8,1,2,2,1,0,0"));
    assert_eq!(parsed[1].proof_path, PathBuf::from("r2.lean"));

    let comp_words = [0x0000_0513u32, 0x0000_8067u32];
    let comp_bytes = encode_program_bytes(&comp_words);
    let comp_ch_raw = b"{\"ch\":1}\n";
    let comp_pf_raw = b"{\"pf\":1}\n";
    let comp_ch = CasStore::encode_export_for_storage(comp_ch_raw).unwrap();
    let comp_pf = CasStore::encode_export_for_storage(comp_pf_raw).unwrap();
    let comp_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::CompilerAdmission,
            behavior_id: None,
            deploy_id: None,
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: admit_sha256(&comp_bytes),
            challenge_export_digest: Some(admit_sha256(comp_ch_raw)),
            proof_export_digest: Some(admit_sha256(comp_pf_raw)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(0, 4, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: AdmitCostVec {
                alu: 4,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: comp_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&comp_words, false, CompositionStyle::Standalone),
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
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_compiler(
        &cas,
        &comp_rcpt,
        &[
            comp_bytes.as_slice(),
            comp_ch.as_slice(),
            comp_pf.as_slice(),
        ],
        "verified Stage-2 CompilerSound admission 'stage2_c'",
    );
    let mat_ok = materialize_compiler(None, &cas, &repo).expect("valid root materializes");
    assert_eq!(mat_ok.tier, "verified_stage2");
    assert_eq!(mat_ok.name, "stage2_c");
    assert!(mat_ok.path.is_file());
    drop(mat_ok);

    fs::remove_file(repo.join("lean-toolchain")).unwrap();
    let mat_err = materialize_compiler(None, &cas, &repo)
        .err()
        .expect("missing TCB file must fail materialize_compiler");
    assert!(
        mat_err.contains("missing required TCB file"),
        "got: {mat_err}"
    );

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn cli_h2_admit_rejects_both_solution_lean_and_export_and_c1_detects_kid_drift() {
    let repo = make_fake_tcb_workspace("admit_mutual_excl");
    let cas_dir = repo.join(".cas");
    let kid_before = core_kernel_identity_digest(&repo).unwrap();

    let spec_path = repo.join("s_sum.wrela");
    fs::write(
        &spec_path,
        "spec s_sum {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
    )
    .unwrap();
    let bin_path = repo.join("prog.bin");
    fs::write(&bin_path, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let sol_lean = repo.join("Solution.lean");
    fs::write(&sol_lean, "-- dummy\n").unwrap();
    let sol_exp = repo.join("solution.ndjson");
    fs::write(&sol_exp, "{}\n").unwrap();

    let err_both = run_cli_args(&[
        "admit",
        "--spec",
        spec_path.to_str().unwrap(),
        "--bin",
        bin_path.to_str().unwrap(),
        "--cost",
        "1,2,0,0,0,0,0,0",
        "--solution-lean",
        sol_lean.to_str().unwrap(),
        "--solution-export",
        sol_exp.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("admit must reject both --solution-lean and --solution-export");
    assert!(
        err_both.contains("not both"),
        "unexpected error for mutually exclusive flags: {err_both}"
    );

    verify_kernel_id_unchanged(&repo, kid_before).expect("unchanged TCB must pass");
    fs::write(
        repo.join("lean/core/WrelaCore/Semantics.lean"),
        b"-- modified mid-admission\n",
    )
    .unwrap();
    let err_drift = verify_kernel_id_unchanged(&repo, kid_before)
        .expect_err("TCB drift mid-admission must fail closed");
    assert!(err_drift.contains("drifted"), "got: {err_drift}");

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn stage3_p0_compiler_sandbox_toctou_eval_bin_diff_runner_ledger_n_k1_checker_and_distill() {
    let repo = make_fake_tcb_workspace("stage3_hardening");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&repo).unwrap();
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    let ledger_path = repo.join("ledger.wrela");
    fs::write(
        &ledger_path,
        include_str!("../../../specs/machines/ledger.wrela"),
    )
    .unwrap();
    let (_, ledger_checked) = load_and_check_spec(&ledger_path, &repo).unwrap();
    assert_eq!(representative_n_for_spec(&ledger_checked), 4);
    assert_eq!(min_n_for_spec(&ledger_checked), 4);

    let seats_path = repo.join("seats.wrela");
    fs::write(
        &seats_path,
        include_str!("../../../specs/machines/seats.wrela"),
    )
    .unwrap();
    let (_, seats_checked) = load_and_check_spec(&seats_path, &repo).unwrap();
    assert_eq!(representative_n_for_spec(&seats_checked), 1);
    assert_eq!(min_n_for_spec(&seats_checked), 1);

    let argmin_path = repo.join("argmin.wrela");
    fs::write(
        &argmin_path,
        include_str!("../../../specs/algorithms/search_argmin.wrela"),
    )
    .unwrap();
    let (_, argmin_checked) = load_and_check_spec(&argmin_path, &repo).unwrap();
    assert_eq!(representative_n_for_spec(&argmin_checked), 1024);
    assert_eq!(min_n_for_spec(&argmin_checked), 1);

    // `invoke_compiler` runs inside `bwrap` and blocks writing `spec_file` or `.cas/`!
    fix_ensure_layout(&cas);
    let pwn_target = cas.root().join("pwned.txt");
    let hostile_compiler = repo.join("hostile_compiler.sh");
    fs::write(
        &hostile_compiler,
        format!(
            "#!/bin/sh\nset -e\n\
                 if echo TAMPER > \"$1\" 2>/dev/null; then exit 41; fi\n\
                 if echo PWN > '{}' 2>/dev/null; then exit 42; fi\n\
                 mkdir -p \"$3\"\n\
                 printf '\\023\\005\\000\\000\\147\\200\\000\\000' > \"$3/prog.bin\"\n",
            pwn_target.display()
        ),
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt as _;
    let mut perms = fs::metadata(&hostile_compiler).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&hostile_compiler, perms).unwrap();

    let mat = materialize_compiler(Some(hostile_compiler.to_str().unwrap()), &cas, &repo).unwrap();
    let out_dir = repo.join("compiler_out");
    let orig_spec = fs::read(&argmin_path).unwrap();
    invoke_compiler(&mat, &argmin_path, &out_dir, &repo, &cas)
        .expect("sandboxed compiler must succeed only when writes to spec and .cas/ fail");
    assert_eq!(
        fs::read(&argmin_path).unwrap(),
        orig_spec,
        "spec_file must be unmodified"
    );
    assert!(
        !pwn_target.exists(),
        ".cas/pwned.txt must not exist on host"
    );

    let real_repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let real_diff_runner = real_repo_root
        .join(".lake")
        .join("build")
        .join("bin")
        .join("rv64_diff_runner");
    if real_diff_runner.is_file() {
        let jop_bin = repo.join("exploit_jop.bin");
        fs::write(&jop_bin, encode_program_bytes(&[0x01c0_8293, 0x0002_8067])).unwrap();
        let err_jop = run_cli_args(&[
            "eval-bin",
            "--bin",
            jop_bin.to_str().unwrap(),
            "--mode",
            "pure",
            "--input",
            "1,2,3",
            "--root",
            real_repo_root.to_str().unwrap(),
        ])
        .expect_err("eval-bin MUST reject JOP jump to HALT_ADDR+0x1c");
        assert!(
            err_jop.contains("forbidden JALR") || err_jop.contains("rv64_diff_runner"),
            "got: {err_jop}"
        );

        let unalign_bin = repo.join("exploit_unaligned.bin");
        fs::write(
            &unalign_bin,
            encode_program_bytes(&[0x0015_3283, 0x0000_8067]),
        )
        .unwrap();
        let err_unalign = run_cli_args(&[
            "eval-bin",
            "--bin",
            unalign_bin.to_str().unwrap(),
            "--mode",
            "pure",
            "--input",
            "1,2,3",
            "--root",
            real_repo_root.to_str().unwrap(),
        ])
        .expect_err("rv64_diff_runner MUST reject unaligned LD");
        assert!(
            err_unalign.contains("rv64_diff_runner"),
            "got: {err_unalign}"
        );

        let below_ram_bin = repo.join("exploit_below_ram.bin");
        fs::write(
            &below_ram_bin,
            encode_program_bytes(&[0x8005_3283, 0x0000_8067]),
        )
        .unwrap();
        let err_below = run_cli_args(&[
            "eval-bin",
            "--bin",
            below_ram_bin.to_str().unwrap(),
            "--mode",
            "pure",
            "--input",
            "1,2,3",
            "--root",
            real_repo_root.to_str().unwrap(),
        ])
        .expect_err("rv64_diff_runner MUST reject read below RAM_BASE");
        assert!(err_below.contains("rv64_diff_runner"), "got: {err_below}");
    }

    let k1_max_err = run_cli_args(&[
        "admit-checker",
        "--bin",
        out_dir.join("prog.bin").to_str().unwrap(),
        "--cost",
        "18446744073709551615,0,0,0,0,0,0,0",
        "--solution-lean",
        argmin_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("admit-checker MUST reject u64::MAX bounds");
    assert!(k1_max_err.contains("exceeds ceiling"), "got: {k1_max_err}");

    let cand_bin = repo.join("cand_2w.bin");
    fs::write(&cand_bin, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let sum_spec = repo.join("sum_k1.wrela");
    fs::write(
        &sum_spec,
        "spec sum_k1 {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
    )
    .unwrap();
    let (_, sum_checked) = load_and_check_spec(&sum_spec, &repo).unwrap();

    let count_word_idx = wrela_spec::encode_spec_wire(&sum_checked.lowered).len() + 20;
    let count_byte_off = (count_word_idx * 8) as u32;
    let ld_t0_count =
        ((count_byte_off & 0x0fff) << 20) | (10 << 15) | (0x3 << 12) | (5 << 7) | 0x03;
    let k1_accept_words = [ld_t0_count, 0xffe2_8513u32, 0x0000_8067u32];
    let k1_reject_words = [0x0010_0513u32, 0x0000_8067u32];
    let admit_k1 = |words: &[u32]| -> AdmitDigest {
        let bytes = encode_program_bytes(words);
        let dig = admit_sha256(&bytes);
        let ch_raw = b"{\"in\":1}\n";
        let pf_raw = b"{\"in\":2}\n";
        let ch_exp = CasStore::encode_export_for_storage(ch_raw).unwrap();
        let pf_exp = CasStore::encode_export_for_storage(pf_raw).unwrap();
        let rcpt = AdmissionReceipt::new(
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
                bin_digest: dig,
                challenge_export_digest: Some(admit_sha256(ch_raw)),
                proof_export_digest: Some(admit_sha256(pf_raw)),
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: AdmitCostBound::from_linear(0, 4, 0, 1, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: AdmitCostVec {
                    alu: 4,
                    mem: 1,
                    branch: 1,
                    mul_div: 0,
                },
                code_bytes: bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels.clone(),
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(1),
        );
        fix_admit_checker(&cas, &rcpt, &[bytes.as_slice(), &ch_exp, &pf_exp]);
        dig
    };
    let k1_accept_dig = admit_k1(&k1_accept_words);
    let k1_reject_dig = admit_k1(&k1_reject_words);

    let err_k1_rej = run_cli_args(&[
        "admit",
        "--spec",
        sum_spec.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "0,1,0,0,0,1,0,0",
        "--checker",
        &k1_reject_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("rejecting K1 checker MUST fail closed");
    assert!(err_k1_rej.contains("REJECTED"), "got: {err_k1_rej}");
    assert!(
        cas.read_head(&HeadSlot::App(to_admit_behavior_id(
            sum_checked.behavior_id
        )))
        .unwrap()
        .is_none()
    );

    let err_pure_mod = run_cli_args(&[
        "admit",
        "--spec",
        sum_spec.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "alu=1,mem=0,branch=1,mul_div=0",
        "--composition-style",
        "modular",
        "--checker",
        &k1_accept_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("pure spec MUST reject --composition-style modular");
    assert!(
        err_pure_mod.contains("only valid for `compose`"),
        "got: {err_pure_mod}"
    );

    let err_pure_fus = run_cli_args(&[
        "admit",
        "--spec",
        sum_spec.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "alu=1,mem=0,branch=1,mul_div=0",
        "--composition-style",
        "fused",
        "--checker",
        &k1_accept_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("pure spec MUST reject --composition-style fused");
    assert!(
        err_pure_fus.contains("only valid for `compose`"),
        "got: {err_pure_fus}"
    );

    run_cli_args(&[
        "admit",
        "--spec",
        sum_spec.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "alu=1,mem=0,branch=1,mul_div=0",
        "--composition-style",
        "standalone",
        "--checker",
        &k1_accept_dig.to_hex(),
        "--proof-payload",
        "0xdeadbeef",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .expect("accepting K1 checker must admit cleanly without --solution-lean");
    let resolved = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(sum_checked.behavior_id),
            None,
            kid,
            Some(&repo),
        )
        .expect("transitive k1 trust chain must resolve cleanly");
    assert_eq!(
        resolved.receipt.body.checker_mode,
        format!("k1:{k1_accept_dig}")
    );
    assert_eq!(
        resolved.receipt.body.composition_style,
        CompositionStyle::Standalone
    );
    assert_eq!(
        resolved.receipt.body.niche.composition_style,
        CompositionStyle::Standalone
    );
    assert!(resolved.receipt.body.sandboxed);

    let sum_spec2 = repo.join("sum_k1_b.wrela");
    fs::write(
        &sum_spec2,
        "spec sum_k1_b {\n  input xs: Array<U64>[1..12]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
    )
    .unwrap();
    run_cli_args(&[
        "admit",
        "--spec",
        sum_spec2.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "0,1,0,0,0,1,0,0",
        "--checker",
        &k1_accept_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .unwrap();
    let shared = "\
theorem shared_bound (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) :\n\
    a + b <= c + d := by\n\
  have h13 : a <= c := Nat.le_trans h1 h2\n\
  have h24 : b <= d := Nat.le_trans h2 h3\n\
  exact Nat.add_le_add h13 h24\n";
    let lib_p = repo.join("MyLib.lean");
    let b1_p = repo.join("base1.lean");
    let b2_p = repo.join("base2.lean");
    let r1_p = repo.join("ref1.lean");
    let r2_p = repo.join("ref2.lean");
    fs::write(&lib_p, shared).unwrap();
    fs::write(&b1_p, format!("{shared}theorem p1 : True := trivial\n")).unwrap();
    fs::write(&b2_p, format!("{shared}theorem p2 : True := trivial\n")).unwrap();
    fs::write(&r1_p, "import MyLib\ntheorem p1 := MyLib.shared_bound\n").unwrap();
    fs::write(&r2_p, "import MyLib\ntheorem p2 := MyLib.shared_bound\n").unwrap();
    let err_distill = run_cli_args(&[
        "distill",
        "--lib",
        lib_p.to_str().unwrap(),
        "--baseline",
        &format!(
            "{}:{}, {}:{}",
            sum_spec.display(),
            b1_p.display(),
            sum_spec2.display(),
            b2_p.display()
        ),
        "--refactored",
        &format!(
            "{}:{}, {}:{}",
            sum_spec.display(),
            r1_p.display(),
            sum_spec2.display(),
            r2_p.display()
        ),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("distill MUST reject baselines without authenticated solution_source_digest");
    assert!(
        err_distill.contains("solution_source_digest"),
        "got: {err_distill}"
    );

    let mdl = MdlReport {
        lib_name: "MyLib".to_string(),
        lib_size: 20,
        before_total: 200,
        after_total: 100,
        saved_units: 100,
        spec_count: 2,
    };
    let (_, prooflib_rcpt) = fix_install_prooflib(
        &cas,
        "MyLib",
        shared.as_bytes(),
        b"mylib_olean",
        b"{\"mod\":\"MyLib\"}\n",
        vec!["shared_bound".into()],
        Vec::new(),
        20,
        vec![to_admit_behavior_id(sum_checked.behavior_id)],
        mdl.before_total as u64,
        mdl.after_total as u64,
        mdl.saved_units as u64,
        six_kernels,
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );
    fs::remove_file(cas.head_path(&HeadSlot::Prooflib)).unwrap();
    run_cli_args(&[
        "recover-prooflib",
        "--receipt",
        &prooflib_rcpt.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .expect("recover-prooflib must restore missing heads/prooflib");
    assert!(
        cas.verify_verified_prooflib(kid, Some(&repo))
            .unwrap()
            .is_some()
    );

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn stage3_eval_compiler_clean_single_json_and_seed_decoupling() {
    let specs = generate_specs(987_654_321, 3);
    for (idx, s) in specs.iter().enumerate() {
        assert_eq!(s.name, format!("eval_task_{idx}"));
        assert!(
            !s.source.contains("987654321"),
            "generated spec source must not expose seed: {}",
            s.source
        );
    }

    let Some(bin) = compiled_wrela_bin() else {
        return;
    };
    let real_repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let tmp = make_temp_dir("eval_clean_json");
    let cas_dir = tmp.join("cas");
    let scratch_dir = tmp.join("scratch");
    let compiler_v2 = tmp.join("test_v2_compiler.py");
    let compiler_src = r#"#!/usr/bin/env python3
import argparse, pathlib, re, struct, sys

def enc_i(imm, rs1, funct3, rd, op):
    return ((imm & 0xFFF) << 20) | ((rs1 & 31) << 15) | ((funct3 & 7) << 12) | ((rd & 31) << 7) | (op & 0x7F)

def enc_b(imm, rs2, rs1, funct3, op=0x63):
    u = imm & 0x1FFF
    return (((u >> 12) & 1) << 31) | (((u >> 5) & 0x3F) << 25) | ((rs2 & 31) << 20) | ((rs1 & 31) << 15) | ((funct3 & 7) << 12) | (((u >> 1) & 0xF) << 8) | (((u >> 11) & 1) << 7) | op

def enc_j(imm, rd, op=0x6F):
    u = imm & 0x1FFFFF
    return (((u >> 20) & 1) << 31) | (((u >> 1) & 0x3FF) << 21) | (((u >> 11) & 1) << 20) | (((u >> 12) & 0xFF) << 12) | ((rd & 31) << 7) | op

def main():
    p = argparse.ArgumentParser()
    p.add_argument("spec")
    p.add_argument("--out", required=True)
    p.add_argument("--opt", default="fast")
    p.add_argument("--stdlib", default=None)
    args = p.parse_args()
    txt = pathlib.Path(args.spec).read_text()
    is_argmax = bool(re.search(r"forall\s+(\w+)\s+in\s+0\.\.len\(\w+\):\s+\w+\[\1\]\s*<=\s*\w+\[\w+\]", txt))
    is_largest = "tie largest_index" in txt
    if is_argmax:
        skip_br = enc_b(12, 6, 29, 0x6) if is_largest else enc_b(12, 29, 6, 0x7)
    else:
        skip_br = enc_b(12, 29, 6, 0x6) if is_largest else enc_b(12, 6, 29, 0x7)
    words = [
        enc_i(0, 0, 0, 5, 0x13),
        enc_i(0, 10, 3, 6, 0x03),
        enc_i(1, 0, 0, 7, 0x13),
        enc_i(8, 10, 0, 28, 0x13),
        enc_b(32, 11, 7, 0x7),
        enc_i(0, 28, 3, 29, 0x03),
        skip_br,
        enc_i(0, 7, 0, 5, 0x13),
        enc_i(0, 29, 0, 6, 0x13),
        enc_i(1, 7, 0, 7, 0x13),
        enc_i(8, 28, 0, 28, 0x13),
        enc_j(-28, 0),
        enc_i(0, 5, 0, 10, 0x13),
        enc_i(0, 1, 0, 0, 0x67),
    ]
    out_dir = pathlib.Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", w) for w in words))
    (out_dir / "cost.txt").write_text("0,0,5,1,10,0,0,1,1,2,0,0,2,1,2,0,0,0,1,0\n")

if __name__ == "__main__":
    main()
"#;
    fs::write(&compiler_v2, compiler_src).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mut perms = fs::metadata(&compiler_v2).unwrap().permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&compiler_v2, perms).unwrap();
    }
    let out = Command::new(&bin)
        .args([
            "eval-compiler",
            "--compiler",
            compiler_v2.to_str().unwrap(),
            "--seed",
            "2026",
            "--count",
            "2",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--scratch-dir",
            scratch_dir.to_str().unwrap(),
            "--root",
            real_repo_root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("eval-compiler invocation");
    assert!(
        out.status.success(),
        "eval-compiler failed: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.trim_start().starts_with('{'),
        "stdout must begin immediately with JSON object, got:\n{stdout}"
    );
    let parsed = parse_json(stdout.trim())
        .expect("eval-compiler --json stdout must parse as a single clean JSON document");
    assert_eq!(parsed.req_u64("passed").unwrap(), 2);
    assert_eq!(parsed.req_u64("total").unwrap(), 2);
    let results = parsed.req_array("results").unwrap();
    assert_eq!(results[0].req_str("spec").unwrap(), "eval_task_0");
    assert_eq!(results[1].req_str("spec").unwrap(), "eval_task_1");
    assert!(
        !scratch_dir.exists(),
        "eval-compiler must remove scratch_dir cleanly on exit"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn stage3a_stale_stdlib_no_deadlock_out_overmount_symlinks_and_diff_runner() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let repo = make_fake_tcb_workspace("stage3a_audit_fixes");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid1 = core_kernel_identity_digest(&repo).unwrap();
    let kid2 = CoreKernelId::new(admit_sha256(b"new_tcb_epoch_kernel_id"));
    let bid = AdmitBehaviorId::new(admit_sha256(b"behavior_s3a_stdlib"));
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    let mdl = MdlReport {
        lib_name: "EpochLib".to_string(),
        lib_size: 20,
        before_total: 200,
        after_total: 100,
        saved_units: 100,
        spec_count: 2,
    };
    fix_install_prooflib(
        &cas,
        "EpochLib",
        b"theorem ok : True := trivial\n",
        b"epoch_lib_olean",
        b"{\"mod\":\"EpochLib\"}\n",
        vec!["EpochLib.ok".into()],
        Vec::new(),
        20,
        vec![bid],
        mdl.before_total as u64,
        mdl.after_total as u64,
        mdl.saved_units as u64,
        six_kernels,
        kid1,
        TargetConeId::empty(),
        Vec::new(),
    );

    let loaded_same = load_stdlib_modules_for_proof(None, &cas, &repo, kid1)
        .expect("matching epoch prooflib must auto-load");
    assert_eq!(loaded_same.mounts.len(), 1);
    assert!(loaded_same.digest.is_some());

    let loaded_new_epoch = load_stdlib_modules_for_proof(None, &cas, &repo, kid2)
        .expect("stale-epoch prooflib must be skipped (not deadlock) under new kernel_id");
    assert!(loaded_new_epoch.mounts.is_empty());
    assert!(loaded_new_epoch.digest.is_none());

    let prooflib_head = cas.head_path(&HeadSlot::Prooflib);
    let orig_prooflib_head = fs::read(&prooflib_head).unwrap();
    fs::write(
        &prooflib_head,
        b"{\"record_digest\":\"00\",\"head_sha256\":\"bad\"}",
    )
    .unwrap();
    let corrupt_err = load_stdlib_modules_for_proof(None, &cas, &repo, kid2)
        .err()
        .expect("corrupt heads/prooflib must fail closed");
    assert!(
        corrupt_err.contains("corrupt") || corrupt_err.contains("head"),
        "unexpected error for corrupt prooflib head: {corrupt_err}"
    );
    fs::write(&prooflib_head, &orig_prooflib_head).unwrap();

    let dummy_compiler = repo.join("dummy_comp.sh");
    fs::write(
        &dummy_compiler,
        "#!/bin/sh\nmkdir -p \"$3\"\nprintf '\\023\\005\\000\\000\\147\\200\\000\\000' > \"$3/prog.bin\"\n",
    )
    .unwrap();
    let mut perms = fs::metadata(&dummy_compiler).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&dummy_compiler, perms).unwrap();
    let mat = materialize_compiler(Some(dummy_compiler.to_str().unwrap()), &cas, &repo).unwrap();

    let spec_path = repo.join("s_out_test.wrela");
    fs::write(
        &spec_path,
        "spec s_out_test {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
    )
    .unwrap();

    let err_repo = invoke_compiler(&mat, &spec_path, &repo, &repo, &cas)
        .expect_err("--out <repo> MUST be rejected");
    assert!(err_repo.contains("refusing"), "got: {err_repo}");

    let err_crates = invoke_compiler(&mat, &spec_path, &repo.join("crates"), &repo, &cas)
        .expect_err("--out <repo>/crates MUST be rejected");
    assert!(
        err_crates.contains("protected repository subtree"),
        "got: {err_crates}"
    );

    let forbidden_new_sub = repo.join("crates").join("never_created_sub");
    let err_sub = invoke_compiler(&mat, &spec_path, &forbidden_new_sub, &repo, &cas)
        .expect_err("--out <repo>/crates/never_created_sub MUST be rejected");
    assert!(
        err_sub.contains("protected repository subtree"),
        "got: {err_sub}"
    );
    assert!(!forbidden_new_sub.exists());

    for sub in ["lean", "wrela", "target"] {
        let err_tcb = invoke_compiler(&mat, &spec_path, &repo.join(sub), &repo, &cas)
            .expect_err("protected TCB/build subtree MUST be rejected");
        assert!(
            err_tcb.contains("protected repository subtree"),
            "subtree {sub} error: {err_tcb}"
        );
    }

    let comp_dir = make_temp_dir("comp_overlap");
    let comp_in_dir = comp_dir.join("c.sh");
    fs::write(&comp_in_dir, "#!/bin/sh\nexit 0\n").unwrap();
    let mut cperms = fs::metadata(&comp_in_dir).unwrap().permissions();
    cperms.set_mode(0o755);
    fs::set_permissions(&comp_in_dir, cperms).unwrap();
    let mat_dir = materialize_compiler(Some(comp_in_dir.to_str().unwrap()), &cas, &repo).unwrap();
    let err_comp = invoke_compiler(&mat_dir, &spec_path, &comp_dir, &repo, &cas)
        .expect_err("--out containing compiler binary MUST be rejected");
    assert!(err_comp.contains("compiler binary"), "got: {err_comp}");
    let _ = fs::remove_dir_all(&comp_dir);

    let sym_tmp = make_temp_dir("sym_helper");
    let real_f = sym_tmp.join("real.txt");
    fs::write(&real_f, "ok").unwrap();
    let link_f = sym_tmp.join("link.txt");
    symlink(&real_f, &link_f).unwrap();
    assert!(ensure_regular_file(&real_f).is_ok());
    assert!(
        ensure_regular_file(&link_f)
            .expect_err("symlink must be rejected")
            .contains("symlink")
    );
    assert!(
        ensure_regular_file(&sym_tmp)
            .expect_err("directory must be rejected")
            .contains("non-regular")
    );
    let _ = fs::remove_dir_all(&sym_tmp);

    let sym_cost_comp = repo.join("sym_cost_comp.sh");
    fs::write(
        &sym_cost_comp,
        "#!/bin/sh\nset -e\nmkdir -p \"$3\"\n\
             printf '\\023\\005\\000\\000\\147\\200\\000\\000' > \"$3/prog.bin\"\n\
             echo '1,1,0,0,0,1,0,0' > \"$3/real_cost.txt\"\n\
             ln -s real_cost.txt \"$3/cost.txt\"\n",
    )
    .unwrap();
    let mut p1 = fs::metadata(&sym_cost_comp).unwrap().permissions();
    p1.set_mode(0o755);
    fs::set_permissions(&sym_cost_comp, p1).unwrap();

    let sym_out1 = repo.join("sym_out_cost");
    let err_compile_cost = run_cli_args(&[
        "compile",
        spec_path.to_str().unwrap(),
        "--compiler",
        sym_cost_comp.to_str().unwrap(),
        "--out",
        sym_out1.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("wrela compile MUST reject symlink cost.txt");
    assert!(
        err_compile_cost.contains("symlink"),
        "got: {err_compile_cost}"
    );

    let err_eval_cost = run_cli_args(&[
        "eval-compiler",
        "--compiler",
        sym_cost_comp.to_str().unwrap(),
        "--seed",
        "2026",
        "--count",
        "1",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("wrela eval-compiler MUST reject symlink cost.txt");
    assert!(
        err_eval_cost.contains("eval-compiler failed"),
        "got: {err_eval_cost}"
    );
    assert!(
        !repo.join(".scratch").exists(),
        ".scratch/ must be cleaned up even when eval-compiler fails"
    );

    let sym_bin_comp = repo.join("sym_bin_comp.sh");
    fs::write(
        &sym_bin_comp,
        "#!/bin/sh\nset -e\nmkdir -p \"$3\"\n\
             printf '\\023\\005\\000\\000\\147\\200\\000\\000' > \"$3/real_prog.bin\"\n\
             ln -s real_prog.bin \"$3/prog.bin\"\n",
    )
    .unwrap();
    let mut p2 = fs::metadata(&sym_bin_comp).unwrap().permissions();
    p2.set_mode(0o755);
    fs::set_permissions(&sym_bin_comp, p2).unwrap();

    let sym_out2 = repo.join("sym_out_bin");
    let err_compile_bin = run_cli_args(&[
        "compile",
        spec_path.to_str().unwrap(),
        "--compiler",
        sym_bin_comp.to_str().unwrap(),
        "--out",
        sym_out2.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("wrela compile MUST reject symlink prog.bin");
    assert!(
        err_compile_bin.contains("symlink"),
        "got: {err_compile_bin}"
    );

    assert_eq!(DIFF_RUNNER_TIMEOUT, Duration::from_secs(30));
    let early_exit_runner = repo.join("early_exit_runner.sh");
    fs::write(
        &early_exit_runner,
        "#!/bin/sh\necho 'RUNNER_DIAG_MARKER' >&2\nexit 7\n",
    )
    .unwrap();
    let mut p3 = fs::metadata(&early_exit_runner).unwrap().permissions();
    p3.set_mode(0o755);
    fs::set_permissions(&early_exit_runner, p3).unwrap();
    let big_inputs = vec![0x1122_3344_5566_7788u64; 1024];
    let runner_err = run_rv64_diff_runner_sandboxed(
        &early_exit_runner,
        &[0x0000_8067],
        &big_inputs,
        ElfMode::Pure {
            meta_args: [big_inputs.len() as u64, 0, 0, 0, 0],
            out_words: 1,
            out_is_array: false,
        },
    )
    .err()
    .expect("early-exiting runner must fail and surface stderr");
    assert!(
        runner_err.contains("RUNNER_DIAG_MARKER"),
        "expected stderr to surface even on early exit/BrokenPipe, got: {runner_err}"
    );

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn audit_h2_h4_h5_run_invariants_distill_append_accounting_and_composition_style() {
    let repo = make_fake_tcb_workspace("audit_h2_h4_h5");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&repo).unwrap();
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    let rl_path = repo.join("rl_run.wrela");
    fs::write(
        &rl_path,
        "machine rl_run {\n  param cap : U64 = 10\n  state durable tokens : U64 = 10\n  invariant tokens <= cap\n  on poke() -> Result<U64, Reject> { reply ok(tokens) }\n  budget steps <= 64\n}\n",
    )
    .unwrap();
    let (rl_bytes, rl_checked) = load_and_check_spec(&rl_path, &repo).unwrap();
    let rl_words = [0x0000_0513u32, 0x0000_8067u32];
    let rl_bin = encode_program_bytes(&rl_words);
    let rl_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 3,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(rl_checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(rl_checked.deploy_id)),
            core_kernel_id: kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(&rl_bytes)),
            bin_digest: admit_sha256(&rl_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: AdmitCostVec {
                alu: 2,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: rl_bin.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&rl_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels.clone(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_app(&cas, &rl_rcpt, &[rl_bin.as_slice(), rl_bytes.as_slice()]);
    let err_run_inv = run_cli_args(&[
        "run",
        "--spec",
        rl_path.to_str().unwrap(),
        "--state",
        "11",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("wrela run must reject state violating lowered machine invariant tokens <= 10");
    assert!(
        err_run_inv.contains("machineDomain") && err_run_inv.contains("invariant"),
        "got: {err_run_inv}"
    );

    let bid1 = AdmitBehaviorId::new(admit_sha256(b"distill_s1"));
    let bid2 = AdmitBehaviorId::new(admit_sha256(b"distill_s2"));
    let mdl_parent = MdlReport {
        lib_name: "ParentLib".to_string(),
        lib_size: 400,
        before_total: 1000,
        after_total: 500,
        saved_units: 500,
        spec_count: 2,
    };
    let (_, parent_rcpt_id) = fix_install_prooflib(
        &cas,
        "ParentLib",
        b"theorem parent_lemma : True := trivial\n",
        b"PARENT_OLEAN",
        b"{}\n",
        vec!["ParentLib.parent_lemma".into()],
        Vec::new(),
        400,
        vec![bid1, bid2],
        mdl_parent.before_total as u64,
        mdl_parent.after_total as u64,
        mdl_parent.saved_units as u64,
        six_kernels.clone(),
        kid,
        TargetConeId::empty(),
        Vec::new(),
    );
    let existing_stdlib = cas
        .verify_verified_prooflib(kid, Some(&repo))
        .unwrap()
        .unwrap();
    let spec_bid1 = wrela_spec::BehaviorId::new(to_spec_digest(bid1.digest()));

    assert!(
        validate_append_baseline_reuse(&existing_stdlib, "s1", spec_bid1, None)
            .unwrap_err()
            .contains("stdlib_digest")
    );
    assert!(
        validate_append_baseline_reuse(
            &existing_stdlib,
            "s1",
            spec_bid1,
            Some(to_spec_digest(admit_sha256(b"older"))),
        )
        .unwrap_err()
        .contains("stdlib_digest")
    );
    assert!(
        validate_append_baseline_reuse(
            &existing_stdlib,
            "s1",
            spec_bid1,
            Some(to_spec_digest(parent_rcpt_id)),
        )
        .is_ok()
    );

    let parent_ref_export = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ParentLib\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"parent_lemma\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"candidate_total_correct\"}}\n",
        "{\"ie\":1,\"const\":{\"levels\":[],\"name\":2}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":1}}\n",
    )
    .as_bytes()
    .to_vec();
    let mut mdl_freeride = MdlReport {
        lib_name: "TinyJunk".to_string(),
        lib_size: 20,
        before_total: 500,
        after_total: 200,
        saved_units: 300,
        spec_count: 2,
    };
    let err_free = charge_unpaid_parent_stdlib_modules(
        &cas,
        &existing_stdlib,
        &[
            (None, parent_ref_export.clone()),
            (None, parent_ref_export.clone()),
        ],
        &mut mdl_freeride,
    )
    .expect_err("free-riding on ParentLib must be rejected when charged size breaks MDL");
    assert!(err_free.contains("ParentLib(400)"), "got: {err_free}");

    let mut mdl_still_compresses = MdlReport {
        lib_name: "GoodExt".to_string(),
        lib_size: 20,
        before_total: 900,
        after_total: 200,
        saved_units: 700,
        spec_count: 2,
    };
    let charged = charge_unpaid_parent_stdlib_modules(
        &cas,
        &existing_stdlib,
        &[
            (None, parent_ref_export.clone()),
            (None, parent_ref_export.clone()),
        ],
        &mut mdl_still_compresses,
    )
    .expect("charging ParentLib once should still compress 900 -> 600");
    assert_eq!(charged, vec![("ParentLib".to_string(), 400)]);
    assert_eq!(mdl_still_compresses.after_total, 600);
    assert_eq!(mdl_still_compresses.saved_units, 300);

    let mut mdl_already_paid = MdlReport {
        lib_name: "GoodExt2".to_string(),
        lib_size: 20,
        before_total: 500,
        after_total: 200,
        saved_units: 300,
        spec_count: 2,
    };
    let charged_none = charge_unpaid_parent_stdlib_modules(
        &cas,
        &existing_stdlib,
        &[
            (
                Some(to_spec_digest(parent_rcpt_id)),
                parent_ref_export.clone(),
            ),
            (Some(to_spec_digest(parent_rcpt_id)), parent_ref_export),
        ],
        &mut mdl_already_paid,
    )
    .expect("parent already recorded in baseline stdlib_digest must not be double-charged");
    assert!(charged_none.is_empty());
    assert_eq!(mdl_already_paid.after_total, 200);

    let comp_path = repo.join("comp_style.wrela");
    fs::write(
        &comp_path,
        "machine cs_a {\n  state durable x : U64 = 0\n  on ping(v : U64) -> Result<U64, Reject> {\n    next x = v\n    reply ok(x)\n  }\n}\ncompose comp_style {\n  use a : cs_a\n  expose on ping(v : U64) -> a.ping(v)\n  budget steps <= 128\n}\n",
    )
    .unwrap();
    let (_, comp_checked) = load_and_check_spec(&comp_path, &repo).unwrap();

    assert_eq!(
        resolve_composition_style(&rl_checked.lowered, None).unwrap(),
        CompositionStyle::Standalone
    );
    assert!(
        resolve_composition_style(&rl_checked.lowered, Some(CompositionStyle::Modular)).is_err()
    );
    assert!(resolve_composition_style(&rl_checked.lowered, Some(CompositionStyle::Fused)).is_err());
    assert_eq!(
        resolve_composition_style(&comp_checked.lowered, None).unwrap(),
        CompositionStyle::Fused
    );
    assert_eq!(
        resolve_composition_style(&comp_checked.lowered, Some(CompositionStyle::Modular)).unwrap(),
        CompositionStyle::Modular
    );
    assert_eq!(
        resolve_composition_style(&comp_checked.lowered, Some(CompositionStyle::Fused)).unwrap(),
        CompositionStyle::Fused
    );
    assert!(
        resolve_composition_style(&comp_checked.lowered, Some(CompositionStyle::Standalone))
            .unwrap_err()
            .contains("standalone")
    );

    let real_repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let admit_bin = compiled_wrela_bin()
        .unwrap()
        .parent()
        .unwrap()
        .join("wrela-admit");
    let mod_ch = repo.join("mod_ch.lean");
    fs::write(
        &mod_ch,
        "import WrelaCore.Constitution.Bridge\ntheorem candidate_total_correct : True := sorry\n",
    )
    .unwrap();
    let check_mod_via_admit = |tag: &str, export_bytes: &[u8]| -> Result<(), String> {
        let ep = repo.join(format!("mod_{tag}.ndjson"));
        fs::write(&ep, export_bytes).unwrap();
        let out = Command::new(&admit_bin)
            .args([
                "verify-challenge",
                "--challenge-lean",
                mod_ch.to_str().unwrap(),
                "--solution-export",
                ep.to_str().unwrap(),
                "--defs",
                "",
                "--theorems",
                "candidate_total_correct",
                "--required-const",
                "WrelaCore.Constitution.RelocatableContract",
                "--required-const",
                "WrelaCore.Constitution.relocatable_call_lemma",
                "--required-const",
                "WrelaCore.Constitution.relocatable_call_lemma_getReg",
                "--presynced",
                "--root",
                real_repo_root.to_str().unwrap(),
            ])
            .output()
            .expect("spawn wrela-admit verify-challenge");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        if stderr.contains("missing required symbol") {
            Err(stderr)
        } else {
            Ok(())
        }
    };
    let plain_export = b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"WrelaCore\"}}\n";
    assert!(
        check_mod_via_admit("plain", plain_export)
            .unwrap_err()
            .contains("RelocatableContract")
    );
    for sym in [
        "RelocatableContract",
        "relocatable_call_lemma",
        "relocatable_call_lemma_getReg",
    ] {
        // Floating unreachable const line MUST NOT satisfy modular verification in wrela-admit!
        let floating_export = format!(
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"WrelaCore\"}}}}\n\
             {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"Constitution\"}}}}\n\
             {{\"in\":3,\"str\":{{\"pre\":2,\"str\":\"{sym}\"}}}}\n\
             {{\"ie\":1,\"const\":{{\"levels\":[],\"name\":3}}}}\n"
        );
        assert!(
            check_mod_via_admit(&format!("float_{sym}"), floating_export.as_bytes()).is_err(),
            "unreachable floating {sym} must NOT satisfy modular verification"
        );
        // Reachable from `candidate_total_correct` passes required-symbol reachability in wrela-admit!
        let modular_export = format!(
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"WrelaCore\"}}}}\n\
             {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"Constitution\"}}}}\n\
             {{\"in\":3,\"str\":{{\"pre\":2,\"str\":\"{sym}\"}}}}\n\
             {{\"in\":4,\"str\":{{\"pre\":0,\"str\":\"candidate_total_correct\"}}}}\n\
             {{\"ie\":1,\"const\":{{\"levels\":[],\"name\":3}}}}\n\
             {{\"thm\":{{\"name\":4,\"levelParams\":[],\"type\":1,\"value\":1}}}}\n"
        );
        check_mod_via_admit(&format!("reach_{sym}"), modular_export.as_bytes())
            .unwrap_or_else(|e| panic!("symbol {sym} must pass wrela-admit reachability: {e}"));
    }

    let k1_ok_words = [0x0000_0513u32, 0x0000_8067u32];
    let k1_ok_bytes = encode_program_bytes(&k1_ok_words);
    let k1_ok_dig = admit_sha256(&k1_ok_bytes);
    let k1_ch_raw = b"{\"in\":1}\n";
    let k1_pf_raw = b"{\"in\":2}\n";
    let k1_ch = CasStore::encode_export_for_storage(k1_ch_raw).unwrap();
    let k1_pf = CasStore::encode_export_for_storage(k1_pf_raw).unwrap();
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
            bin_digest: k1_ok_dig,
            challenge_export_digest: Some(admit_sha256(k1_ch_raw)),
            proof_export_digest: Some(admit_sha256(k1_pf_raw)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: AdmitCostVec {
                alu: 2,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: k1_ok_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&k1_ok_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels,
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_checker(&cas, &k1_rcpt, &[k1_ok_bytes.as_slice(), &k1_ch, &k1_pf]);
    let cand_bin = repo.join("comp_cand.bin");
    fs::write(&cand_bin, &k1_ok_bytes).unwrap();

    let err_comp_standalone = run_cli_args(&[
        "admit",
        "--spec",
        comp_path.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "0,2,0,0,0,1,0,0",
        "--composition-style",
        "standalone",
        "--checker",
        &k1_ok_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("compose spec MUST reject --composition-style standalone");
    assert!(
        err_comp_standalone.contains("standalone"),
        "got: {err_comp_standalone}"
    );

    run_cli_args(&[
        "admit",
        "--spec",
        comp_path.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "0,2,0,0,0,1,0,0",
        "--checker",
        &k1_ok_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect("compose spec with default style must admit as Fused");
    let resolved_comp = cas
        .resolve_verified_app_binary(
            to_admit_behavior_id(comp_checked.behavior_id),
            None,
            kid,
            Some(&repo),
        )
        .unwrap();
    assert_eq!(
        resolved_comp.receipt.body.composition_style,
        CompositionStyle::Fused
    );

    // Audit-I L-4: `--composition-style modular` MUST be rejected under `VerifiedK1`
    // because K1 has no proof export to verify RelocatableContract theorem references!
    let err_k1_modular = run_cli_args(&[
        "admit",
        "--spec",
        comp_path.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "0,2,0,0,0,1,0,0",
        "--composition-style",
        "modular",
        "--checker",
        &k1_ok_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("L-4: --composition-style modular MUST be rejected under VerifiedK1");
    assert!(
        err_k1_modular.contains("modular") && err_k1_modular.contains("root"),
        "got: {err_k1_modular}"
    );

    // Audit-I H-2: over-budget `--cost` MUST be rejected under `VerifiedK1` before execution!
    let err_k1_over_budget = run_cli_args(&[
        "admit",
        "--spec",
        comp_path.to_str().unwrap(),
        "--bin",
        cand_bin.to_str().unwrap(),
        "--cost",
        "0,999999,0,0,0,0,0,0",
        "--checker",
        &k1_ok_dig.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("H-2: over-budget cost MUST be rejected under VerifiedK1");
    assert!(
        err_k1_over_budget.contains("WithinBudget") || err_k1_over_budget.contains("exceeds"),
        "got: {err_k1_over_budget}"
    );

    // Distinct Fused vs Modular receipts admitted via root mode still occupy distinct MAP-Elites cells.
    let mut modular_body = resolved_comp.receipt.body.clone();
    modular_body.checker_mode = "root".to_string();
    modular_body.composition_style = CompositionStyle::Modular;
    modular_body.niche = classify_rv64_niche(
        &[0x0000_0513, 0x0000_8067],
        false,
        CompositionStyle::Modular,
    );
    let modular_rcpt = AdmissionReceipt::new(modular_body, ReceiptTelemetry::now(1));
    fix_admit_app(&cas, &modular_rcpt, &[]);
    let (_, comp_arch) = cas
        .read_archive(to_admit_behavior_id(comp_checked.behavior_id))
        .unwrap()
        .unwrap();
    assert_eq!(
        comp_arch.cells.len(),
        2,
        "Fused and Modular compose admissions must occupy distinct MAP-Elites cells"
    );

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn audit_i_m1_m2_m4_h4_l1_l3_l4_cli_hardening_regressions() {
    let repo = make_fake_tcb_workspace("audit_i_cli_hardening");
    let cas_dir = make_temp_dir("audit_i_custom_cas");

    // 1. M-1: Telemetry policy mapping translates all `.wrela` grammar synonyms & fails closed on invalid configs.
    let base_policy = wrela_sidecars::TelemetryPolicy::default();
    for (raw_replays, expected) in [
        ("none", wrela_sidecars::ReplayCapturePolicy::Never),
        ("all", wrela_sidecars::ReplayCapturePolicy::Always),
        (
            "on_reject",
            wrela_sidecars::ReplayCapturePolicy::OnDivergenceOrReject,
        ),
        (
            "on_divergence_or_reject",
            wrela_sidecars::ReplayCapturePolicy::OnDivergenceOrReject,
        ),
    ] {
        let dt = wrela_spec::DeployTelemetryConfig {
            retention_secs: 3600,
            retention_ns: 3_600_000_000_000,
            max_size_bytes: 1024 * 1024,
            replays: raw_replays.to_string(),
            sink: "local_ring".to_string(),
            sink_endpoint: None,
        };
        let mapped = map_deploy_telemetry_policy(&dt, &base_policy, false, false, false, false)
            .expect("valid grammar synonym must map cleanly");
        assert_eq!(mapped.replays, expected);
        assert_eq!(mapped.retention_secs, 3600);
        assert_eq!(mapped.max_size_bytes, 1024 * 1024);
    }

    let dt_otlp = wrela_spec::DeployTelemetryConfig {
        retention_secs: 0,
        retention_ns: 0,
        max_size_bytes: 0,
        replays: "all".to_string(),
        sink: "otlp".to_string(),
        sink_endpoint: Some("/tmp/wrela_otlp.json".to_string()),
    };
    let mapped_otlp =
        map_deploy_telemetry_policy(&dt_otlp, &base_policy, false, false, false, false).unwrap();
    assert_eq!(
        mapped_otlp.sink,
        wrela_sidecars::TelemetrySink::OtlpFile(PathBuf::from("/tmp/wrela_otlp.json"))
    );

    let dt_prom = wrela_spec::DeployTelemetryConfig {
        retention_secs: 0,
        retention_ns: 0,
        max_size_bytes: 0,
        replays: "none".to_string(),
        sink: "prometheus".to_string(),
        sink_endpoint: Some("/tmp/wrela.prom".to_string()),
    };
    let mapped_prom =
        map_deploy_telemetry_policy(&dt_prom, &base_policy, false, false, false, false).unwrap();
    assert_eq!(
        mapped_prom.sink,
        wrela_sidecars::TelemetrySink::PrometheusFile(PathBuf::from("/tmp/wrela.prom"))
    );

    let dt_bad_replays = wrela_spec::DeployTelemetryConfig {
        retention_secs: 0,
        retention_ns: 0,
        max_size_bytes: 0,
        replays: "bogus_policy".to_string(),
        sink: "local_ring".to_string(),
        sink_endpoint: None,
    };
    assert!(
        map_deploy_telemetry_policy(&dt_bad_replays, &base_policy, false, false, false, false)
            .is_err(),
        "M-1: invalid deploy telemetry replays MUST return Err"
    );

    let dt_missing_ep = wrela_spec::DeployTelemetryConfig {
        retention_secs: 0,
        retention_ns: 0,
        max_size_bytes: 0,
        replays: "none".to_string(),
        sink: "otlp".to_string(),
        sink_endpoint: None,
    };
    assert!(
        map_deploy_telemetry_policy(&dt_missing_ep, &base_policy, false, false, false, false)
            .is_err(),
        "M-1: otlp sink without endpoint MUST return Err"
    );

    // 2. L-1: Unknown single-dash flags (`-j`, etc.) and stray extra positionals are rejected!
    let bad_single_dash = ParsedFlags::parse(
        &["-j".to_string(), "4".to_string()],
        &["--jobs"],
        &["--json"],
    );
    assert!(
        bad_single_dash.is_err(),
        "L-1: unknown single-dash flag `-j` MUST be rejected"
    );
    let spec_path = repo.join("budget_spec.wrela");
    fs::write(
        &spec_path,
        "spec budget_spec {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n  budget steps <= 7 * len(xs) + 19\n}\n",
    )
    .unwrap();
    let err_stray_pos = run_cli_args(&[
        "kernel-id",
        "unexpected_extra_positional",
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("L-1: stray positional on kernel-id MUST fail");
    assert!(
        err_stray_pos.contains("unexpected positional"),
        "got: {err_stray_pos}"
    );

    let err_extra_spec = run_cli_args(&[
        "check-spec",
        spec_path.to_str().unwrap(),
        "second_stray_arg",
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("L-1: second positional on check-spec MUST fail");
    assert!(
        err_extra_spec.contains("unexpected extra positional"),
        "got: {err_extra_spec}"
    );

    // 3. L-3: `extract_flag_value` uses last-match semantics and skips paired flag values!
    let known = &["--shadow", "--cas", "--root", "--out"];
    let args_last: Vec<String> = vec![
        "--cas".into(),
        "/first".into(),
        "--cas=/second".into(),
        "--cas".into(),
        "/third".into(),
    ];
    assert_eq!(
        extract_flag_value(&args_last, "--cas", known),
        Some("/third")
    );
    let args_paired: Vec<String> = vec![
        "--shadow".into(),
        "--cas".into(),
        "--root".into(),
        "/real_root".into(),
    ];
    assert_eq!(extract_flag_value(&args_paired, "--cas", known), None);
    assert_eq!(
        extract_flag_value(&args_paired, "--root", known),
        Some("/real_root")
    );

    // 4. L-4: External Stage-1 `compile --compiler` rejects `--strict-5d`; machine `run` rejects `--input2`/`--inputs`!
    let mock_comp = repo.join("mock_l4.sh");
    fs::write(&mock_comp, "#!/bin/sh\nexit 0\n").unwrap();
    use std::os::unix::fs::PermissionsExt as _;
    let mut perms = fs::metadata(&mock_comp).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&mock_comp, perms).unwrap();
    let err_strict = run_cli_args(&[
        "compile",
        spec_path.to_str().unwrap(),
        "--compiler",
        mock_comp.to_str().unwrap(),
        "--strict-5d",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("L-4: --strict-5d MUST be rejected on external Stage-1 compile");
    assert!(err_strict.contains("--strict-5d"), "got: {err_strict}");

    // 5. H-4: Hostile numeric flags on `eval-bin` and `eval-compiler` return clean Err (no panic)!
    let bin_path = repo.join("tiny_h4.bin");
    fs::write(&bin_path, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let err_out_words = run_cli_args(&[
        "eval-bin",
        "--bin",
        bin_path.to_str().unwrap(),
        "--mode",
        "pure",
        "--input",
        "1,2",
        "--out-is-array",
        "--out-words",
        "18446744073709551615",
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("H-4: huge --out-words MUST return clean Err");
    assert!(
        err_out_words.contains("MAX_OUTPUT_WORDS"),
        "got: {err_out_words}"
    );

    let err_max_eff = run_cli_args(&[
        "eval-bin",
        "--bin",
        bin_path.to_str().unwrap(),
        "--mode",
        "machine",
        "--input",
        "1",
        "--max-effects",
        "18446744073709551615",
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("H-4: huge --max-effects MUST return clean Err");
    assert!(err_max_eff.contains("MAX_EFFECTS"), "got: {err_max_eff}");

    let err_count = run_cli_args(&[
        "eval-compiler",
        "--compiler",
        mock_comp.to_str().unwrap(),
        "--count",
        "18446744073709551615",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("H-4: huge --count MUST return clean Err");
    assert!(err_count.contains("10000"), "got: {err_count}");

    // 6. M-4: Even when `--cas` points to a custom directory, paths overlapping `<root>/.cas` MUST be rejected!
    let default_repo_cas = repo.join(".cas");
    fs::create_dir_all(&default_repo_cas).unwrap();
    let err_eval_scratch_cas = run_cli_args(&[
        "eval-compiler",
        "--compiler",
        mock_comp.to_str().unwrap(),
        "--count",
        "1",
        "--scratch-dir",
        default_repo_cas.join("sub").to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err(
        "M-4: eval-compiler --scratch-dir inside <root>/.cas MUST fail even with custom --cas",
    );
    assert!(
        err_eval_scratch_cas.contains("overlapping pure-verified CAS"),
        "got: {err_eval_scratch_cas}"
    );

    let err_probe_scratch_cas = run_cli_args(&[
        "probe",
        spec_path.to_str().unwrap(),
        "--scratch-dir",
        default_repo_cas.join("sub").to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("M-4: probe --scratch-dir inside <root>/.cas MUST fail even with custom --cas");
    assert!(
        err_probe_scratch_cas.contains("overlapping pure-verified CAS"),
        "got: {err_probe_scratch_cas}"
    );

    let caps_path = repo.join("caps_m4.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":[],"allow_tcp_send":false}"#,
    )
    .unwrap();
    let events_path = repo.join("events_m4.ndjson");
    fs::write(&events_path, "").unwrap();
    let mach_spec = repo.join("mach_m4.wrela");
    fs::write(
        &mach_spec,
        "machine mach_m4 {\n  state durable x : U64 = 0\n  on inc() -> Result<U64, Reject> {\n    next x = x + 1\n    reply ok(x)\n  }\n}\n",
    )
    .unwrap();
    let err_serve_tel_cas = run_cli_args(&[
        "serve",
        "--spec",
        mach_spec.to_str().unwrap(),
        "--caps",
        caps_path.to_str().unwrap(),
        "--events",
        events_path.to_str().unwrap(),
        "--telemetry-dir",
        default_repo_cas.join("tel").to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("M-4: serve --telemetry-dir inside <root>/.cas MUST fail even with custom --cas");
    assert!(
        err_serve_tel_cas.contains("overlapping pure-verified CAS"),
        "got: {err_serve_tel_cas}"
    );

    // 7. M-2: `check-spec --zoom full` preserves explicit step budget!
    if let Some(bin) = compiled_wrela_bin() {
        let out_default = Command::new(&bin)
            .args([
                "check-spec",
                spec_path.to_str().unwrap(),
                "--root",
                repo.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        let out_full = Command::new(&bin)
            .args([
                "check-spec",
                spec_path.to_str().unwrap(),
                "--zoom",
                "full",
                "--root",
                repo.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(out_default.status.success() && out_full.status.success());
        let j_def = parse_json(String::from_utf8_lossy(&out_default.stdout).trim()).unwrap();
        let j_full = parse_json(String::from_utf8_lossy(&out_full.stdout).trim()).unwrap();
        let full_audit = j_full.req_str("english_audit").unwrap();
        assert_eq!(
            j_def.req_str("english_audit").unwrap(),
            full_audit,
            "M-2: --zoom full must preserve explicit step budget identical to default audit"
        );
        assert!(
            full_audit.contains("Step budget: at most 7/1*n + 0*log2(n) + 0*n^2 + 19 steps.")
                && !full_audit.contains("Step budget: default"),
            "M-2: explicit step budget missing or marked default in --zoom full audit: {full_audit}"
        );
    }

    let _ = fs::remove_dir_all(&repo);
    let _ = fs::remove_dir_all(&cas_dir);
}

#[test]
fn cli_serve_sidecar_tcp_emits_run_start_end_and_guards_sidecar_paths() {
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;
    use std::thread;

    let repo = make_fake_tcb_workspace("serve_sidecar_e2e");
    let cas_dir = make_temp_dir("serve_sidecar_e2e_cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&repo).unwrap();

    let spec_src = r#"
machine sidecar_counter {
  state durable count : U64 = 10
  invariant count >= 0

  on inc(delta : U64) -> Result<U64, Reject> {
    require delta > 0
    next count = count + delta
    reply ok(count)
  }

  budget steps <= 256
  budget effects <= 4
}
"#;
    let spec_path = repo.join("sidecar_counter.wrela");
    fs::write(&spec_path, spec_src).unwrap();
    let (spec_bytes, checked) = load_and_check_spec(&spec_path, &repo).unwrap();

    const fn enc_addi(rd: u32, rs1: u32, imm12: i32) -> u32 {
        (((imm12 as u32) & 0x0fff) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x13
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
    const fn enc_add(rd: u32, rs1: u32, rs2: u32) -> u32 {
        ((rs2 & 0x1f) << 20) | ((rs1 & 0x1f) << 15) | ((rd & 0x1f) << 7) | 0x33
    }
    const RET: u32 = 0x0000_8067;

    let make_words = |reply_bump: i32| -> Vec<u32> {
        vec![
            enc_ld(6, 10, 0),            // count = in[0]
            enc_add(6, 6, 13),           // count += delta (a3)
            enc_sd(16, 6, 0),            // out[0] = count
            enc_addi(10, 0, 0),          // status = ok
            enc_addi(11, 6, reply_bump), // reply = count + reply_bump
            enc_addi(12, 0, 0),          // effect_count = 0
            RET,
        ]
    };

    let six_kernels = vec![
        "Lean default".to_string(),
        "Lean paranoid".to_string(),
        "lean4lean".to_string(),
        "nanoda".to_string(),
        "con-leche".to_string(),
        "con-ron".to_string(),
    ];
    let admit_candidate =
        |words: &[u32], cost_bound: AdmitCostBound, rep_alu: u64| -> (AdmitDigest, AdmitDigest) {
            let bin_bytes = encode_program_bytes(words);
            let bin_digest = admit_sha256(&bin_bytes);
            let rcpt = AdmissionReceipt::new(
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
                    bin_digest,
                    challenge_export_digest: None,
                    proof_export_digest: None,
                    solution_source_digest: None,
                    stdlib_digest: None,
                    cost_bound,
                    min_n: 1,
                    representative_n: 1,
                    representative_cost: AdmitCostVec {
                        alu: rep_alu,
                        mem: 12,
                        branch: 2,
                        mul_div: 0,
                    },
                    code_bytes: bin_bytes.len() as u64,
                    composition_style: CompositionStyle::Standalone,
                    niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                    kernels_ok: 6,
                    kernels_total: 6,
                    kernel_names: six_kernels.clone(),
                    source_authority: None,
                    checker_version: None,
                    authored_provenance: None,
                },
                ReceiptTelemetry::now(1),
            );
            fix_admit_app(&cas, &rcpt, &[bin_bytes.as_slice(), spec_bytes.as_slice()]);
            (rcpt.receipt_id, bin_digest)
        };

    // Admit primary first (sets App head), then divergent shadow with strictly dominating cost_bound
    // so shadow wins the MAP-Elites archive cell while App head remains primary!
    let (primary_rcpt, primary_bin_digest) = admit_candidate(
        &make_words(0),
        AdmitCostBound::from_linear(0, 64, 0, 24, 0, 8, 0, 0),
        24,
    );
    let (shadow_rcpt, _) = admit_candidate(
        &make_words(5),
        AdmitCostBound::from_linear(0, 48, 0, 20, 0, 6, 0, 0),
        16,
    );
    assert_ne!(primary_bin_digest, primary_rcpt);

    let caps_path = repo.join("caps.json");
    fs::write(
        &caps_path,
        r#"{"allowed_effects":[],"allow_tcp_send":false}"#,
    )
    .unwrap();
    let events_path = repo.join("events.ndjson");
    fs::write(
        &events_path,
        "{\"handler\":\"inc\",\"args\":[2]}\n{\"handler\":\"inc\",\"args\":[3]}\n",
    )
    .unwrap();

    // Locate compiled sidecar binaries adjacent to `wrela` (building only if missing).
    let wrela_bin = compiled_wrela_bin().expect("compiled wrela binary must exist");
    let target_dir = wrela_bin.parent().unwrap();
    let bin_shadowd = target_dir.join("wrela-shadowd");
    let bin_telemetryd = target_dir.join("wrela-telemetryd");
    if !bin_shadowd.is_file() || !bin_telemetryd.is_file() {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let status = Command::new("cargo")
            .args(["build", "-p", "wrela-sidecars", "--bins", "--quiet"])
            .current_dir(workspace_root)
            .status()
            .expect("spawn cargo build -p wrela-sidecars --bins");
        assert!(status.success(), "building wrela-sidecars bins failed");
    }

    let read_listening = |child: &mut std::process::Child, label: &str| -> String {
        let stdout = child.stdout.take().expect("piped stdout");
        let mut br = BufReader::new(stdout);
        let mut line = String::new();
        br.read_line(&mut line).expect("read LISTENING line");
        thread::spawn(move || {
            let mut sink = String::new();
            while br.read_line(&mut sink).unwrap_or(0) > 0 {
                sink.clear();
            }
        });
        line.trim()
            .strip_prefix("LISTENING ")
            .unwrap_or_else(|| panic!("{label} expected LISTENING line, got: {line:?}"))
            .to_string()
    };

    let sh_tel_dir = make_temp_dir("serve_sidecar_e2e_shadow_tel");
    let td_tel_dir = make_temp_dir("serve_sidecar_e2e_telemetryd_tel");
    let cli_tel_dir = make_temp_dir("serve_sidecar_e2e_cli_tel");

    let mut sh_proc = Command::new(&bin_shadowd)
        .args([
            "--primary-spec",
            spec_path.to_str().unwrap(),
            "--shadow",
            &format!("{}@{}", spec_path.display(), shadow_rcpt.to_hex()),
            "--cas",
            cas.root().to_str().unwrap(),
            "--root",
            repo.to_str().unwrap(),
            "--kernel-id",
            &kid.to_hex(),
            "--telemetry-dir",
            sh_tel_dir.to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let sh_addr = read_listening(&mut sh_proc, "wrela-shadowd");

    let mut td_proc = Command::new(&bin_telemetryd)
        .args([
            "--telemetry-dir",
            td_tel_dir.to_str().unwrap(),
            "--cas",
            cas.root().to_str().unwrap(),
            "--listen-tcp",
            "127.0.0.1:0",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let td_addr = read_listening(&mut td_proc, "wrela-telemetryd");

    run_cli_args(&[
        "serve",
        "--spec",
        spec_path.to_str().unwrap(),
        "--caps",
        caps_path.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--telemetry-dir",
        cli_tel_dir.to_str().unwrap(),
        "--sidecar-tcp",
        &sh_addr,
        "--sidecar-tcp",
        &td_addr,
        "--events",
        events_path.to_str().unwrap(),
    ])
    .expect("wrela serve --sidecar-tcp <shadowd> --sidecar-tcp <telemetryd> must succeed");

    let sh_out = sh_proc.wait_with_output().unwrap();
    assert!(
        sh_out.status.success(),
        "wrela-shadowd exited non-zero: {}",
        String::from_utf8_lossy(&sh_out.stderr)
    );
    let td_out = td_proc.wait_with_output().unwrap();
    assert!(
        td_out.status.success(),
        "wrela-telemetryd exited non-zero: {}",
        String::from_utf8_lossy(&td_out.stderr)
    );

    // 1. Verify wrela-shadowd produced real run manifest AND non-empty shadow_diffs.zst!
    let sh_runs: Vec<PathBuf> = fs::read_dir(sh_tel_dir.join("runs"))
        .expect("wrela-shadowd must create runs/ directory")
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(sh_runs.len(), 1, "expected 1 shadowd run manifest");
    let sh_manifest = parse_json(&fs::read_to_string(&sh_runs[0]).unwrap()).unwrap();
    assert_eq!(
        sh_manifest.req_str("primary_receipt_id").unwrap(),
        primary_rcpt.to_hex()
    );
    assert_eq!(
        sh_manifest.req_str("primary_bin_digest").unwrap(),
        primary_bin_digest.to_hex()
    );
    assert!(sh_tel_dir.join("shadow_diffs.zst").is_file());
    let diff_lines = wrela_sidecars::read_zst_ndjson(&sh_tel_dir.join("shadow_diffs.zst")).unwrap();
    assert_eq!(diff_lines.len(), 2, "expected 2 shadow diff records");
    assert!(
        diff_lines
            .iter()
            .all(|d| d.get("diverged").and_then(|v| v.as_bool()) == Some(true)),
        "expected divergent shadow diffs, got: {diff_lines:?}"
    );

    // 2. Verify wrela-telemetryd produced clean run manifest from RunStart (bin_digest != receipt_id, real cost)!
    let td_runs: Vec<PathBuf> = fs::read_dir(td_tel_dir.join("runs"))
        .expect("wrela-telemetryd must create runs/ directory")
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(td_runs.len(), 1, "expected 1 telemetryd run manifest");
    let td_manifest = parse_json(&fs::read_to_string(&td_runs[0]).unwrap()).unwrap();
    assert_eq!(
        td_manifest.req_str("primary_receipt_id").unwrap(),
        primary_rcpt.to_hex()
    );
    assert_eq!(
        td_manifest.req_str("primary_bin_digest").unwrap(),
        primary_bin_digest.to_hex()
    );
    assert_ne!(
        td_manifest.req_str("primary_bin_digest").unwrap(),
        td_manifest.req_str("primary_receipt_id").unwrap(),
        "RunStart must populate real bin_digest distinct from receipt_id"
    );
    let cb = td_manifest.req_object("cost_bound").unwrap();
    assert_eq!(cb.req_u64("alu").unwrap(), 64);
    assert_eq!(cb.req_u64("mem").unwrap(), 24);
    assert_eq!(cb.req_u64("branch").unwrap(), 8);
    assert_eq!(cb.req_u64("total").unwrap(), 96);
    assert!(td_tel_dir.join("metrics.zst").is_file());
    let ev_lines = wrela_sidecars::read_zst_ndjson(&td_tel_dir.join("events.zst")).unwrap();
    assert_eq!(ev_lines.len(), 2);
    let first_cost_total = ev_lines[0]
        .req_object("cost_headroom")
        .unwrap()
        .req_object("cost_vec")
        .unwrap()
        .req_u64("total")
        .unwrap();
    assert_eq!(
        first_cost_total, 38,
        "RunStart must carry real representative_cost (24+12+2=38)"
    );

    // 3. Defect #1 via `wrela serve`: `--sidecar-pipe` and `--sidecar-unix` overlapping CAS or regular files MUST fail closed!
    let cas_obj_path = cas.object_path(primary_bin_digest);
    let cas_obj_before = fs::read(&cas_obj_path).unwrap();
    let err_cas_pipe = run_cli_args(&[
        "serve",
        "--spec",
        spec_path.to_str().unwrap(),
        "--caps",
        caps_path.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--telemetry-dir",
        cli_tel_dir.to_str().unwrap(),
        "--sidecar-pipe",
        cas_obj_path.to_str().unwrap(),
        "--events",
        events_path.to_str().unwrap(),
    ])
    .expect_err("wrela serve --sidecar-pipe <cas>/objects/<digest> MUST fail closed");
    assert!(
        err_cas_pipe.contains("overlapping pure-verified CAS"),
        "got: {err_cas_pipe}"
    );
    assert_eq!(fs::read(&cas_obj_path).unwrap(), cas_obj_before);

    let err_cas_unix = run_cli_args(&[
        "serve",
        "--spec",
        spec_path.to_str().unwrap(),
        "--caps",
        caps_path.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--telemetry-dir",
        cli_tel_dir.to_str().unwrap(),
        "--sidecar-unix",
        cas.root().join("bad.sock").to_str().unwrap(),
        "--events",
        events_path.to_str().unwrap(),
    ])
    .expect_err("wrela serve --sidecar-unix <cas>/bad.sock MUST fail closed");
    assert!(
        err_cas_unix.contains("overlapping pure-verified CAS"),
        "got: {err_cas_unix}"
    );

    let reg_file = repo.join("do_not_corrupt.txt");
    let reg_before = b"immutable regular file contents\n".to_vec();
    fs::write(&reg_file, &reg_before).unwrap();
    let err_reg_pipe = run_cli_args(&[
        "serve",
        "--spec",
        spec_path.to_str().unwrap(),
        "--caps",
        caps_path.to_str().unwrap(),
        "--cas",
        cas.root().to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--telemetry-dir",
        cli_tel_dir.to_str().unwrap(),
        "--sidecar-pipe",
        reg_file.to_str().unwrap(),
        "--events",
        events_path.to_str().unwrap(),
    ])
    .expect_err("wrela serve --sidecar-pipe <regular_file> MUST fail closed");
    assert!(err_reg_pipe.contains("non-FIFO"), "got: {err_reg_pipe}");
    assert_eq!(fs::read(&reg_file).unwrap(), reg_before);

    let _ = fs::remove_dir_all(&repo);
    let _ = fs::remove_dir_all(&cas_dir);
    let _ = fs::remove_dir_all(&sh_tel_dir);
    let _ = fs::remove_dir_all(&td_tel_dir);
    let _ = fs::remove_dir_all(&cli_tel_dir);
}
