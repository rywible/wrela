use super::*;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::cas::StdlibModulePayload;
use crate::elf::encode_program_bytes;
use crate::policy::{DistillPair, MdlReport, check_mdl_distill};
use crate::procgen::generate_specs;
use wrela_spec::CostVec;

static BIN_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn make_temp_dir(tag: &str) -> PathBuf {
    let seq = BIN_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = env::temp_dir().join(format!(
        "wrela_cli_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn make_fake_tcb_workspace(tag: &str) -> PathBuf {
    let dir = make_temp_dir(tag);
    let real_defaults = include_bytes!("../../../../wrela/defaults.wrela");
    let files: &[(&str, &[u8])] = &[
        ("lean-toolchain", b"leanprover/lean4:v4.37.1\n"),
        ("lakefile.toml", b"name = \"wrela\"\n"),
        ("lake-manifest.json", b"{\"version\":\"1.1.0\"}\n"),
        ("Wrela.lean", b"import Wrela.Constitution.Bridge\n"),
        ("Cargo.toml", b"[workspace]\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\"]\n"),
        ("Cargo.lock", b"version = 4\n"),
        ("crates/wrela-spec/Cargo.toml", b"[package]\nname = \"wrela-spec\"\n"),
        ("crates/wrela-gate/Cargo.toml", b"[package]\nname = \"wrela-gate\"\n"),
        ("wrela/GRAMMAR.md", b"# grammar\n"),
        ("wrela/defaults.wrela", real_defaults),
        ("Wrela/Isa/Rv64.lean", b"-- isa\n"),
        ("Wrela/Semantics.lean", b"-- semantics\n"),
        ("Wrela/Constitution/Defaults.lean", b"-- defaults\n"),
        ("Wrela/Constitution/Bridge.lean", b"-- bridge\n"),
        ("crates/wrela-spec/src/lib.rs", b"pub fn s() {}\n"),
        ("crates/wrela-gate/src/main.rs", b"fn main() {}\n"),
        ("crates/wrela-gate/src/serve.rs", b"pub fn serve() {}\n"),
        ("crates/wrela-gate/src/dst.rs", b"pub fn dst() {}\n"),
        ("crates/wrela-gate/src/policy.rs", b"pub fn p() {}\n"),
        ("crates/wrela-gate/src/procgen.rs", b"pub fn g() {}\n"),
    ];
    for (rel, bytes) in files {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, bytes).unwrap();
    }
    dir
}

fn run_cli_args(args: &[&str]) -> Result<(), String> {
    let owned: Vec<String> = args.iter().map(|s| (*s).to_string()).collect();
    run_cli(&owned)
}

fn compiled_wrela_bin() -> Option<PathBuf> {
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

    // Pure binary: a0 = IN_BASE[0] + a1 (len) + a2 (arg)
    let pure_words = [
        0x0005_3283u32, // ld t0, 0(a0)
        0x00b2_82b3u32, // add t0, t0, a1
        0x00c2_8533u32, // add a0, t0, a2
        0x0000_8067u32, // ret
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

    // Machine binary: post_state[0] = IN_BASE[0] | (1 << 0) when cmd == 0; status = 0, reply = 7, effect_count = 0
    let mach_words = [
        0x0005_3283u32, // ld t0, 0(a0)
        0x0012_e293u32, // ori t0, t0, 1
        0x0058_3023u32, // sd t0, 0(a6)
        0x0000_0513u32, // addi a0, x0, 0
        0x0070_0593u32, // addi a1, x0, 7
        0x0000_0613u32, // addi a2, x0, 0 (effect_count = 0)
        0x0000_8067u32, // ret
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

    // Also invoke the compiled wrela binary directly when built.
    if let Some(bin) = compiled_wrela_bin() {
        let help = Command::new(&bin).arg("--help").output().unwrap();
        assert!(help.status.success());
        let help_txt = String::from_utf8_lossy(&help.stdout);
        assert!(help_txt.contains("check-spec"));
        assert!(help_txt.contains("eval-bin"));
        assert!(help_txt.contains("admit-checker"));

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
        let parsed = crate::json::parse_json(&String::from_utf8_lossy(&out.stdout)).unwrap();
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
        let pm = crate::json::parse_json(&String::from_utf8_lossy(&out_m.stdout)).unwrap();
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
    let kid = kernel_identity_digest(&repo).unwrap();

    // RV64IM summing loop for demo_sum:
    //   addi t0, x0, 0      (sum = 0)
    //   addi t1, x0, 0      (i = 0)
    // loop:
    //   bgeu t1, a1, done   (+28)
    //   slli t2, t1, 3
    //   add  t2, a0, t2
    //   ld   t3, 0(t2)
    //   add  t0, t0, t3
    //   addi t1, t1, 1
    //   jal  x0, -24
    // done:
    //   addi a0, t0, 0
    //   ret
    let sum_words = [
        0x0000_0293u32, // addi t0, x0, 0
        0x0000_0313u32, // addi t1, x0, 0
        0x00b3_7e63u32, // bgeu t1, a1, +28 (7 insns ahead -> done)
        0x0033_1393u32, // slli t2, t1, 3
        0x0075_03b3u32, // add  t2, a0, t2
        0x0003_be03u32, // ld   t3, 0(t2)
        0x01c2_82b3u32, // add  t0, t0, t3
        0x0013_0313u32, // addi t1, t1, 1
        0xfe9f_f06fu32, // jal  x0, -24 (back to bgeu)
        0x0002_8513u32, // addi a0, t0, 0
        0x0000_8067u32, // ret
    ];

    // Admit into .cas/verified/ (all object writes happen inside admit_verified_app under lock).
    let bin_bytes = encode_program_bytes(&sum_words);
    let bin_digest = sha256(&bin_bytes);
    let spec_digest = sha256(&spec_bytes);
    let receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(checked.behavior_id),
            deploy_id: Some(DeployId::new(checked.deploy_id.digest())),
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(spec_digest),
            bin_digest,
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(5, 4, 1, 0, 2, 2, 0, 0),
            min_n: 1,
            representative_n: 8,
            representative_cost: CostVec {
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
        },
        ReceiptTelemetry::now(5),
    );
    cas.admit_verified_app(
        &receipt,
        &[bin_bytes.as_slice(), spec_bytes.as_slice()],
        false,
        false,
    )
    .unwrap();

    // 1. `wrela run` succeeds and computes exact sum on qemu-riscv64.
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
        let parsed = crate::json::parse_json(&String::from_utf8_lossy(&run_ok.stdout)).unwrap();
        assert_eq!(parsed.req_u64("result").unwrap(), 100);
        assert!(parsed.req_bool("verified").unwrap());
    }

    // 2. `--bin` bypass on `wrela run` MUST be rejected!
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

    // 2b. M3: Out-of-domain input length (pureDomain [1..8]) rejected BEFORE QEMU!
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

    // 2c. M3: Budget (deploy_id) mismatch rejected unless --allow-budget-mismatch is passed!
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

    // 3. Tampering with verified binary fails closed!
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

    // 4. Editing a TCB file changes kernel_id -> `wrela run` fails closed!
    fs::write(repo.join("Wrela/Isa/Rv64.lean"), b"-- modified isa\n").unwrap();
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
fn cli_install_compiler_compile_distill_promote_inspect_and_gc() {
    let repo = make_fake_tcb_workspace("full_cli_flow");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);

    // 1. `wrela check-spec` and `wrela kernel-id`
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

    // 2. Stage-1 compiler installs ONLY under `.cas/unverified/compilers/` and compiles into `.cas/unverified/staging/`.
    let compiler_script = repo.join("mock_compiler.sh");
    // Writes valid 2-word RV64IM prog.bin (`addi a0, x0, 0; ret`) into $3 (`--out <dir>`).
    fs::write(
        &compiler_script,
        "#!/bin/sh\nset -e\nmkdir -p \"$3\"\nprintf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n",
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt as _;
    let mut perms = fs::metadata(&compiler_script).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&compiler_script, perms).unwrap();

    run_cli_args(&[
        "install-compiler",
        compiler_script.to_str().unwrap(),
        "--name",
        "mock_v1",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .unwrap();
    assert!(!cas.verified_dir().exists());
    assert!(cas.unverified_compilers_dir().join("active.json").is_file());

    run_cli_args(&[
        "compile",
        spec1_path.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .unwrap();
    // Default compile output landed in `.cas/unverified/staging/`, still zero writes to `.cas/verified/`!
    assert!(!cas.verified_dir().exists());
    assert!(fs::read_dir(cas.unverified_staging_dir()).unwrap().next().is_some());

    // 3. `wrela distill`:
    //    - Rejects reserved stdlib module names like `Init.lean` (C1)
    //    - Accepts valid MDL dry-run when refactored proofs genuinely import and reference `CommonLemmas.`
    //    - Rejects non-dry-run distill when baselines lack admitted verified receipts (C1)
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

    // Reserved module name `Init.lean` MUST be rejected even on --dry-run!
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

    // Non-dry-run distill MUST reject when baseline specs are NOT admitted in `.cas/verified/`!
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

    // Dry-run succeeds when MDL and library usage pass.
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

    // Install a verified stdlib via CAS API to test `stdlib`, `inspect`, `ls`, and `gc`.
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
    let kid = kernel_identity_digest(&repo).unwrap();
    cas.install_verified_stdlib(
        StdlibModulePayload {
            module_name: "CommonLemmas",
            source_bytes: shared.as_bytes(),
            olean_bytes: b"fake_common_lemmas_olean",
            export_bytes: b"{\"mod\":\"CommonLemmas\"}\n",
            const_names: vec!["CommonLemmas.shared_bound".to_string()],
            deps: Vec::new(),
            library_size: mdl_rep.lib_size as u64,
        },
        vec![c1.behavior_id, c2.behavior_id],
        &mdl_rep,
        vec![
            "Lean default".into(),
            "Lean paranoid".into(),
            "lean4lean".into(),
            "nanoda".into(),
            "con-leche".into(),
            "con-ron".into(),
        ],
        kid,
        false,
        None,
    )
    .unwrap();

    run_cli_args(&["stdlib", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
    run_cli_args(&["inspect", "stdlib", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();
    run_cli_args(&["ls", "--cas", cas_dir.to_str().unwrap(), "--json"]).unwrap();

    // 4. `wrela gc --prune-unverified` cleans `.cas/unverified/staging/` while keeping verified stdlib intact.
    run_cli_args(&[
        "gc",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--prune-unverified",
        "--json",
    ])
    .unwrap();
    assert!(fs::read_dir(cas.unverified_staging_dir()).unwrap().next().is_none());
    assert!(cas.read_verified_stdlib().unwrap().is_some());

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn cli_m3_machine_domain_m6_recover_flag_l3_compiler_kid_and_refactored_parser() {
    let repo = make_fake_tcb_workspace("sec_cli_regressions");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = kernel_identity_digest(&repo).unwrap();

    // 1. M3 machineDomain validation for Seats (cap=8): reject len != 1, bit >= cap, out_words != 1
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
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(seats_checked.behavior_id),
            deploy_id: Some(seats_checked.deploy_id),
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(&seats_bytes)),
            bin_digest: sha256(&dummy_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::zero(),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec { alu: 10, mem: 0, branch: 0, mul_div: 0 },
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
        },
        ReceiptTelemetry::now(1),
    );
    cas.admit_verified_app(
        &seats_receipt,
        &[dummy_bin.as_slice(), seats_bytes.as_slice()],
        false,
        false,
    )
    .unwrap();

    // Bit 8 set violates cap=8!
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

    // Multiple state words violates seats machineDomain (len == 1)!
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

    // Wrong --out-words violates seats machineDomain!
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

    // 1b. M3 machineDomain validation for Ledger (accounts=4): reject len != 4 or out-words != 4
    let ledger_path = repo.join("l4.wrela");
    fs::write(&ledger_path, include_str!("../../../../specs/ledger.wrela")).unwrap();
    let (ledger_bytes, ledger_checked) = load_and_check_spec(&ledger_path, &repo).unwrap();
    let ledger_receipt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(ledger_checked.behavior_id),
            deploy_id: Some(ledger_checked.deploy_id),
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(&ledger_bytes)),
            bin_digest: sha256(&dummy_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::zero(),
            min_n: 4,
            representative_n: 4,
            representative_cost: CostVec { alu: 10, mem: 0, branch: 0, mul_div: 0 },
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
        },
        ReceiptTelemetry::now(1),
    );
    cas.admit_verified_app(
        &ledger_receipt,
        &[dummy_bin.as_slice(), ledger_bytes.as_slice()],
        false,
        false,
    )
    .unwrap();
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

    // 2. M6 CLI `recover` refuses healthy head without `--force-rollback` and succeeds with it!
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

    // 3. C1 `--refactored` parser handles both 2-field and 4-field with inline CSV cost!
    let parsed = parse_refactored_entries(
        "s1.wrela:r1.lean,s2.wrela:p2.bin:4,8,1,2,2,1,0,0:r2.lean",
    )
    .expect("refactored parser must handle mixed 2-field and 4-field entries");
    assert_eq!(parsed.len(), 2);
    assert_eq!(parsed[0].spec_path, PathBuf::from("s1.wrela"));
    assert_eq!(parsed[0].bin_path, None);
    assert_eq!(parsed[0].proof_path, PathBuf::from("r1.lean"));
    assert_eq!(parsed[1].spec_path, PathBuf::from("s2.wrela"));
    assert_eq!(parsed[1].bin_path, Some(PathBuf::from("p2.bin")));
    assert_eq!(parsed[1].cost_spec.as_deref(), Some("4,8,1,2,2,1,0,0"));
    assert_eq!(parsed[1].proof_path, PathBuf::from("r2.lean"));

    // 4. L3: `materialize_compiler` propagates `kernel_identity_digest` errors instead of `.ok()`!
    cas.install_verified_compiler(
        "stage2_c",
        b"#!/bin/sh\nexit 0\n",
        None,
        CostBound::zero(),
        kid,
        "test",
    )
    .unwrap();
    let mat_ok = materialize_compiler(None, &cas, &repo).expect("valid root materializes");
    assert_eq!(mat_ok.tier, "verified_stage2");
    assert!(mat_ok.path.is_file());
    drop(mat_ok);

    fs::remove_file(repo.join("lean-toolchain")).unwrap();
    let mat_err = materialize_compiler(None, &cas, &repo)
        .err()
        .expect("missing TCB file must fail materialize_compiler");
    assert!(mat_err.contains("missing required TCB file"), "got: {mat_err}");

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn cli_h2_admit_rejects_both_solution_lean_and_export_and_c1_detects_kid_drift() {
    let repo = make_fake_tcb_workspace("admit_mutual_excl");
    let cas_dir = repo.join(".cas");
    let kid_before = kernel_identity_digest(&repo).unwrap();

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

    // Passing BOTH --solution-lean and --solution-export MUST fail immediately!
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

    // C1: verify_kernel_id_unchanged passes when TCB is unchanged and fails closed on drift!
    verify_kernel_id_unchanged(&repo, kid_before).expect("unchanged TCB must pass");
    fs::write(repo.join("Wrela/Semantics.lean"), b"-- modified mid-admission\n").unwrap();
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
    let kid = kernel_identity_digest(&repo).unwrap();
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    // 1. P0 #3: `representative_n_for_spec` returns `accounts` (4) for Ledger(4), 1 for Seats, max_len for Pure.
    let ledger_path = repo.join("ledger.wrela");
    fs::write(&ledger_path, include_str!("../../../../specs/ledger.wrela")).unwrap();
    let (_, ledger_checked) = load_and_check_spec(&ledger_path, &repo).unwrap();
    assert_eq!(representative_n_for_spec(&ledger_checked), 4);
    assert_eq!(min_n_for_spec(&ledger_checked), 4);

    let seats_path = repo.join("seats.wrela");
    fs::write(&seats_path, include_str!("../../../../specs/seats.wrela")).unwrap();
    let (_, seats_checked) = load_and_check_spec(&seats_path, &repo).unwrap();
    assert_eq!(representative_n_for_spec(&seats_checked), 1);
    assert_eq!(min_n_for_spec(&seats_checked), 1);

    let argmin_path = repo.join("argmin.wrela");
    fs::write(&argmin_path, include_str!("../../../../specs/search_argmin.wrela")).unwrap();
    let (_, argmin_checked) = load_and_check_spec(&argmin_path, &repo).unwrap();
    assert_eq!(representative_n_for_spec(&argmin_checked), 1024);
    assert_eq!(min_n_for_spec(&argmin_checked), 1);

    // 2. P0 #1: `invoke_compiler` runs inside `bwrap` and blocks writing `spec_file` or `.cas/verified/`!
    cas.ensure_verified_layout().unwrap();
    let pwn_target = cas.verified_dir().join("pwned.txt");
    let hostile_compiler = repo.join("hostile_compiler.sh");
    fs::write(
        &hostile_compiler,
        format!(
            "#!/bin/sh\nset -e\n\
                 if echo TAMPER > \"$1\" 2>/dev/null; then exit 41; fi\n\
                 if echo PWN > '{}' 2>/dev/null; then exit 42; fi\n\
                 mkdir -p \"$3\"\n\
                 printf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n",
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
        .expect("sandboxed compiler must succeed only when writes to spec and .cas/verified fail");
    assert_eq!(fs::read(&argmin_path).unwrap(), orig_spec, "spec_file must be unmodified");
    assert!(!pwn_target.exists(), ".cas/verified/pwned.txt must not exist on host");

    // 3. P0 #2: `eval-bin` with real Lean `rv64_diff_runner` rejects JOP HALT_ADDR+0x1c,
    //    unaligned LD, and < RAM_BASE read!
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
        // a) JOP jumping to HALT_ADDR + 0x1c (`addi t0, ra, 0x1c; jalr x0, t0, 0`)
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
        .expect_err("rv64_diff_runner MUST reject JOP jump to HALT_ADDR+0x1c");
        assert!(err_jop.contains("rv64_diff_runner"), "got: {err_jop}");

        // b) Unaligned LD (`ld t0, 1(a0); ret`)
        let unalign_bin = repo.join("exploit_unaligned.bin");
        fs::write(&unalign_bin, encode_program_bytes(&[0x0015_3283, 0x0000_8067])).unwrap();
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
        assert!(err_unalign.contains("rv64_diff_runner"), "got: {err_unalign}");

        // c) Read below RAM_BASE (`ld t0, -0x800(a0); ret` -> 0x3ffff800)
        let below_ram_bin = repo.join("exploit_below_ram.bin");
        fs::write(&below_ram_bin, encode_program_bytes(&[0x8005_3283, 0x0000_8067])).unwrap();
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

    // 4. P1 #5: Real Stage-2 `--checker <k1_hash>` execution on QEMU (accept when 0, fail closed when 1)
    //    + `admit-checker` rejects `u64::MAX` bounds!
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

    // Candidate 2-word pure binary: `addi a0, x0, 0; ret`
    let cand_bin = repo.join("cand_2w.bin");
    fs::write(&cand_bin, encode_program_bytes(&[0x0000_0513, 0x0000_8067])).unwrap();
    let sum_spec = repo.join("sum_k1.wrela");
    fs::write(
        &sum_spec,
        "spec sum_k1 {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == sum(xs)\n}\n",
    )
    .unwrap();
    let (_, sum_checked) = load_and_check_spec(&sum_spec, &repo).unwrap();

    // Install two verified K1 checkers into `.cas/verified/heads/checker/`:
    //   k1_accept: checks wire[count_idx] (cand_words.len()) == 2 -> returns 0 iff 2 words!
    //   k1_reject: always returns 1 (`addi a0, x0, 1; ret`)
    let count_word_idx = wrela_spec::encode_spec_wire(&sum_checked.lowered).len() + 20;
    let count_byte_off = (count_word_idx * 8) as u32;
    let ld_t0_count = ((count_byte_off & 0x0fff) << 20) | (10 << 15) | (0x3 << 12) | (5 << 7) | 0x03;
    let k1_accept_words = [ld_t0_count, 0xffe2_8513u32, 0x0000_8067u32];
    let k1_reject_words = [0x0010_0513u32, 0x0000_8067u32];
    let admit_k1 = |words: &[u32]| -> Digest {
        let bytes = encode_program_bytes(words);
        let dig = sha256(&bytes);
        let rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 2,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                kernel_id: kid,
                checker_mode: "root".to_string(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: dig,
                challenge_export_digest: None,
                proof_export_digest: None,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, 4, 0, 1, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec { alu: 4, mem: 1, branch: 1, mul_div: 0 },
                code_bytes: bytes.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels.clone(),
            },
            ReceiptTelemetry::now(1),
        );
        cas.admit_verified_checker(&rcpt, &[bytes.as_slice()]).unwrap();
        dig
    };
    let k1_accept_dig = admit_k1(&k1_accept_words);
    let k1_reject_dig = admit_k1(&k1_reject_words);

    // Rejecting K1 checker MUST fail closed (never falls back to root, never writes app head)!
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
    assert!(cas.read_head(&HeadSlot::App(sum_checked.behavior_id)).unwrap().is_none());

    // Pure spec MUST reject `--composition-style modular` and `--composition-style fused`!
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
    assert!(err_pure_mod.contains("only valid for `compose`"), "got: {err_pure_mod}");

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
    assert!(err_pure_fus.contains("only valid for `compose`"), "got: {err_pure_fus}");

    // Accepting K1 checker executes on QEMU over encoded v2 wire, admits receipt stamped
    // `k1:<hash>` with `CompositionStyle::Standalone`, and `wrela run` verifies the transitive chain!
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
        .resolve_verified_app_binary(sum_checked.behavior_id, None, kid)
        .expect("transitive k1 trust chain must resolve cleanly");
    assert_eq!(resolved.receipt.body.checker_mode, format!("k1:{k1_accept_dig}"));
    assert_eq!(resolved.receipt.body.composition_style, CompositionStyle::Standalone);
    assert_eq!(resolved.receipt.body.niche.composition_style, CompositionStyle::Standalone);
    assert!(resolved.receipt.body.sandboxed);

    // 5. P0 #4: `wrela distill` rejects baselines without authenticated `solution_source_digest`!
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
        &format!("{}:{}, {}:{}", sum_spec.display(), b1_p.display(), sum_spec2.display(), b2_p.display()),
        "--refactored",
        &format!("{}:{}, {}:{}", sum_spec.display(), r1_p.display(), sum_spec2.display(), r2_p.display()),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ])
    .expect_err("distill MUST reject baselines without authenticated solution_source_digest");
    assert!(err_distill.contains("solution_source_digest"), "got: {err_distill}");

    // 6. P1 #6: `recover-stdlib` restores missing `heads/stdlib`!
    let mdl = crate::policy::MdlReport {
        lib_name: "MyLib".to_string(),
        lib_size: 20,
        before_total: 200,
        after_total: 100,
        saved_units: 100,
        spec_count: 2,
    };
    let (_, stdlib_rcpt, _) = cas
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "MyLib",
                source_bytes: shared.as_bytes(),
                olean_bytes: b"mylib_olean",
                export_bytes: b"{\"mod\":\"MyLib\"}\n",
                const_names: vec!["shared_bound".into()],
                deps: Vec::new(),
                library_size: 20,
            },
            vec![sum_checked.behavior_id],
            &mdl,
            six_kernels,
            kid,
            false,
            None,
        )
        .unwrap();
    fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();
    run_cli_args(&[
        "recover-stdlib",
        "--receipt",
        &stdlib_rcpt.to_hex(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ])
    .expect("recover-stdlib must restore missing heads/stdlib");
    assert!(cas.verify_verified_stdlib(kid).unwrap().is_some());

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn stage3_eval_compiler_clean_single_json_and_seed_decoupling() {
    // Verify generated spec names never embed `<seed>` (`eval_task_<idx>`).
    let specs = generate_specs(987_654_321, 3);
    for (idx, s) in specs.iter().enumerate() {
        assert_eq!(s.name, format!("eval_task_{idx}"));
        assert!(
            !s.source.contains("987654321"),
            "generated spec source must not expose seed: {}",
            s.source
        );
    }

    // Verify `admit_internal(..., quiet=true)` and `eval-compiler --json` emit a single clean
    // JSON document (zero leading non-JSON lines) when run via the compiled `wrela` binary
    // against a v2-compatible compiler producing real RV64IM argmin/argmax binaries.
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
    # x5=best_idx, x6=best_val, x7=i, x28=ptr, x29=val; a0(x10)=IN_BASE, a1(x11)=len
    if is_argmax:
        skip_br = enc_b(12, 6, 29, 0x6) if is_largest else enc_b(12, 29, 6, 0x7)  # bltu x29,x6 / bgeu x6,x29
    else:
        skip_br = enc_b(12, 29, 6, 0x6) if is_largest else enc_b(12, 6, 29, 0x7)  # bltu x6,x29 / bgeu x29,x6
    words = [
        enc_i(0, 0, 0, 5, 0x13),      # 0: addi x5, x0, 0
        enc_i(0, 10, 3, 6, 0x03),     # 1: ld x6, 0(a0)
        enc_i(1, 0, 0, 7, 0x13),      # 2: addi x7, x0, 1
        enc_i(8, 10, 0, 28, 0x13),    # 3: addi x28, a0, 8
        enc_b(32, 11, 7, 0x7),        # 4: bgeu x7, a1, done (12)
        enc_i(0, 28, 3, 29, 0x03),    # 5: ld x29, 0(x28)
        skip_br,                      # 6: skip update -> 9
        enc_i(0, 7, 0, 5, 0x13),      # 7: addi x5, x7, 0
        enc_i(0, 29, 0, 6, 0x13),     # 8: addi x6, x29, 0
        enc_i(1, 7, 0, 7, 0x13),      # 9: addi x7, x7, 1
        enc_i(8, 28, 0, 28, 0x13),    # 10: addi x28, x28, 8
        enc_j(-28, 0),                # 11: jal x0, loop (4)
        enc_i(0, 5, 0, 10, 0x13),     # 12: addi a0, x5, 0
        enc_i(0, 1, 0, 0, 0x67),      # 13: jalr x0, 0(ra)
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

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn stage3a_stale_stdlib_no_deadlock_out_overmount_symlinks_and_diff_runner() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};

    let repo = make_fake_tcb_workspace("stage3a_audit_fixes");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid1 = kernel_identity_digest(&repo).unwrap();
    let kid2 = KernelId::new(sha256(b"new_tcb_epoch_kernel_id"));
    let bid = BehaviorId::new(sha256(b"behavior_s3a_stdlib"));
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    // 1. HIGH #1: Stale `heads/stdlib` (bound to kid1) must NOT deadlock standalone admission
    //    under a new `kernel_id` (kid2), while corrupt `heads/stdlib` MUST still fail closed!
    let mdl = crate::policy::MdlReport {
        lib_name: "EpochLib".to_string(),
        lib_size: 20,
        before_total: 200,
        after_total: 100,
        saved_units: 100,
        spec_count: 2,
    };
    cas.install_verified_stdlib(
        StdlibModulePayload {
            module_name: "EpochLib",
            source_bytes: b"theorem ok : True := trivial\n",
            olean_bytes: b"epoch_lib_olean",
            export_bytes: b"{\"mod\":\"EpochLib\"}\n",
            const_names: vec!["EpochLib.ok".into()],
            deps: Vec::new(),
            library_size: 20,
        },
        vec![bid],
        &mdl,
        six_kernels,
        kid1,
        false,
        None,
    )
    .unwrap();

    let loaded_same = load_stdlib_modules_for_proof(None, &cas, &repo, kid1)
        .expect("matching epoch stdlib must auto-load");
    assert_eq!(loaded_same.mounts.len(), 1);
    assert!(loaded_same.digest.is_some());

    let loaded_new_epoch = load_stdlib_modules_for_proof(None, &cas, &repo, kid2)
        .expect("stale-epoch stdlib must be skipped (not deadlock) under new kernel_id");
    assert!(loaded_new_epoch.mounts.is_empty());
    assert!(loaded_new_epoch.digest.is_none());

    // Corrupt heads/stdlib checksum -> MUST still fail closed (never silently treated as None)!
    let stdlib_head = cas.head_path(&HeadSlot::Stdlib);
    let orig_stdlib_head = fs::read(&stdlib_head).unwrap();
    fs::write(&stdlib_head, b"{\"record_digest\":\"00\",\"head_sha256\":\"bad\"}").unwrap();
    let corrupt_err = load_stdlib_modules_for_proof(None, &cas, &repo, kid2)
        .err()
        .expect("corrupt heads/stdlib must fail closed");
    assert!(
        corrupt_err.contains("corrupt") || corrupt_err.contains("head"),
        "unexpected error for corrupt stdlib head: {corrupt_err}"
    );
    fs::write(&stdlib_head, &orig_stdlib_head).unwrap();

    // 2. HIGH #2: `invoke_compiler` rejects `--out` overlapping `<repo>`, TCB/build subtrees,
    //    or compiler binary (and does not create forbidden subdirs).
    let dummy_compiler = repo.join("dummy_comp.sh");
    fs::write(
        &dummy_compiler,
        "#!/bin/sh\nmkdir -p \"$3\"\nprintf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n",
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
    assert!(err_repo.contains("refusing to invoke compiler"), "got: {err_repo}");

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
    assert!(
        !forbidden_new_sub.exists(),
        "rejected --out inside protected subtree must not be created"
    );

    for sub in ["Wrela", "wrela", "target"] {
        let err_tcb = invoke_compiler(&mat, &spec_path, &repo.join(sub), &repo, &cas)
            .expect_err("protected TCB/build subtree MUST be rejected");
        assert!(
            err_tcb.contains("protected repository subtree"),
            "subtree {sub} error: {err_tcb}"
        );
    }

    // Compiler in isolated directory -> `--out <compiler_dir>` MUST be rejected!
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

    // 3. MEDIUM #4: `ensure_regular_file` and compilers creating symlinks at `cost.txt` or `prog.bin`!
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

    // Compiler emitting symlink at `cost.txt` -> rejected by BOTH `compile` and `eval-compiler`!
    let sym_cost_comp = repo.join("sym_cost_comp.sh");
    fs::write(
        &sym_cost_comp,
        "#!/bin/sh\nset -e\nmkdir -p \"$3\"\n\
             printf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/prog.bin\"\n\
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
    assert!(err_compile_cost.contains("symlink"), "got: {err_compile_cost}");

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
    assert!(err_eval_cost.contains("eval-compiler failed"), "got: {err_eval_cost}");

    // Compiler emitting symlink at `prog.bin` -> rejected by `compile`!
    let sym_bin_comp = repo.join("sym_bin_comp.sh");
    fs::write(
        &sym_bin_comp,
        "#!/bin/sh\nset -e\nmkdir -p \"$3\"\n\
             printf '\\x13\\x05\\x00\\x00\\x67\\x80\\x00\\x00' > \"$3/real_prog.bin\"\n\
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
    assert!(err_compile_bin.contains("symlink"), "got: {err_compile_bin}");

    // 4. LOW #6: DIFF_RUNNER_TIMEOUT == 30s and BrokenPipe still reaps child & surfaces stderr!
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
    let kid = kernel_identity_digest(&repo).unwrap();
    let six_kernels = vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ];

    // 1. HIGH #2: `cmd_run` rejects a machine state that passes length/bitset checks but
    //    violates a real lowered `WPred` invariant (`tokens <= 10`) BEFORE QEMU!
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
            schema_version: 2,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(rl_checked.behavior_id),
            deploy_id: Some(rl_checked.deploy_id),
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: Some(sha256(&rl_bytes)),
            bin_digest: sha256(&rl_bin),
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
            code_bytes: rl_bin.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&rl_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels.clone(),
        },
        ReceiptTelemetry::now(1),
    );
    cas.admit_verified_app(&rl_rcpt, &[rl_bin.as_slice(), rl_bytes.as_slice()], false, false)
        .unwrap();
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

    // 2. HIGH #4: `wrela distill --append` double-counting & free-riding prevention!
    let bid1 = BehaviorId::new(sha256(b"distill_s1"));
    let bid2 = BehaviorId::new(sha256(b"distill_s2"));
    let mdl_parent = MdlReport {
        lib_name: "ParentLib".to_string(),
        lib_size: 400,
        before_total: 1000,
        after_total: 500,
        saved_units: 500,
        spec_count: 2,
    };
    let (_, parent_rcpt_id, _) = cas
        .install_verified_stdlib(
            StdlibModulePayload {
                module_name: "ParentLib",
                source_bytes: b"theorem parent_lemma : True := trivial\n",
                olean_bytes: b"PARENT_OLEAN",
                export_bytes: b"{}\n",
                const_names: vec!["ParentLib.parent_lemma".into()],
                deps: Vec::new(),
                library_size: 400,
            },
            vec![bid1, bid2],
            &mdl_parent,
            six_kernels.clone(),
            kid,
            false,
            None,
        )
        .unwrap();
    let existing_stdlib = cas.verify_verified_stdlib(kid).unwrap().unwrap();

    // 2a. Reusing bid1 from `existing.manifest.spec_behavior_ids` without baseline
    //     `stdlib_digest == Some(existing.receipt_id)` MUST be rejected!
    assert!(
        validate_append_baseline_reuse(&existing_stdlib, "s1", bid1, None)
            .unwrap_err()
            .contains("stdlib_digest")
    );
    assert!(
        validate_append_baseline_reuse(&existing_stdlib, "s1", bid1, Some(sha256(b"older")))
            .unwrap_err()
            .contains("stdlib_digest")
    );
    assert!(
        validate_append_baseline_reuse(&existing_stdlib, "s1", bid1, Some(parent_rcpt_id))
            .is_ok()
    );

    // 2b. Free-riding on `ParentLib` (size 400) by new specs whose baselines had
    //     `stdlib_digest == None`: charging `ParentLib` pushes after_total (200 + 400 = 600)
    //     >= before_total (500) -> REJECTED!
    let parent_ref_export = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ParentLib\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"parent_lemma\"}}\n",
        "{\"const\":{\"levels\":[],\"name\":2}}\n",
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
        &[(None, parent_ref_export.clone()), (None, parent_ref_export.clone())],
        &mut mdl_freeride,
    )
    .expect_err("free-riding on ParentLib must be rejected when charged size breaks MDL");
    assert!(err_free.contains("ParentLib(400)"), "got: {err_free}");

    // 2c. When strict compression STILL holds after charging `ParentLib` ONCE (not twice!),
    //     after_total increases by 400 (once) and succeeds!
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
        &[(None, parent_ref_export.clone()), (None, parent_ref_export.clone())],
        &mut mdl_still_compresses,
    )
    .expect("charging ParentLib once should still compress 900 -> 600");
    assert_eq!(charged, vec![("ParentLib".to_string(), 400)]);
    assert_eq!(mdl_still_compresses.after_total, 600);
    assert_eq!(mdl_still_compresses.saved_units, 300);

    // 2d. When baseline ALREADY recorded `parent_rcpt_id`, ParentLib is NOT double-charged!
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
            (Some(parent_rcpt_id), parent_ref_export.clone()),
            (Some(parent_rcpt_id), parent_ref_export),
        ],
        &mut mdl_already_paid,
    )
    .expect("parent already recorded in baseline stdlib_digest must not be double-charged");
    assert!(charged_none.is_empty());
    assert_eq!(mdl_already_paid.after_total, 200);

    // 3. HIGH #5: `--composition-style` consistency & `Modular` relocatable symbol verification!
    let comp_path = repo.join("comp_style.wrela");
    fs::write(
        &comp_path,
        "machine cs_a {\n  state durable x : U64 = 0\n  on ping(v : U64) -> Result<U64, Reject> {\n    next x = v\n    reply ok(x)\n  }\n}\ncompose comp_style {\n  use a : cs_a\n  expose on ping(v : U64) -> a.ping(v)\n  budget steps <= 128\n}\n",
    )
    .unwrap();
    let (_, comp_checked) = load_and_check_spec(&comp_path, &repo).unwrap();

    // Pure & Machine allow ONLY Standalone; Compose defaults to Fused and rejects Standalone.
    assert_eq!(
        resolve_composition_style(&rl_checked.lowered, None).unwrap(),
        CompositionStyle::Standalone
    );
    assert!(resolve_composition_style(&rl_checked.lowered, Some(CompositionStyle::Modular)).is_err());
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

    // `verify_modular_composition_export` rejects exports without relocatable symbols and accepts valid ones!
    let plain_export = b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Wrela\"}}\n";
    assert!(
        verify_modular_composition_export(plain_export)
            .unwrap_err()
            .contains("RelocatableContract")
    );
    for sym in ["RelocatableContract", "relocatable_call_lemma", "relocatable_call_lemma_getReg"] {
        let modular_export = format!(
            "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Wrela\"}}}}\n\
                 {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"Constitution\"}}}}\n\
                 {{\"in\":3,\"str\":{{\"pre\":2,\"str\":\"{sym}\"}}}}\n\
                 {{\"const\":{{\"levels\":[],\"name\":3}}}}\n"
        );
        verify_modular_composition_export(modular_export.as_bytes())
            .unwrap_or_else(|e| panic!("symbol {sym} must satisfy modular verification: {e}"));
    }

    // End-to-end CLI check on Compose spec with a K1 checker returning 0:
    //   - rejects `--composition-style standalone`
    //   - defaults to `Fused` when omitted
    //   - accepts `--composition-style modular`
    let k1_ok_words = [0x0000_0513u32, 0x0000_8067u32]; // addi a0, x0, 0; ret
    let k1_ok_bytes = encode_program_bytes(&k1_ok_words);
    let k1_ok_dig = sha256(&k1_ok_bytes);
    let k1_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 2,
            kind: ReceiptKind::CheckerAdmission,
            behavior_id: None,
            deploy_id: None,
            kernel_id: kid,
            checker_mode: "root".to_string(),
            sandboxed: true,
            spec_digest: None,
            bin_digest: k1_ok_dig,
            challenge_export_digest: None,
            proof_export_digest: None,
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: CostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 1,
            representative_cost: CostVec { alu: 2, mem: 0, branch: 1, mul_div: 0 },
            code_bytes: k1_ok_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&k1_ok_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels,
        },
        ReceiptTelemetry::now(1),
    );
    cas.admit_verified_checker(&k1_rcpt, &[k1_ok_bytes.as_slice()])
        .unwrap();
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
    assert!(err_comp_standalone.contains("standalone"), "got: {err_comp_standalone}");

    // Omitting `--composition-style` on compose spec defaults to `Fused`!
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
        .resolve_verified_app_binary(comp_checked.behavior_id, None, kid)
        .unwrap();
    assert_eq!(resolved_comp.receipt.body.composition_style, CompositionStyle::Fused);

    // Explicit `--composition-style modular` on compose spec succeeds and records Modular niche!
    run_cli_args(&[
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
    .expect("compose spec with --composition-style modular must admit cleanly");
    let (_, comp_arch) = cas.read_archive(comp_checked.behavior_id).unwrap().unwrap();
    assert_eq!(
        comp_arch.cells.len(),
        2,
        "Fused and Modular compose admissions must occupy distinct MAP-Elites cells"
    );

    let _ = fs::remove_dir_all(&repo);
}
