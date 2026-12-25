use super::*;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn make_fake_tcb_repo() -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_kernel_id_test_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    let files = [
        ("lean-toolchain", "leanprover/lean4:v4.37.1\n"),
        ("lakefile.toml", "name = \"wrela\"\n"),
        ("lake-manifest.json", "{\"version\": \"1.1.0\"}\n"),
        ("Wrela.lean", "import Wrela.Constitution.Bridge\n"),
        ("Cargo.toml", "[workspace]\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\"]\n"),
        ("Cargo.lock", "version = 4\n"),
        ("crates/wrela-spec/Cargo.toml", "[package]\nname = \"wrela-spec\"\n"),
        ("crates/wrela-gate/Cargo.toml", "[package]\nname = \"wrela-gate\"\n"),
        ("wrela/GRAMMAR.md", "# grammar v1\n"),
        ("wrela/defaults.wrela", "defaults wrela_v1 {}\n"),
        ("Wrela/Isa/Rv64.lean", "-- rv64 isa\n"),
        ("Wrela/Semantics.lean", "-- semantics\n"),
        ("Wrela/Constitution/Defaults.lean", "-- defaults\n"),
        ("Wrela/Constitution/Bridge.lean", "-- bridge\n"),
        ("crates/wrela-spec/src/lib.rs", "pub fn spec() {}\n"),
        ("crates/wrela-spec/src/checker/mod.rs", "pub struct Chk;\n"),
        ("crates/wrela-spec/src/checker/validate.rs", "pub fn val() {}\n"),
        ("crates/wrela-spec/src/checker/lower.rs", "pub fn low() {}\n"),
        ("crates/wrela-spec/tests/spec_tests.rs", "#[test] fn t() {}\n"),
        ("crates/wrela-gate/src/main.rs", "fn main() {}\n"),
        ("crates/wrela-gate/src/cli.rs", "pub struct Cli;\n"),
        ("crates/wrela-gate/src/compiler_exec.rs", "pub fn ce() {}\n"),
        ("crates/wrela-gate/src/cmd_distill.rs", "pub fn dist() {}\n"),
        ("crates/wrela-gate/src/json.rs", "pub struct J;\n"),
        ("crates/wrela-gate/src/kernel_id.rs", "pub struct K;\n"),
        ("crates/wrela-gate/src/cas/mod.rs", "pub struct C;\n"),
        ("crates/wrela-gate/src/cas/records.rs", "pub struct R;\n"),
        ("crates/wrela-gate/src/elf.rs", "pub struct E;\n"),
        ("crates/wrela-gate/src/comparator/mod.rs", "pub struct B;\n"),
        ("crates/wrela-gate/src/comparator/inspect.rs", "pub fn ins() {}\n"),
        ("crates/wrela-gate/src/serve.rs", "pub struct S;\n"),
        ("crates/wrela-gate/src/dst.rs", "pub fn dst_v1() {}\n"),
        ("crates/wrela-gate/src/policy.rs", "pub fn policy_v1() {}\n"),
        ("crates/wrela-gate/src/procgen.rs", "pub fn procgen_v1() {}\n"),
        ("crates/wrela-gate/src/tests/cas_tests.rs", "#[test] fn ct() {}\n"),
        ("crates/wrela-gate/src/tests/main_tests.rs", "#[test] fn mt() {}\n"),
    ];
    for (rel, content) in files {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, content).unwrap();
    }
    dir
}

#[test]
fn deterministic_and_invariant_to_policy_but_sensitive_to_tcb() {
    let repo = make_fake_tcb_repo();

    let id1 = compute_kernel_identity(&repo).expect("initial kernel_id");
    let id2 = compute_kernel_identity(&repo).expect("repeat kernel_id");
    assert_eq!(id1.kernel_id, id2.kernel_id);
    assert!(
        !id1.files.iter().any(|f| f.rel_path == EXCLUDED_POLICY_PATH),
        "policy.rs must be excluded from TCB file list"
    );
    assert!(
        !id1.files.iter().any(|f| f.rel_path == EXCLUDED_PROCGEN_PATH),
        "procgen.rs must be excluded from TCB file list"
    );
    assert!(
        !id1.files.iter().any(|f| f.rel_path == EXCLUDED_DST_PATH),
        "dst.rs must be excluded from TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/serve.rs"),
        "serve.rs MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/cli.rs"),
        "cli.rs MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/comparator/mod.rs")
    );
    assert!(id1.files.iter().any(|f| f.rel_path == "lean-toolchain"));
    assert!(id1.files.iter().any(|f| f.rel_path == "Cargo.toml"));

    // Editing policy.rs, procgen.rs, and dst.rs MUST NOT change kernel_id.
    fs::write(
        repo.join(EXCLUDED_POLICY_PATH),
        "pub fn policy_v2_completely_rewritten() { let _ = 42; }\n",
    )
    .unwrap();
    fs::write(
        repo.join(EXCLUDED_PROCGEN_PATH),
        "pub fn procgen_v2_rewritten() { let _ = 99; }\n",
    )
    .unwrap();
    fs::write(
        repo.join(EXCLUDED_DST_PATH),
        "pub fn dst_v2_rewritten() { let _ = 123; }\n",
    )
    .unwrap();
    let id_after_non_tcb = compute_kernel_identity(&repo).unwrap();
    assert_eq!(
        id1.kernel_id, id_after_non_tcb.kernel_id,
        "editing policy.rs, procgen.rs, or dst.rs must not alter kernel_id"
    );

    // Editing serve.rs MUST change kernel_id (audited host runtime).
    fs::write(
        repo.join("crates/wrela-gate/src/serve.rs"),
        "pub struct S2;\n",
    )
    .unwrap();
    let id_after_serve = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id1.kernel_id, id_after_serve.kernel_id,
        "editing serve.rs must alter kernel_id"
    );
    fs::write(repo.join("crates/wrela-gate/src/serve.rs"), "pub struct S;\n").unwrap();

    // Editing lean-toolchain MUST change kernel_id.
    fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.99.0\n").unwrap();
    let id_after_toolchain = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id1.kernel_id, id_after_toolchain.kernel_id,
        "editing lean-toolchain must alter kernel_id"
    );

    // Editing Cargo.toml MUST change kernel_id.
    fs::write(
        repo.join("Cargo.toml"),
        "[workspace]\n# modified\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\"]\n",
    )
    .unwrap();
    let id_after_cargo = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_toolchain.kernel_id, id_after_cargo.kernel_id,
        "editing Cargo.toml must alter kernel_id"
    );

    // Editing Wrela/Isa/Rv64.lean MUST change kernel_id.
    fs::write(repo.join("Wrela/Isa/Rv64.lean"), "-- rv64 isa modified\n").unwrap();
    let id_after_rv64 = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_cargo.kernel_id, id_after_rv64.kernel_id,
        "editing Wrela/Isa/Rv64.lean must alter kernel_id"
    );

    // Editing comparator/mod.rs MUST change kernel_id.
    fs::write(
        repo.join("crates/wrela-gate/src/comparator/mod.rs"),
        "pub struct B2;\n",
    )
    .unwrap();
    let id_after_comp = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_rv64.kernel_id, id_after_comp.kernel_id,
        "editing comparator/mod.rs must alter kernel_id"
    );

    // Adding/editing Wrela/Isa/DiffRunner.lean MUST NOT alter kernel_id.
    fs::write(
        repo.join(EXCLUDED_DIFF_RUNNER_PATH),
        "-- offline diff runner\n",
    )
    .unwrap();
    let id_after_diff_runner = compute_kernel_identity(&repo).unwrap();
    assert_eq!(
        id_after_comp.kernel_id, id_after_diff_runner.kernel_id,
        "adding or editing Wrela/Isa/DiffRunner.lean must not alter kernel_id"
    );
    assert!(
        !id_after_diff_runner
            .files
            .iter()
            .any(|f| f.rel_path == EXCLUDED_DIFF_RUNNER_PATH),
        "Wrela/Isa/DiffRunner.lean must be excluded from TCB file list"
    );

    // Adding a new Lean module under Wrela/ MUST automatically alter kernel_id!
    fs::write(repo.join("Wrela/Extra.lean"), "-- new TCB module\n").unwrap();
    let id_after_extra = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_comp.kernel_id, id_after_extra.kernel_id,
        "adding Wrela/Extra.lean must automatically alter kernel_id"
    );
    assert!(
        id_after_extra
            .files
            .iter()
            .any(|f| f.rel_path == "Wrela/Extra.lean"),
        "Wrela/Extra.lean must be picked up dynamically"
    );

    // Deleting a required fixed TCB file MUST fail closed.
    fs::remove_file(repo.join("Wrela.lean")).unwrap();
    let err = compute_kernel_identity(&repo).expect_err("missing TCB file must fail");
    assert!(matches!(err, KernelIdError::MissingTcbFile { .. }));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn unit_and_integration_test_files_excluded_but_audited_tcb_files_sensitive() {
    let repo = make_fake_tcb_repo();

    let baseline = compute_kernel_identity(&repo).expect("baseline kernel_id");
    assert!(
        baseline
            .files
            .iter()
            .all(|f| !f.rel_path.contains("/tests/")),
        "no tests/ file may appear in TCB manifest"
    );
    assert!(is_excluded_non_tcb_path(
        "crates/wrela-gate/src/tests/cas_tests.rs"
    ));
    assert!(is_excluded_non_tcb_path(
        "crates/wrela-spec/src/tests/checker_tests.rs"
    ));
    assert!(!is_excluded_non_tcb_path("crates/wrela-gate/src/cli.rs"));
    assert!(!is_excluded_non_tcb_path("crates/wrela-gate/src/serve.rs"));

    // 1. Modifying existing test files and adding new test files under
    //    `crates/wrela-gate/src/tests/`, `crates/wrela-spec/tests/`, and
    //    `crates/wrela-spec/src/tests/` MUST NOT change kernel_identity_digest().
    fs::write(
        repo.join("crates/wrela-gate/src/tests/cas_tests.rs"),
        "#[test] fn rewritten_cas_test() { assert_eq!(2 + 2, 4); }\n",
    )
    .unwrap();
    let nested_gate_test = repo.join("crates/wrela-gate/src/tests/sub/extra_tests.rs");
    fs::create_dir_all(nested_gate_test.parent().unwrap()).unwrap();
    fs::write(&nested_gate_test, "#[test] fn extra() {}\n").unwrap();

    fs::write(
        repo.join("crates/wrela-spec/tests/spec_tests.rs"),
        "#[test] fn rewritten_integration_test() { assert!(true); }\n",
    )
    .unwrap();
    let spec_src_test = repo.join("crates/wrela-spec/src/tests/unit_tests.rs");
    fs::create_dir_all(spec_src_test.parent().unwrap()).unwrap();
    fs::write(&spec_src_test, "#[test] fn unit() {}\n").unwrap();

    let after_tests = kernel_identity_digest(&repo).expect("kernel_id after test edits");
    assert_eq!(
        baseline.kernel_id, after_tests,
        "modifying or adding files under crates/wrela-gate/src/tests/, crates/wrela-spec/tests/, or crates/wrela-spec/src/tests/ must NEVER change kernel_identity_digest()"
    );

    // 2. Modifying ANY audited TCB file MUST still change kernel_identity_digest().
    for rel_path in [
        "crates/wrela-gate/src/serve.rs",
        "crates/wrela-gate/src/cli.rs",
        "crates/wrela-gate/src/compiler_exec.rs",
        "crates/wrela-gate/src/cmd_distill.rs",
        "crates/wrela-gate/src/cas/mod.rs",
        "crates/wrela-gate/src/cas/records.rs",
        "crates/wrela-gate/src/comparator/mod.rs",
        "crates/wrela-gate/src/comparator/inspect.rs",
        "crates/wrela-gate/src/elf.rs",
        "crates/wrela-spec/src/checker/mod.rs",
        "crates/wrela-spec/src/checker/validate.rs",
        "crates/wrela-spec/src/checker/lower.rs",
    ] {
        let full = repo.join(rel_path);
        let orig = fs::read(&full).unwrap();
        let mut mutated = orig.clone();
        mutated.extend_from_slice(b"// tcb mutation\n");
        fs::write(&full, &mutated).unwrap();
        let mutated_id = kernel_identity_digest(&repo).expect("mutated kernel_id");
        assert_ne!(
            baseline.kernel_id, mutated_id,
            "modifying audited TCB file '{rel_path}' MUST alter kernel_identity_digest()"
        );
        fs::write(&full, &orig).unwrap();
        assert_eq!(
            baseline.kernel_id,
            kernel_identity_digest(&repo).unwrap(),
            "restoring '{rel_path}' must restore exact baseline kernel_identity_digest()"
        );
    }

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn real_repo_computes_kernel_identity_cleanly() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let id = compute_kernel_identity(repo_root).expect("real repo TCB must be complete");
    for &fixed in FIXED_TCB_FILES {
        assert!(
            id.files.iter().any(|f| f.rel_path == fixed),
            "missing fixed TCB file {fixed}"
        );
    }
    for lean_tcb in [
        "Wrela/Constitution/Bridge.lean",
        "Wrela/Constitution/Defaults.lean",
        "Wrela/Isa/Rv64.lean",
        "Wrela/Semantics.lean",
    ] {
        assert!(
            id.files.iter().any(|f| f.rel_path == lean_tcb),
            "missing dynamically walked Lean TCB file {lean_tcb}"
        );
    }
    for rust_tcb in [
        "crates/wrela-spec/src/lib.rs",
        "crates/wrela-spec/src/checker/mod.rs",
        "crates/wrela-spec/src/checker/validate.rs",
        "crates/wrela-spec/src/checker/lower.rs",
        "crates/wrela-gate/src/main.rs",
        "crates/wrela-gate/src/cli.rs",
        "crates/wrela-gate/src/compiler_exec.rs",
        "crates/wrela-gate/src/cmd_distill.rs",
        "crates/wrela-gate/src/cas/mod.rs",
        "crates/wrela-gate/src/cas/records.rs",
        "crates/wrela-gate/src/comparator/mod.rs",
        "crates/wrela-gate/src/comparator/inspect.rs",
        "crates/wrela-gate/src/elf.rs",
        "crates/wrela-gate/src/json.rs",
        "crates/wrela-gate/src/kernel_id.rs",
        "crates/wrela-gate/src/serve.rs",
    ] {
        assert!(
            id.files.iter().any(|f| f.rel_path == rust_tcb),
            "missing audited Rust TCB file {rust_tcb}"
        );
    }
    for &excluded in EXCLUDED_NON_TCB_PATHS {
        assert!(
            !id.files.iter().any(|f| f.rel_path == excluded),
            "non-TCB file {excluded} must be excluded"
        );
    }
    for f in &id.files {
        assert!(
            !is_excluded_non_tcb_path(&f.rel_path) && !f.rel_path.contains("/tests/"),
            "test or excluded path '{}' leaked into real repo TCB manifest",
            f.rel_path
        );
    }
}
