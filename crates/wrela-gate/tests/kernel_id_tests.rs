use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_gate::kernel_id::*;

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
        ("lean/core/WrelaCore.lean", "import WrelaCore.Constitution.Bridge\n"),
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"crates/wrela-spec\", \"crates/wrela-gate\", \"crates/wrela-serve\", \"crates/wrela-dst\", \"crates/wrela-obs\", \"crates/wrela-cli\"]\n",
        ),
        ("Cargo.lock", "version = 4\n"),
        (".cargo/config.toml", "[build]\n"),
        ("crates/wrela-spec/Cargo.toml", "[package]\nname = \"wrela-spec\"\n"),
        ("crates/wrela-gate/Cargo.toml", "[package]\nname = \"wrela-gate\"\n"),
        ("crates/wrela-serve/Cargo.toml", "[package]\nname = \"wrela-serve\"\n"),
        ("crates/wrela-dst/Cargo.toml", "[package]\nname = \"wrela-dst\"\n"),
        ("crates/wrela-obs/Cargo.toml", "[package]\nname = \"wrela-obs\"\n"),
        ("crates/wrela-cli/Cargo.toml", "[package]\nname = \"wrela-cli\"\n"),
        ("wrela/GRAMMAR.md", "# grammar v1\n"),
        ("docs/V3_V4_GRAMMAR_SPEC.md", "# v3 v4 grammar\n"),
        ("wrela/defaults.wrela", "defaults wrela_v1 {}\n"),
        ("lean/core/WrelaCore/Isa/Rv64.lean", "-- rv64 isa\n"),
        ("lean/core/WrelaCore/Semantics.lean", "-- semantics\n"),
        ("lean/core/WrelaCore/Constitution/Defaults.lean", "-- defaults\n"),
        ("lean/core/WrelaCore/Constitution/Bridge.lean", "-- bridge\n"),
        ("lean/targets/WrelaTargets/Isa/Quantum.lean", "-- quantum target\n"),
        ("crates/wrela-spec/src/lib.rs", "pub fn spec() {}\n"),
        ("crates/wrela-spec/src/checker/mod.rs", "pub struct Chk;\n"),
        ("crates/wrela-spec/src/checker/validate.rs", "pub fn val() {}\n"),
        ("crates/wrela-spec/src/checker/lower.rs", "pub fn low() {}\n"),
        ("crates/wrela-spec/tests/spec_tests.rs", "#[test] fn t() {}\n"),
        ("crates/wrela-gate/src/lib.rs", "pub mod cas;\n"),
        ("crates/wrela-gate/src/json.rs", "pub struct J;\n"),
        ("crates/wrela-gate/src/kernel_id.rs", "pub struct K;\n"),
        ("crates/wrela-gate/src/cas/mod.rs", "pub struct C;\n"),
        ("crates/wrela-gate/src/cas/records.rs", "pub struct R;\n"),
        ("crates/wrela-gate/src/elf.rs", "pub struct E;\n"),
        ("crates/wrela-gate/src/scratch.rs", "pub struct Sc;\n"),
        ("crates/wrela-gate/src/zstd_codec.rs", "pub struct Z;\n"),
        ("crates/wrela-gate/src/comparator/mod.rs", "pub struct B;\n"),
        ("crates/wrela-gate/src/comparator/inspect.rs", "pub fn ins() {}\n"),
        ("crates/wrela-gate/src/tcb_policy.rs", "pub fn tcb_pol() {}\n"),
        ("crates/wrela-gate/src/policy.rs", "pub fn policy_v1() {}\n"),
        ("crates/wrela-gate/src/procgen.rs", "pub fn procgen_v1() {}\n"),
        ("crates/wrela-gate/tests/cas_tests.rs", "#[test] fn ct() {}\n"),
        ("crates/wrela-serve/src/lib.rs", "pub struct S;\n"),
        ("crates/wrela-serve/tests/serve_tests.rs", "#[test] fn st() {}\n"),
        ("crates/wrela-dst/src/lib.rs", "pub fn dst_v1() {}\n"),
        ("crates/wrela-dst/tests/dst_tests.rs", "#[test] fn dt() {}\n"),
        ("crates/wrela-obs/src/lib.rs", "pub fn obs_v1() {}\n"),
        ("crates/wrela-obs/tests/obs_tests.rs", "#[test] fn ot() {}\n"),
        ("crates/wrela-cli/src/main.rs", "fn main() {}\n"),
        ("crates/wrela-cli/src/lib.rs", "pub fn run_cli() {}\n"),
        ("crates/wrela-cli/src/cli.rs", "pub struct Cli;\n"),
        ("crates/wrela-cli/src/cmd_intent.rs", "pub fn intent_v1() {}\n"),
        ("crates/wrela-cli/src/compiler_exec.rs", "pub fn ce() {}\n"),
        ("crates/wrela-cli/src/cmd_distill.rs", "pub fn dist() {}\n"),
        ("crates/wrela-cli/tests/cli_tests.rs", "#[test] fn clit() {}\n"),
    ];
    for (rel, content) in files {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, content).unwrap();
    }
    dir
}

#[test]
fn deterministic_and_invariant_to_non_tcb_crates_and_policy_but_sensitive_to_tcb() {
    assert_eq!(KERNEL_ID_DOMAIN, "wrela.kernel_id.v3");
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
        !id1
            .files
            .iter()
            .any(|f| f.rel_path == EXCLUDED_CLI_INTENT_PATH),
        "crates/wrela-cli/src/cmd_intent.rs must be excluded from TCB file list"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with("crates/wrela-dst/src/")),
        "crates/wrela-dst/src/** must be excluded from TCB file list"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with("crates/wrela-obs/src/")),
        "crates/wrela-obs/src/** must be excluded from TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-dst/Cargo.toml"),
        "crates/wrela-dst/Cargo.toml MUST be included in TCB file list (workspace dependency gate)"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-obs/Cargo.toml"),
        "crates/wrela-obs/Cargo.toml MUST be included in TCB file list (workspace dependency gate)"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == ".cargo/config.toml"),
        ".cargo/config.toml MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "docs/V3_V4_GRAMMAR_SPEC.md"),
        "docs/V3_V4_GRAMMAR_SPEC.md MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/tcb_policy.rs"),
        "crates/wrela-gate/src/tcb_policy.rs MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-serve/src/lib.rs"),
        "wrela-serve/src/lib.rs MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-cli/src/cli.rs"),
        "wrela-cli/src/cli.rs MUST be included in TCB file list"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/comparator/mod.rs")
    );
    assert!(id1.files.iter().any(|f| f.rel_path == "lean-toolchain"));
    assert!(id1.files.iter().any(|f| f.rel_path == "Cargo.toml"));

    // Editing policy.rs, procgen.rs, wrela-dst, and wrela-obs MUST NOT change kernel_id.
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
        repo.join(EXCLUDED_CLI_INTENT_PATH),
        "pub fn intent_v2_rewritten() { let _ = 77; }\n",
    )
    .unwrap();
    fs::write(
        repo.join("crates/wrela-dst/src/lib.rs"),
        "pub fn dst_v2_rewritten() { let _ = 123; }\n",
    )
    .unwrap();
    fs::write(
        repo.join("crates/wrela-obs/src/lib.rs"),
        "pub fn obs_v2_rewritten() { let _ = 456; }\n",
    )
    .unwrap();
    let id_after_non_tcb = compute_kernel_identity(&repo).unwrap();
    assert_eq!(
        id1.kernel_id, id_after_non_tcb.kernel_id,
        "editing policy.rs, procgen.rs, wrela-dst/src, or wrela-obs/src must not alter kernel_id"
    );

    // Editing crates/wrela-obs/Cargo.toml, crates/wrela-dst/Cargo.toml, .cargo/config.toml,
    // docs/V3_V4_GRAMMAR_SPEC.md, or tcb_policy.rs MUST change kernel_id!
    for (tcb_rel, orig, modified) in [
        (
            "crates/wrela-obs/Cargo.toml",
            "[package]\nname = \"wrela-obs\"\n",
            "[package]\nname = \"wrela-obs\"\n# modified\n",
        ),
        (
            "crates/wrela-dst/Cargo.toml",
            "[package]\nname = \"wrela-dst\"\n",
            "[package]\nname = \"wrela-dst\"\n# modified\n",
        ),
        (".cargo/config.toml", "[build]\n", "[build]\njobs = 4\n"),
        (
            "docs/V3_V4_GRAMMAR_SPEC.md",
            "# v3 v4 grammar\n",
            "# v3 v4 grammar changed\n",
        ),
        (
            "crates/wrela-gate/src/tcb_policy.rs",
            "pub fn tcb_pol() {}\n",
            "pub fn tcb_pol() { let _ = 1; }\n",
        ),
    ] {
        fs::write(repo.join(tcb_rel), modified).unwrap();
        let mutated = compute_kernel_identity(&repo).unwrap();
        assert_ne!(
            id1.kernel_id, mutated.kernel_id,
            "editing {tcb_rel} MUST alter kernel_id"
        );
        fs::write(repo.join(tcb_rel), orig).unwrap();
    }

    // Editing wrela-serve/src/lib.rs MUST change kernel_id (audited host runtime).
    fs::write(
        repo.join("crates/wrela-serve/src/lib.rs"),
        "pub struct S2;\n",
    )
    .unwrap();
    let id_after_serve = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id1.kernel_id, id_after_serve.kernel_id,
        "editing wrela-serve/src/lib.rs must alter kernel_id"
    );
    fs::write(
        repo.join("crates/wrela-serve/src/lib.rs"),
        "pub struct S;\n",
    )
    .unwrap();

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
        "[workspace]\n# modified\nmembers = [\"crates/wrela-spec\"]\n",
    )
    .unwrap();
    let id_after_cargo = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_toolchain.kernel_id, id_after_cargo.kernel_id,
        "editing Cargo.toml must alter kernel_id"
    );

    // Editing lean/core/WrelaCore/Isa/Rv64.lean MUST change kernel_id.
    fs::write(
        repo.join("lean/core/WrelaCore/Isa/Rv64.lean"),
        "-- rv64 isa modified\n",
    )
    .unwrap();
    let id_after_rv64 = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_cargo.kernel_id, id_after_rv64.kernel_id,
        "editing lean/core/WrelaCore/Isa/Rv64.lean must alter kernel_id"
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

    // Adding/editing lean/ci/WrelaCI/DiffRunner.lean MUST NOT alter kernel_id.
    let diff_runner_path = repo.join(EXCLUDED_DIFF_RUNNER_PATH);
    fs::create_dir_all(diff_runner_path.parent().unwrap()).unwrap();
    fs::write(&diff_runner_path, "-- offline diff runner\n").unwrap();
    let id_after_diff_runner = compute_kernel_identity(&repo).unwrap();
    assert_eq!(
        id_after_comp.kernel_id, id_after_diff_runner.kernel_id,
        "adding or editing lean/ci/WrelaCI/DiffRunner.lean must not alter kernel_id"
    );

    // Adding a new Lean module under lean/core/WrelaCore/ MUST automatically alter kernel_id!
    fs::write(
        repo.join("lean/core/WrelaCore/Extra.lean"),
        "-- new TCB module\n",
    )
    .unwrap();
    let id_after_extra = compute_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_comp.kernel_id, id_after_extra.kernel_id,
        "adding lean/core/WrelaCore/Extra.lean must automatically alter kernel_id"
    );
    assert!(
        id_after_extra
            .files
            .iter()
            .any(|f| f.rel_path == "lean/core/WrelaCore/Extra.lean"),
        "lean/core/WrelaCore/Extra.lean must be picked up dynamically"
    );

    // Deleting a required fixed TCB file MUST fail closed.
    fs::remove_file(repo.join("lean/core/WrelaCore.lean")).unwrap();
    let err = compute_kernel_identity(&repo).expect_err("missing TCB file must fail");
    assert!(matches!(err, KernelIdError::MissingTcbFile { .. }));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn test_files_across_all_six_crates_excluded_but_audited_tcb_files_sensitive() {
    let repo = make_fake_tcb_repo();

    let baseline = compute_kernel_identity(&repo).expect("baseline kernel_id");
    assert!(
        baseline
            .files
            .iter()
            .all(|f| !f.rel_path.contains("/tests/")),
        "no tests/ file may appear in TCB manifest"
    );
    assert!(is_excluded_non_tcb_path("crates/wrela-dst/src/lib.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-obs/src/lib.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-gate/tests/cas_tests.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-cli/tests/cli_tests.rs"));
    assert!(!is_excluded_non_tcb_path("crates/wrela-cli/src/cli.rs"));
    assert!(!is_excluded_non_tcb_path("crates/wrela-serve/src/lib.rs"));

    // 1. Modifying test files in ALL 6 crates MUST NOT change kernel_identity_digest().
    for test_rel in [
        "crates/wrela-spec/tests/spec_tests.rs",
        "crates/wrela-gate/tests/cas_tests.rs",
        "crates/wrela-serve/tests/serve_tests.rs",
        "crates/wrela-dst/tests/dst_tests.rs",
        "crates/wrela-obs/tests/obs_tests.rs",
        "crates/wrela-cli/tests/cli_tests.rs",
    ] {
        fs::write(repo.join(test_rel), "#[test] fn rewritten() { assert_eq!(2 + 2, 4); }\n")
            .unwrap();
    }
    let after_tests = kernel_identity_digest(&repo).expect("kernel_id after test edits");
    assert_eq!(
        baseline.kernel_id, after_tests,
        "modifying test files in any crate must NEVER change kernel_identity_digest()"
    );

    // 2. Modifying ANY audited TCB file MUST still change kernel_identity_digest().
    for rel_path in [
        "crates/wrela-serve/Cargo.toml",
        "crates/wrela-serve/src/lib.rs",
        "crates/wrela-cli/Cargo.toml",
        "crates/wrela-cli/src/main.rs",
        "crates/wrela-cli/src/lib.rs",
        "crates/wrela-cli/src/cli.rs",
        "crates/wrela-cli/src/compiler_exec.rs",
        "crates/wrela-cli/src/cmd_distill.rs",
        "crates/wrela-gate/src/lib.rs",
        "crates/wrela-gate/src/scratch.rs",
        "crates/wrela-gate/src/zstd_codec.rs",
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
        "lean/core/WrelaCore/Constitution/Bridge.lean",
        "lean/core/WrelaCore/Constitution/Defaults.lean",
        "lean/core/WrelaCore/Constitution/ExtendedSpec.lean",
        "lean/core/WrelaCore/Isa/Rv64.lean",
        "lean/core/WrelaCore/Semantics.lean",
        "lean/targets/WrelaTargets/Domains/PhysicsBridge.lean",
        "lean/targets/WrelaTargets/Domains/PopulationCrn.lean",
        "lean/targets/WrelaTargets/Isa/Rv64WeakMem.lean",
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
        "crates/wrela-gate/src/lib.rs",
        "crates/wrela-gate/src/cas/mod.rs",
        "crates/wrela-gate/src/cas/records.rs",
        "crates/wrela-gate/src/comparator/mod.rs",
        "crates/wrela-gate/src/comparator/inspect.rs",
        "crates/wrela-gate/src/elf.rs",
        "crates/wrela-gate/src/json.rs",
        "crates/wrela-gate/src/kernel_id.rs",
        "crates/wrela-gate/src/scratch.rs",
        "crates/wrela-gate/src/zstd_codec.rs",
        "crates/wrela-serve/src/lib.rs",
        "crates/wrela-cli/src/main.rs",
        "crates/wrela-cli/src/lib.rs",
        "crates/wrela-cli/src/cli.rs",
        "crates/wrela-cli/src/compiler_exec.rs",
        "crates/wrela-cli/src/cmd_distill.rs",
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
