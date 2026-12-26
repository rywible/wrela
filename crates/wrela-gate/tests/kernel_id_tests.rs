use std::fs;
use std::os::unix::fs::symlink;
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
        ("lean/targets/WrelaTargets/Domains/SecHw.lean", "-- sechW target\n"),
        ("lean/targets/WrelaTargets/Domains/Physics.lean", "-- physics target\n"),
        (
            "lean/targets/WrelaTargets/Domains/PhysicsBridge.lean",
            "import WrelaTargets.Domains.Physics\n-- physics bridge\n",
        ),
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
        ("crates/wrela-gate/src/intent.rs", "pub fn intent_v1() {}\n"),
        ("crates/wrela-gate/tests/cas_tests.rs", "#[test] fn ct() {}\n"),
        ("crates/wrela-serve/src/lib.rs", "pub struct S;\n"),
        ("crates/wrela-serve/src/telemetry.rs", "pub struct Tel;\n"),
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
fn deterministic_and_invariant_to_non_tcb_targets_serve_and_policy_but_sensitive_to_core() {
    assert_eq!(KERNEL_ID_DOMAIN, "wrela.kernel_id.v4");
    assert_eq!(TARGET_CONE_DOMAIN, "wrela.target_cone.v1");
    assert_eq!(RUNTIME_ID_DOMAIN, "wrela.runtime_id.v1");
    let repo = make_fake_tcb_repo();

    let id1 = compute_core_kernel_identity(&repo).expect("initial core_kernel_id");
    let id2 = compute_core_kernel_identity(&repo).expect("repeat core_kernel_id");
    assert_eq!(id1.core_kernel_id, id2.core_kernel_id);
    assert!(
        !id1.files.iter().any(|f| f.rel_path == EXCLUDED_POLICY_PATH),
        "policy.rs must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        !id1.files.iter().any(|f| f.rel_path == EXCLUDED_PROCGEN_PATH),
        "procgen.rs must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        !id1.files.iter().any(|f| f.rel_path == EXCLUDED_INTENT_PATH),
        "intent.rs must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        !id1
            .files
            .iter()
            .any(|f| f.rel_path == EXCLUDED_CLI_INTENT_PATH),
        "crates/wrela-cli/src/cmd_intent.rs must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with(EXCLUDED_SERVE_CRATE_PREFIX)),
        "crates/wrela-serve/src/** must be excluded from Tier 0A CoreKernelId (hashed into RuntimeId)"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with(EXCLUDED_LEAN_TARGETS_PREFIX)),
        "lean/targets/** must be excluded from Tier 0A CoreKernelId (cone-hashed into TargetConeId)"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with(EXCLUDED_LEAN_CI_PREFIX)),
        "lean/ci/** must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with("crates/wrela-dst/src/")),
        "crates/wrela-dst/src/** must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        !id1.files
            .iter()
            .any(|f| f.rel_path.starts_with("crates/wrela-obs/src/")),
        "crates/wrela-obs/src/** must be excluded from Tier 0A CoreKernelId"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-dst/Cargo.toml"),
        "crates/wrela-dst/Cargo.toml MUST be included in CoreKernelId (workspace dependency gate)"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-obs/Cargo.toml"),
        "crates/wrela-obs/Cargo.toml MUST be included in CoreKernelId (workspace dependency gate)"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == ".cargo/config.toml"),
        ".cargo/config.toml MUST be included in CoreKernelId"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "docs/V3_V4_GRAMMAR_SPEC.md"),
        "docs/V3_V4_GRAMMAR_SPEC.md MUST be included in CoreKernelId"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/tcb_policy.rs"),
        "crates/wrela-gate/src/tcb_policy.rs MUST be included in CoreKernelId"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-cli/src/cli.rs"),
        "wrela-cli/src/cli.rs MUST be included in CoreKernelId"
    );
    assert!(
        id1.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/comparator/mod.rs")
    );
    assert!(id1.files.iter().any(|f| f.rel_path == "lean-toolchain"));
    assert!(id1.files.iter().any(|f| f.rel_path == "Cargo.toml"));

    // Editing Quantum.lean, wrela-serve/src/telemetry.rs, policy.rs, procgen.rs,
    // wrela-dst/src, and wrela-obs/src MUST preserve CoreKernelId bit-for-bit!
    let rt_before = runtime_identity_digest(&repo).expect("initial runtime_id");
    let quantum_cone_before = target_cone_identity_digest(
        &repo,
        &["WrelaTargets.Isa.Quantum".to_string()],
    )
    .expect("initial quantum cone");
    let sechw_cone_before = target_cone_identity_digest(
        &repo,
        &["WrelaTargets.Domains.SecHw".to_string()],
    )
    .expect("initial sechw cone");

    fs::write(
        repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"),
        "-- quantum target edited\n",
    )
    .unwrap();
    fs::write(
        repo.join("crates/wrela-serve/src/telemetry.rs"),
        "pub struct TelV2;\n",
    )
    .unwrap();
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
        repo.join(EXCLUDED_INTENT_PATH),
        "pub fn intent_v2() {}\n",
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

    let id_after_non_core = compute_core_kernel_identity(&repo).unwrap();
    assert_eq!(
        id1.core_kernel_id, id_after_non_core.core_kernel_id,
        "editing Quantum.lean, wrela-serve/src/telemetry.rs, policy.rs, procgen.rs, wrela-dst/src, or wrela-obs/src MUST preserve core_kernel_id"
    );

    // RuntimeId MUST reflect the telemetry.rs edit; TargetConeId MUST reflect ONLY Quantum!
    let rt_after = runtime_identity_digest(&repo).unwrap();
    assert_ne!(
        rt_before, rt_after,
        "editing crates/wrela-serve/src/telemetry.rs MUST change RuntimeId"
    );
    let quantum_cone_after = target_cone_identity_digest(
        &repo,
        &["WrelaTargets.Isa.Quantum".to_string()],
    )
    .unwrap();
    let sechw_cone_after = target_cone_identity_digest(
        &repo,
        &["WrelaTargets.Domains.SecHw".to_string()],
    )
    .unwrap();
    assert_ne!(
        quantum_cone_before, quantum_cone_after,
        "editing Quantum.lean MUST change Quantum TargetConeId"
    );
    assert_eq!(
        sechw_cone_before, sechw_cone_after,
        "editing Quantum.lean MUST NOT change disjoint SecHw TargetConeId"
    );

    // Editing Cargo.toml, .cargo/config.toml, docs/V3_V4_GRAMMAR_SPEC.md, or tcb_policy.rs MUST change core_kernel_id!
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
        let mutated = compute_core_kernel_identity(&repo).unwrap();
        assert_ne!(
            id1.core_kernel_id, mutated.core_kernel_id,
            "editing {tcb_rel} MUST alter core_kernel_id"
        );
        fs::write(repo.join(tcb_rel), orig).unwrap();
    }

    // Editing lean-toolchain MUST change core_kernel_id.
    fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.99.0\n").unwrap();
    let id_after_toolchain = compute_core_kernel_identity(&repo).unwrap();
    assert_ne!(
        id1.core_kernel_id, id_after_toolchain.core_kernel_id,
        "editing lean-toolchain must alter core_kernel_id"
    );

    // Editing Cargo.toml MUST change core_kernel_id.
    fs::write(
        repo.join("Cargo.toml"),
        "[workspace]\n# modified\nmembers = [\"crates/wrela-spec\"]\n",
    )
    .unwrap();
    let id_after_cargo = compute_core_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_toolchain.core_kernel_id, id_after_cargo.core_kernel_id,
        "editing Cargo.toml must alter core_kernel_id"
    );

    // Editing lean/core/WrelaCore/Isa/Rv64.lean MUST change core_kernel_id (and preserve RuntimeId).
    let rt_before_rv64 = runtime_identity_digest(&repo).unwrap();
    fs::write(
        repo.join("lean/core/WrelaCore/Isa/Rv64.lean"),
        "-- rv64 isa modified\n",
    )
    .unwrap();
    let id_after_rv64 = compute_core_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_cargo.core_kernel_id, id_after_rv64.core_kernel_id,
        "editing lean/core/WrelaCore/Isa/Rv64.lean MUST alter core_kernel_id"
    );
    assert_eq!(
        rt_before_rv64,
        runtime_identity_digest(&repo).unwrap(),
        "editing Rv64.lean MUST NOT alter RuntimeId"
    );

    // Editing comparator/mod.rs MUST change core_kernel_id.
    fs::write(
        repo.join("crates/wrela-gate/src/comparator/mod.rs"),
        "pub struct B2;\n",
    )
    .unwrap();
    let id_after_comp = compute_core_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_rv64.core_kernel_id, id_after_comp.core_kernel_id,
        "editing comparator/mod.rs must alter core_kernel_id"
    );

    // Adding/editing lean/ci/WrelaCI/DiffRunner.lean MUST NOT alter core_kernel_id.
    let diff_runner_path = repo.join(EXCLUDED_DIFF_RUNNER_PATH);
    fs::create_dir_all(diff_runner_path.parent().unwrap()).unwrap();
    fs::write(&diff_runner_path, "-- offline diff runner\n").unwrap();
    let id_after_diff_runner = compute_core_kernel_identity(&repo).unwrap();
    assert_eq!(
        id_after_comp.core_kernel_id, id_after_diff_runner.core_kernel_id,
        "adding or editing lean/ci/WrelaCI/DiffRunner.lean must not alter core_kernel_id"
    );

    // Adding a new Lean module under lean/core/WrelaCore/ MUST automatically alter core_kernel_id!
    fs::write(
        repo.join("lean/core/WrelaCore/Extra.lean"),
        "-- new TCB module\n",
    )
    .unwrap();
    let id_after_extra = compute_core_kernel_identity(&repo).unwrap();
    assert_ne!(
        id_after_comp.core_kernel_id, id_after_extra.core_kernel_id,
        "adding lean/core/WrelaCore/Extra.lean must automatically alter core_kernel_id"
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
    let err = compute_core_kernel_identity(&repo).expect_err("missing TCB file must fail");
    assert!(matches!(err, KernelIdError::MissingTcbFile { .. }));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn target_cone_transitive_closure_empty_digest_and_symlink_traversal_rejection() {
    let repo = make_fake_tcb_repo();

    // 1. Pure WrelaCore sources produce canonical TargetConeId::empty().
    let pure_cone = compute_target_cone_from_sources(
        &repo,
        "import WrelaCore.Constitution.Bridge\n",
        Some("import WrelaCore.Isa.Rv64\n"),
    )
    .unwrap();
    assert!(pure_cone.target_cone_id.is_empty());
    assert_eq!(pure_cone.target_cone_id, TargetConeId::empty());
    assert!(pure_cone.modules.is_empty());
    assert!(pure_cone.files.is_empty());

    // 2. Transitive WrelaTargets closure: PhysicsBridge imports Physics -> both hashed!
    let pb_cone1 = compute_target_cone_identity(
        &repo,
        &["WrelaTargets.Domains.PhysicsBridge".to_string()],
    )
    .unwrap();
    assert!(!pb_cone1.target_cone_id.is_empty());
    assert_eq!(
        pb_cone1.modules,
        vec![
            "WrelaTargets.Domains.Physics".to_string(),
            "WrelaTargets.Domains.PhysicsBridge".to_string(),
        ]
    );
    // Editing transitive dependency Physics.lean MUST change PhysicsBridge's TargetConeId!
    fs::write(
        repo.join("lean/targets/WrelaTargets/Domains/Physics.lean"),
        "-- physics modified\n",
    )
    .unwrap();
    let pb_cone2 = compute_target_cone_identity(
        &repo,
        &["WrelaTargets.Domains.PhysicsBridge".to_string()],
    )
    .unwrap();
    assert_ne!(pb_cone1.target_cone_id, pb_cone2.target_cone_id);

    // 3. Invalid target module names and traversal attempts fail closed.
    for bad in [
        "",
        "WrelaCore.Isa.Rv64",
        "WrelaTargets.",
        "WrelaTargets..Foo",
        "WrelaTargets.Isa/../Core",
        "WrelaTargets/Isa/Quantum",
        "WrelaCI.DiffRunner",
    ] {
        assert!(
            validate_target_module_name(bad).is_err(),
            "validate_target_module_name must reject '{bad}'"
        );
    }

    // 4. Symlinks rejected in TargetConeId, RuntimeId, and CoreKernelId!
    let outside = repo.join("outside_secret.lean");
    fs::write(&outside, "-- outside\n").unwrap();
    let q_path = repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean");
    fs::remove_file(&q_path).unwrap();
    symlink(&outside, &q_path).unwrap();
    let err_t = compute_target_cone_identity(&repo, &["WrelaTargets.Isa.Quantum".to_string()])
        .expect_err("symlink in lean/targets must fail closed");
    assert!(matches!(err_t, KernelIdError::SymlinkRejected { .. }));

    let tel_path = repo.join("crates/wrela-serve/src/telemetry.rs");
    fs::remove_file(&tel_path).unwrap();
    symlink(&outside, &tel_path).unwrap();
    let err_r = compute_runtime_identity(&repo)
        .expect_err("symlink in crates/wrela-serve/src must fail closed");
    assert!(matches!(err_r, KernelIdError::SymlinkRejected { .. }));

    let rv64_path = repo.join("lean/core/WrelaCore/Isa/Rv64.lean");
    fs::remove_file(&rv64_path).unwrap();
    symlink(&outside, &rv64_path).unwrap();
    let err_c = compute_core_kernel_identity(&repo)
        .expect_err("symlink in lean/core must fail closed");
    assert!(matches!(err_c, KernelIdError::SymlinkRejected { .. }));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn test_files_across_all_six_crates_excluded_but_audited_core_tcb_files_sensitive() {
    let repo = make_fake_tcb_repo();

    let baseline = compute_core_kernel_identity(&repo).expect("baseline core_kernel_id");
    assert!(
        baseline
            .files
            .iter()
            .all(|f| !f.rel_path.contains("/tests/")),
        "no tests/ file may appear in CoreKernelId manifest"
    );
    assert!(is_excluded_non_tcb_path("crates/wrela-serve/src/lib.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-serve/src/telemetry.rs"));
    assert!(is_excluded_non_tcb_path("lean/targets/WrelaTargets/Isa/Quantum.lean"));
    assert!(is_excluded_non_tcb_path("lean/ci/WrelaCI/DiffRunner.lean"));
    assert!(is_excluded_non_tcb_path("crates/wrela-dst/src/lib.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-obs/src/lib.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-gate/tests/cas_tests.rs"));
    assert!(is_excluded_non_tcb_path("crates/wrela-cli/tests/cli_tests.rs"));
    assert!(!is_excluded_non_tcb_path("crates/wrela-cli/src/cli.rs"));
    assert!(!is_excluded_non_tcb_path("crates/wrela-serve/Cargo.toml"));

    // 1. Modifying test files in ALL 6 crates MUST NOT change core_kernel_identity_digest().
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
    let after_tests = core_kernel_identity_digest(&repo).expect("core_kernel_id after test edits");
    assert_eq!(
        baseline.core_kernel_id, after_tests,
        "modifying test files in any crate must NEVER change core_kernel_identity_digest()"
    );

    // 2. Modifying ANY audited Tier 0A file MUST still change core_kernel_identity_digest().
    for rel_path in [
        "crates/wrela-serve/Cargo.toml",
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
        let mutated_id = core_kernel_identity_digest(&repo).expect("mutated core_kernel_id");
        assert_ne!(
            baseline.core_kernel_id, mutated_id,
            "modifying audited Tier 0A file '{rel_path}' MUST alter core_kernel_identity_digest()"
        );
        fs::write(&full, &orig).unwrap();
        assert_eq!(
            baseline.core_kernel_id,
            core_kernel_identity_digest(&repo).unwrap(),
            "restoring '{rel_path}' must restore exact baseline core_kernel_identity_digest()"
        );
    }

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn real_repo_computes_core_target_and_runtime_identities_cleanly() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let id = compute_core_kernel_identity(repo_root).expect("real repo Tier 0A TCB must be complete");
    for &fixed in FIXED_TCB_FILES {
        assert!(
            id.files.iter().any(|f| f.rel_path == fixed),
            "missing fixed TCB file {fixed}"
        );
    }
    for lean_core in [
        "lean/core/WrelaCore/Constitution/Bridge.lean",
        "lean/core/WrelaCore/Constitution/Defaults.lean",
        "lean/core/WrelaCore/Constitution/ExtendedSpec.lean",
        "lean/core/WrelaCore/Isa/Rv64.lean",
        "lean/core/WrelaCore/Semantics.lean",
    ] {
        assert!(
            id.files.iter().any(|f| f.rel_path == lean_core),
            "missing dynamically walked Lean core TCB file {lean_core}"
        );
    }
    // Tier 0B targets and Tier 1 serve sources MUST NOT leak into CoreKernelId!
    assert!(
        id.files
            .iter()
            .all(|f| !f.rel_path.starts_with("lean/targets/")),
        "lean/targets/** must NEVER appear in CoreKernelId"
    );
    assert!(
        id.files
            .iter()
            .all(|f| !f.rel_path.starts_with("crates/wrela-serve/src/")),
        "crates/wrela-serve/src/** must NEVER appear in CoreKernelId"
    );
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
        "crates/wrela-gate/src/tcb_policy.rs",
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
            "test or excluded path '{}' leaked into real repo CoreKernelId manifest",
            f.rel_path
        );
    }

    // RuntimeId hashes crates/wrela-serve/Cargo.toml + crates/wrela-serve/src/**/*.rs
    let rt = compute_runtime_identity(repo_root).expect("real repo RuntimeId must succeed");
    assert!(
        rt.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-serve/src/lib.rs")
    );
    assert!(
        rt.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-serve/src/telemetry.rs")
    );
    assert!(
        rt.files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-serve/Cargo.toml")
    );

    // Real-repo transitive TargetConeId walks ITree -> Rv64Priv -> Uart16550/VirtioBlk
    let itree_cone = compute_target_cone_identity(
        repo_root,
        &["WrelaTargets.Devices.ITree".to_string()],
    )
    .expect("real repo ITree target cone must succeed");
    assert!(itree_cone.modules.contains(&"WrelaTargets.Devices.ITree".to_string()));
    assert!(itree_cone.modules.contains(&"WrelaTargets.Isa.Rv64Priv".to_string()));
    assert!(itree_cone.modules.contains(&"WrelaTargets.Devices.Uart16550".to_string()));
    assert!(itree_cone.modules.contains(&"WrelaTargets.Devices.VirtioBlk".to_string()));

    // Real-repo PhysicsBridge transitively includes Physics
    let phys_cone = compute_target_cone_identity(
        repo_root,
        &["WrelaTargets.Domains.PhysicsBridge".to_string()],
    )
    .expect("real repo PhysicsBridge target cone must succeed");
    assert_eq!(
        phys_cone.modules,
        vec![
            "WrelaTargets.Domains.Physics".to_string(),
            "WrelaTargets.Domains.PhysicsBridge".to_string(),
        ]
    );
}

#[test]
fn b1_tier0_paths_have_zero_calls_into_unhashed_policy_rs() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();

    // Verify both: editing policy.rs preserves CoreKernelId, editing tcb_policy.rs alters it.
    let fake = make_fake_tcb_repo();
    let base = core_kernel_identity_digest(&fake).unwrap();
    fs::write(fake.join(EXCLUDED_POLICY_PATH), "pub fn changed_heuristics() {}\n").unwrap();
    assert_eq!(
        base,
        core_kernel_identity_digest(&fake).unwrap(),
        "editing unhashed policy.rs MUST preserve core_kernel_id"
    );
    fs::write(
        fake.join("crates/wrela-gate/src/tcb_policy.rs"),
        "pub fn changed_tcb_policy() {}\n",
    )
    .unwrap();
    assert_ne!(
        base,
        core_kernel_identity_digest(&fake).unwrap(),
        "editing hashed tcb_policy.rs MUST alter core_kernel_id"
    );
    let _ = fs::remove_dir_all(&fake);

    // Audit EVERY Tier 0 admission/CAS/ISA-decoding source file in the live repo for zero
    // calls into unhashed `crate::policy` or `wrela_gate::policy`.
    let tier0_sources = [
        "crates/wrela-gate/src/cas/mod.rs",
        "crates/wrela-gate/src/cas/records.rs",
        "crates/wrela-gate/src/comparator/mod.rs",
        "crates/wrela-gate/src/comparator/inspect.rs",
        "crates/wrela-gate/src/kernel_id.rs",
        "crates/wrela-gate/src/elf.rs",
        "crates/wrela-gate/src/tcb_policy.rs",
        "crates/wrela-cli/src/cli.rs",
        "crates/wrela-cli/src/compiler_exec.rs",
        "crates/wrela-cli/src/cmd_v3.rs",
    ];
    for rel in tier0_sources {
        let src = fs::read_to_string(repo_root.join(rel))
            .unwrap_or_else(|e| panic!("failed to read {rel}: {e}"));
        for (idx, line) in src.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            assert!(
                !code.contains("crate::policy") && !code.contains("wrela_gate::policy"),
                "Tier 0 source '{rel}:{}' must NEVER reference unhashed `policy.rs`",
                idx + 1
            );
        }
    }
}

#[test]
fn b2_token_level_lean_import_lexer_handles_all_six_syntax_forms_and_rejects_guillemets() {
    // 1. Multi-line `import\n  WrelaTargets.Isa.Simt`
    let multiline = "import\n  WrelaTargets.Isa.Simt\ndef x := 1\n";
    assert_eq!(
        parse_wrela_lean_imports(multiline),
        vec!["WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(multiline, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    // 2. Multiple `import` statements on one line
    let same_line = "import WrelaCore.Constitution.Bridge import WrelaTargets.Isa.Simt\n";
    assert_eq!(
        parse_wrela_lean_imports(same_line),
        vec!["WrelaCore.Constitution.Bridge", "WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(same_line, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    // 3. Line comment between `import` and module name (`import -- c\n WrelaTargets.Isa.Simt`)
    let with_line_comment = "import -- c\n WrelaTargets.Isa.Simt\n";
    assert_eq!(
        parse_wrela_lean_imports(with_line_comment),
        vec!["WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(with_line_comment, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    // 4. Arbitrarily nested block comment between `import` and module name
    let with_nested_block =
        "/- outer /- inner -/ -/\nimport /- a /- b -/ -/ WrelaTargets.Isa.Simt\n";
    assert_eq!(
        parse_wrela_lean_imports(with_nested_block),
        vec!["WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(with_nested_block, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    // 5. Lean 4 header keywords (`module`, `prelude`, `public`, `private`, `meta`, `all`)
    let with_header_kws =
        "module\nprelude\npublic meta import all WrelaTargets.Isa.Simt\nprivate def foo := 1\n";
    assert_eq!(
        parse_wrela_lean_imports(with_header_kws),
        vec!["WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(with_header_kws, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    // 6. Guillemet-obfuscated `WrelaTargets` imports are unwrapped AND rejected fail-closed!
    for guil_target in [
        "import «WrelaTargets».Isa.Simt\n",
        "import WrelaTargets.«Isa».Simt\n",
        "import «WrelaTargets.Isa.Simt»\n",
    ] {
        assert_eq!(
            parse_wrela_lean_imports(guil_target),
            vec!["WrelaTargets.Isa.Simt"],
            "guillemet import '{guil_target}' must unwrap accurately"
        );
        assert!(
            collect_target_imports_from_sources(guil_target, None).is_err(),
            "guillemet-obfuscated import '{guil_target}' MUST fail closed in strict collector"
        );
    }

    // 7. `import «WrelaCI».DiffRunner` (and plain `WrelaCI`) MUST ALWAYS fail closed!
    for ci_bypass in [
        "import «WrelaCI».DiffRunner\n",
        "import\n  «WrelaCI».DiffRunner\n",
        "import WrelaCore.Constitution.Bridge import «WrelaCI».DiffRunner\n",
        "import -- sneaky\n «WrelaCI».DiffRunner\n",
        "import WrelaCI.DiffRunner\n",
    ] {
        assert_eq!(
            parse_wrela_lean_imports(ci_bypass).last().map(String::as_str),
            Some("WrelaCI.DiffRunner"),
            "WrelaCI bypass '{ci_bypass}' must be detected"
        );
        let err = collect_target_imports_from_sources(ci_bypass, None)
            .expect_err("WrelaCI import MUST fail closed");
        assert!(
            err.to_string().contains("WrelaCI"),
            "expected WrelaCI rejection error for '{ci_bypass}', got: {err}"
        );
    }

    // 8. Unclosed block comments / unclosed guillemets in header fail closed.
    assert!(parse_lean_header_imports("/- unclosed\nimport WrelaTargets.Isa.Simt").is_err());
    assert!(parse_lean_header_imports("import «WrelaTargets").is_err());
}

#[test]
fn header_lexer_fails_closed_on_unexpected_chars_attached_to_import_name() {
    // Non-whitespace, non-comment characters attached directly to an imported module name
    // MUST fail closed instead of terminating header scanning early and dropping later imports.
    for malicious in [
        "import Foo?Bar\nimport WrelaTargets.Isa.Simt\n",
        "import Foo!Bar\nimport WrelaCI.DiffRunner\n",
        "import Foo\u{2118}Bar\nimport WrelaTargets.Isa.Simt\n",
        "import Foo\u{03F6}Bar\nimport WrelaTargets.Isa.Simt\n",
        "import all?Bar\nimport WrelaTargets.Isa.Simt\n",
    ] {
        assert!(
            parse_lean_header_imports(malicious).is_err(),
            "parse_lean_header_imports MUST fail closed on attached special char in '{malicious}'"
        );
        assert!(
            collect_target_imports_from_sources(malicious, None).is_err(),
            "collect_target_imports_from_sources MUST fail closed on '{malicious}'"
        );
    }

    // Valid immediate comment delimiters (`--` and `/-`) and EOF after a module name remain accepted.
    assert_eq!(
        collect_target_imports_from_sources(
            "import WrelaCore.Constitution.Bridge--inline comment\nimport WrelaTargets.Isa.Simt",
            None,
        )
        .unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(
            "import WrelaCore.Constitution.Bridge/-block-/import WrelaTargets.Isa.Simt",
            None,
        )
        .unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );
}

#[test]
fn shadowing_build_and_toolchain_configs_fail_closed() {
    for shadowing_rel in SHADOWING_CONFIG_FILES {
        let repo = make_fake_tcb_repo();
        let full = repo.join(shadowing_rel);
        fs::write(&full, "-- shadowing config\n").unwrap();

        let err_core = compute_core_kernel_identity(&repo)
            .expect_err("shadowing config must fail compute_core_kernel_identity");
        assert!(
            matches!(err_core, KernelIdError::ShadowingConfigRejected { ref rel_path, .. } if rel_path == shadowing_rel),
            "expected ShadowingConfigRejected for '{shadowing_rel}', got: {err_core:?}"
        );

        let err_rt = compute_runtime_identity(&repo)
            .expect_err("shadowing config must fail compute_runtime_identity");
        assert!(
            matches!(err_rt, KernelIdError::ShadowingConfigRejected { ref rel_path, .. } if rel_path == shadowing_rel),
            "expected ShadowingConfigRejected in runtime_id for '{shadowing_rel}', got: {err_rt:?}"
        );

        let _ = fs::remove_dir_all(&repo);
    }
}
