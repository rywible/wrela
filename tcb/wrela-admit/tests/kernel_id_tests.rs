use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::kernel_id::*;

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
        (
            "lean/core/WrelaCore.lean",
            "import WrelaCore.Constitution.Bridge\n",
        ),
        (
            "Cargo.toml",
            "[workspace]\nmembers = [\"tcb/wrela-admit\", \"runtime/wrela-serve-core\", \"tooling/wrela-spec\", \"tooling/wrela-sidecars\", \"tooling/wrela-policy\", \"tooling/wrela-dst\", \"tooling/wrela-obs\", \"tooling/wrela-cli\"]\n",
        ),
        ("Cargo.lock", "version = 4\n"),
        (".cargo/config.toml", "[build]\n"),
        (
            "tcb/wrela-admit/Cargo.toml",
            "[package]\nname = \"wrela-admit\"\n",
        ),
        (
            "runtime/wrela-serve-core/Cargo.toml",
            "[package]\nname = \"wrela-serve-core\"\n",
        ),
        (
            "tooling/wrela-spec/Cargo.toml",
            "[package]\nname = \"wrela-spec\"\n",
        ),
        (
            "tooling/wrela-sidecars/Cargo.toml",
            "[package]\nname = \"wrela-sidecars\"\n",
        ),
        (
            "tooling/wrela-policy/Cargo.toml",
            "[package]\nname = \"wrela-policy\"\n",
        ),
        (
            "tooling/wrela-dst/Cargo.toml",
            "[package]\nname = \"wrela-dst\"\n",
        ),
        (
            "tooling/wrela-obs/Cargo.toml",
            "[package]\nname = \"wrela-obs\"\n",
        ),
        (
            "tooling/wrela-cli/Cargo.toml",
            "[package]\nname = \"wrela-cli\"\n",
        ),
        ("wrela/GRAMMAR.md", "# grammar\n"),
        ("wrela/defaults.wrela", "defaults wrela {}\n"),
        ("lean/core/WrelaCore/Isa/Rv64.lean", "-- rv64 isa\n"),
        ("lean/core/WrelaCore/Semantics.lean", "-- semantics\n"),
        (
            "lean/core/WrelaCore/Constitution/Defaults.lean",
            "-- defaults\n",
        ),
        (
            "lean/core/WrelaCore/Constitution/Bridge.lean",
            "-- bridge\n",
        ),
        (
            "lean/core/WrelaCore/Core/ResidentDelta.lean",
            "-- resident delta\n",
        ),
        (
            "lean/core/WrelaCore/TargetMachine.lean",
            "-- target machine\n",
        ),
        (
            "lean/targets/WrelaTargets/Isa/Quantum.lean",
            "-- quantum target\n",
        ),
        (
            "lean/targets/WrelaTargets/Domains/SecHw.lean",
            "-- sechW target\n",
        ),
        (
            "lean/targets/WrelaTargets/Domains/Physics.lean",
            "-- physics target\n",
        ),
        (
            "lean/targets/WrelaTargets/Domains/PhysicsBridge.lean",
            "import WrelaTargets.Domains.Physics\n-- physics bridge\n",
        ),
        ("tcb/wrela-admit/src/lib.rs", "pub mod cas;\n"),
        (
            "tcb/wrela-admit/src/canon_roundtrip.rs",
            "pub struct Canon;\n",
        ),
        ("tcb/wrela-admit/src/main.rs", "fn main() {}\n"),
        ("tcb/wrela-admit/src/json.rs", "pub struct J;\n"),
        ("tcb/wrela-admit/src/kernel_id.rs", "pub struct K;\n"),
        ("tcb/wrela-admit/src/cas/mod.rs", "pub struct C;\n"),
        ("tcb/wrela-admit/src/cas/libraries.rs", "pub struct L;\n"),
        ("tcb/wrela-admit/src/cas/records.rs", "pub struct R;\n"),
        ("tcb/wrela-admit/src/elf.rs", "pub struct E;\n"),
        ("tcb/wrela-admit/src/comparator/mod.rs", "pub struct B;\n"),
        (
            "tcb/wrela-admit/src/comparator/inspect.rs",
            "pub fn ins() {}\n",
        ),
        ("tcb/wrela-admit/tests/cas_tests.rs", "#[test] fn ct() {}\n"),
        ("tooling/wrela-spec/src/lib.rs", "pub fn spec() {}\n"),
        ("tooling/wrela-spec/src/parser.rs", "pub fn parse() {}\n"),
        ("tooling/wrela-spec/src/checker/mod.rs", "pub struct Chk;\n"),
        (
            "tooling/wrela-spec/src/checker/validate.rs",
            "pub fn val() {}\n",
        ),
        (
            "tooling/wrela-spec/src/checker/lower.rs",
            "pub fn low() {}\n",
        ),
        (
            "tooling/wrela-spec/tests/spec_tests.rs",
            "#[test] fn t() {}\n",
        ),
        ("runtime/wrela-serve-core/src/lib.rs", "pub struct S;\n"),
        (
            "runtime/wrela-serve-core/src/sidecar.rs",
            "pub struct Side;\n",
        ),
        (
            "runtime/wrela-serve-core/tests/serve_core_tests.rs",
            "#[test] fn st() {}\n",
        ),
        ("tooling/wrela-sidecars/src/lib.rs", "pub mod telemetry;\n"),
        (
            "tooling/wrela-sidecars/src/telemetry.rs",
            "pub struct Tel;\n",
        ),
        (
            "tooling/wrela-sidecars/tests/serve_tests.rs",
            "#[test] fn sidet() {}\n",
        ),
        ("tooling/wrela-policy/src/lib.rs", "pub mod policy;\n"),
        (
            "tooling/wrela-policy/src/policy.rs",
            "pub fn policy_fn() {}\n",
        ),
        (
            "tooling/wrela-policy/src/procgen.rs",
            "pub fn procgen_fn() {}\n",
        ),
        (
            "tooling/wrela-policy/src/intent.rs",
            "pub fn intent_fn() {}\n",
        ),
        (
            "tooling/wrela-policy/tests/policy_tests.rs",
            "#[test] fn pt() {}\n",
        ),
        ("tooling/wrela-dst/src/lib.rs", "pub fn dst_fn() {}\n"),
        (
            "tooling/wrela-dst/tests/dst_tests.rs",
            "#[test] fn dt() {}\n",
        ),
        ("tooling/wrela-obs/src/lib.rs", "pub fn obs_fn() {}\n"),
        (
            "tooling/wrela-obs/tests/obs_tests.rs",
            "#[test] fn ot() {}\n",
        ),
        ("tooling/wrela-cli/src/main.rs", "fn main() {}\n"),
        ("tooling/wrela-cli/src/lib.rs", "pub fn run_cli() {}\n"),
        ("tooling/wrela-cli/src/cli.rs", "pub struct Cli;\n"),
        (
            "tooling/wrela-cli/src/cmd_intent.rs",
            "pub fn intent_fn() {}\n",
        ),
        (
            "tooling/wrela-cli/tests/cli_tests.rs",
            "#[test] fn clit() {}\n",
        ),
    ];
    for (rel, content) in files {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().unwrap()).unwrap();
        fs::write(&full, content).unwrap();
    }
    dir
}

#[test]
fn deterministic_and_invariant_to_non_tcb_targets_serve_cli_and_tooling_but_sensitive_to_core() {
    assert_eq!(KERNEL_ID_DOMAIN, "wrela.kernel_id");
    assert_eq!(TARGET_CONE_DOMAIN, "wrela.target_cone");
    assert_eq!(RUNTIME_ID_DOMAIN, "wrela.runtime_id");
    let repo = make_fake_tcb_repo();

    let id1 = compute_core_kernel_identity(&repo).expect("initial core_kernel_id");
    let id2 = compute_core_kernel_identity(&repo).expect("repeat core_kernel_id");
    assert_eq!(id1.core_kernel_id, id2.core_kernel_id);

    for excluded_prefix in [
        EXCLUDED_SERVE_CRATE_PREFIX,
        EXCLUDED_SIDECARS_CRATE_PREFIX,
        EXCLUDED_SPEC_CRATE_PREFIX,
        EXCLUDED_CLI_CRATE_PREFIX,
        EXCLUDED_POLICY_CRATE_PREFIX,
        EXCLUDED_DST_CRATE_PREFIX,
        EXCLUDED_OBS_CRATE_PREFIX,
        EXCLUDED_LEAN_TARGETS_PREFIX,
        EXCLUDED_LEAN_CI_PREFIX,
    ] {
        assert!(
            !id1.files
                .iter()
                .any(|f| f.rel_path.starts_with(excluded_prefix)),
            "{excluded_prefix}** must be excluded from Tier 0A CoreKernelId"
        );
    }

    for required in [
        "tcb/wrela-admit/Cargo.toml",
        "tcb/wrela-admit/src/canon_roundtrip.rs",
        "tcb/wrela-admit/src/main.rs",
        "tcb/wrela-admit/src/cas/libraries.rs",
        "tcb/wrela-admit/src/comparator/mod.rs",
        "runtime/wrela-serve-core/Cargo.toml",
        "tooling/wrela-sidecars/Cargo.toml",
        "tooling/wrela-spec/Cargo.toml",
        "tooling/wrela-cli/Cargo.toml",
        "tooling/wrela-policy/Cargo.toml",
        "tooling/wrela-dst/Cargo.toml",
        "tooling/wrela-obs/Cargo.toml",
        ".cargo/config.toml",
        "wrela/GRAMMAR.md",
        "lean-toolchain",
        "Cargo.toml",
    ] {
        assert!(
            id1.files.iter().any(|f| f.rel_path == required),
            "{required} MUST be included in CoreKernelId"
        );
    }

    let rt_before = runtime_identity_digest(&repo).expect("initial runtime_id");
    let quantum_cone_before =
        target_cone_identity_digest(&repo, &["WrelaTargets.Isa.Quantum".to_string()])
            .expect("initial quantum cone");
    let sechw_cone_before =
        target_cone_identity_digest(&repo, &["WrelaTargets.Domains.SecHw".to_string()])
            .expect("initial sechw cone");

    // Editing tooling/wrela-sidecars/src MUST preserve BOTH CoreKernelId AND RuntimeId!
    fs::write(
        repo.join("tooling/wrela-sidecars/src/telemetry.rs"),
        "pub struct TelEdited;\n",
    )
    .unwrap();
    assert_eq!(
        id1.core_kernel_id,
        core_kernel_identity_digest(&repo).unwrap(),
        "editing tooling/wrela-sidecars/src MUST preserve core_kernel_id"
    );
    assert_eq!(
        rt_before,
        runtime_identity_digest(&repo).unwrap(),
        "editing tooling/wrela-sidecars/src MUST preserve runtime_id"
    );

    // Editing Quantum.lean, wrela-serve-core/src, wrela-spec/src, wrela-cli/src, wrela-policy/src,
    // wrela-dst/src, and wrela-obs/src MUST preserve CoreKernelId bit-for-bit!
    for (rel, body) in [
        (
            "lean/targets/WrelaTargets/Isa/Quantum.lean",
            "-- quantum target edited\n",
        ),
        (
            "runtime/wrela-serve-core/src/sidecar.rs",
            "pub struct SideEdited;\n",
        ),
        (
            "tooling/wrela-spec/src/parser.rs",
            "pub fn parse_edited() {}\n",
        ),
        ("tooling/wrela-spec/src/lib.rs", "pub fn spec_edited() {}\n"),
        ("tooling/wrela-cli/src/cli.rs", "pub struct CliEdited;\n"),
        (
            "tooling/wrela-cli/src/cmd_intent.rs",
            "pub fn intent_edited() {}\n",
        ),
        (
            "tooling/wrela-policy/src/policy.rs",
            "pub fn policy_edited() {}\n",
        ),
        (
            "tooling/wrela-policy/src/procgen.rs",
            "pub fn procgen_edited() {}\n",
        ),
        (
            "tooling/wrela-policy/src/intent.rs",
            "pub fn intent_edited() {}\n",
        ),
        ("tooling/wrela-dst/src/lib.rs", "pub fn dst_edited() {}\n"),
        ("tooling/wrela-obs/src/lib.rs", "pub fn obs_edited() {}\n"),
    ] {
        fs::write(repo.join(rel), body).unwrap();
    }

    let id_after_non_core = compute_core_kernel_identity(&repo).unwrap();
    assert_eq!(
        id1.core_kernel_id, id_after_non_core.core_kernel_id,
        "editing Tier 0B, Tier 1, or Tier 2A src files MUST preserve core_kernel_id"
    );

    let rt_after = runtime_identity_digest(&repo).unwrap();
    assert_ne!(
        rt_before, rt_after,
        "editing runtime/wrela-serve-core/src MUST change RuntimeId"
    );
    let quantum_cone_after =
        target_cone_identity_digest(&repo, &["WrelaTargets.Isa.Quantum".to_string()]).unwrap();
    let sechw_cone_after =
        target_cone_identity_digest(&repo, &["WrelaTargets.Domains.SecHw".to_string()]).unwrap();
    assert_ne!(quantum_cone_before, quantum_cone_after);
    assert_eq!(sechw_cone_before, sechw_cone_after);

    // Editing manifests, .cargo/config.toml, or tcb/wrela-admit/src MUST alter core_kernel_id.
    for (tcb_rel, orig, modified) in [
        (
            "tooling/wrela-obs/Cargo.toml",
            "[package]\nname = \"wrela-obs\"\n",
            "[package]\nname = \"wrela-obs\"\n# m\n",
        ),
        (
            "tooling/wrela-cli/Cargo.toml",
            "[package]\nname = \"wrela-cli\"\n",
            "[package]\nname = \"wrela-cli\"\n# m\n",
        ),
        (".cargo/config.toml", "[build]\n", "[build]\njobs = 4\n"),
        ("wrela/GRAMMAR.md", "# grammar\n", "# grammar changed\n"),
        (
            "tcb/wrela-admit/src/canon_roundtrip.rs",
            "pub struct Canon;\n",
            "pub struct CanonChanged;\n",
        ),
        (
            "tcb/wrela-admit/src/comparator/mod.rs",
            "pub struct B;\n",
            "pub struct B2;\n",
        ),
        (
            "lean/core/WrelaCore/Isa/Rv64.lean",
            "-- rv64 isa\n",
            "-- rv64 modified\n",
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

    // Adding lean/ci/WrelaCI/DiffRunner.lean MUST NOT alter core_kernel_id.
    let diff_runner = repo.join(EXCLUDED_DIFF_RUNNER_PATH);
    fs::create_dir_all(diff_runner.parent().unwrap()).unwrap();
    fs::write(&diff_runner, "-- diff runner\n").unwrap();
    assert_eq!(
        id1.core_kernel_id,
        compute_core_kernel_identity(&repo).unwrap().core_kernel_id
    );

    // Adding a new file under lean/core/WrelaCore/ MUST alter core_kernel_id.
    fs::write(repo.join("lean/core/WrelaCore/Extra.lean"), "-- extra\n").unwrap();
    assert_ne!(
        id1.core_kernel_id,
        compute_core_kernel_identity(&repo).unwrap().core_kernel_id
    );

    // Deleting a fixed TCB file MUST fail closed.
    fs::remove_file(repo.join("lean/core/WrelaCore.lean")).unwrap();
    assert!(matches!(
        compute_core_kernel_identity(&repo),
        Err(KernelIdError::MissingTcbFile { .. })
    ));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn target_cone_transitive_closure_empty_digest_and_symlink_traversal_rejection() {
    let repo = make_fake_tcb_repo();

    let pure_cone = compute_target_cone_from_sources(
        &repo,
        "import WrelaCore.Constitution.Bridge\n",
        Some("import WrelaCore.Isa.Rv64\n"),
    )
    .unwrap();
    assert!(pure_cone.target_cone_id.is_empty());
    assert_eq!(pure_cone.target_cone_id, TargetConeId::empty());

    let pb_cone1 =
        compute_target_cone_identity(&repo, &["WrelaTargets.Domains.PhysicsBridge".to_string()])
            .unwrap();
    assert_eq!(
        pb_cone1.modules,
        vec![
            "WrelaTargets.Domains.Physics".to_string(),
            "WrelaTargets.Domains.PhysicsBridge".to_string(),
        ]
    );
    fs::write(
        repo.join("lean/targets/WrelaTargets/Domains/Physics.lean"),
        "-- physics modified\n",
    )
    .unwrap();
    let pb_cone2 =
        compute_target_cone_identity(&repo, &["WrelaTargets.Domains.PhysicsBridge".to_string()])
            .unwrap();
    assert_ne!(pb_cone1.target_cone_id, pb_cone2.target_cone_id);

    for bad in [
        "",
        "WrelaCore.Isa.Rv64",
        "WrelaTargets.",
        "WrelaTargets..Foo",
        "WrelaTargets.Isa/../Core",
        "WrelaTargets/Isa/Quantum",
        "WrelaCI.DiffRunner",
    ] {
        assert!(validate_target_module_name(bad).is_err());
    }

    let outside = repo.join("outside_secret.lean");
    fs::write(&outside, "-- outside\n").unwrap();
    let q_path = repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean");
    fs::remove_file(&q_path).unwrap();
    symlink(&outside, &q_path).unwrap();
    assert!(matches!(
        compute_target_cone_identity(&repo, &["WrelaTargets.Isa.Quantum".to_string()]),
        Err(KernelIdError::SymlinkRejected { .. })
    ));

    let side_path = repo.join("runtime/wrela-serve-core/src/sidecar.rs");
    fs::remove_file(&side_path).unwrap();
    symlink(&outside, &side_path).unwrap();
    assert!(matches!(
        compute_runtime_identity(&repo),
        Err(KernelIdError::SymlinkRejected { .. })
    ));

    let rv64_path = repo.join("lean/core/WrelaCore/Isa/Rv64.lean");
    fs::remove_file(&rv64_path).unwrap();
    symlink(&outside, &rv64_path).unwrap();
    assert!(matches!(
        compute_core_kernel_identity(&repo),
        Err(KernelIdError::SymlinkRejected { .. })
    ));

    let _ = fs::remove_dir_all(&repo);
}

#[test]
fn build_rs_rejection_test_exclusion_and_nested_tests_src_inclusion() {
    let repo = make_fake_tcb_repo();
    let baseline = compute_core_kernel_identity(&repo).unwrap();

    // Modifying tests/ in all 8 workspace crates preserves CoreKernelId.
    for test_rel in [
        "tcb/wrela-admit/tests/cas_tests.rs",
        "runtime/wrela-serve-core/tests/serve_core_tests.rs",
        "tooling/wrela-sidecars/tests/serve_tests.rs",
        "tooling/wrela-spec/tests/spec_tests.rs",
        "tooling/wrela-policy/tests/policy_tests.rs",
        "tooling/wrela-dst/tests/dst_tests.rs",
        "tooling/wrela-obs/tests/obs_tests.rs",
        "tooling/wrela-cli/tests/cli_tests.rs",
    ] {
        fs::write(repo.join(test_rel), "#[test] fn edited() {}\n").unwrap();
    }
    assert_eq!(
        baseline.core_kernel_id,
        core_kernel_identity_digest(&repo).unwrap()
    );

    // Adding a nested `src/tests/evil.rs` under Tier 0A MUST be hashed (never excluded as tests/).
    let nested = repo.join("tcb/wrela-admit/src/tests/evil.rs");
    fs::create_dir_all(nested.parent().unwrap()).unwrap();
    fs::write(&nested, "pub fn nested() {}\n").unwrap();
    assert_ne!(
        baseline.core_kernel_id,
        core_kernel_identity_digest(&repo).unwrap()
    );
    fs::remove_dir_all(repo.join("tcb/wrela-admit/src/tests")).unwrap();
    assert_eq!(
        baseline.core_kernel_id,
        core_kernel_identity_digest(&repo).unwrap()
    );

    // Planting build.rs in ANY workspace crate fails closed!
    for crate_dir in [
        "tcb/wrela-admit",
        "runtime/wrela-serve-core",
        "tooling/wrela-sidecars",
        "tooling/wrela-spec",
        "tooling/wrela-cli",
    ] {
        let brs = repo.join(crate_dir).join("build.rs");
        fs::write(&brs, "fn main() {}\n").unwrap();
        assert!(matches!(
            compute_core_kernel_identity(&repo),
            Err(KernelIdError::UnexpectedBuildScript { .. })
        ));
        fs::remove_file(&brs).unwrap();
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
    let id =
        compute_core_kernel_identity(repo_root).expect("real repo Tier 0A TCB must be complete");
    for &fixed in FIXED_TCB_FILES {
        assert!(
            id.files.iter().any(|f| f.rel_path == fixed),
            "missing fixed TCB file {fixed}"
        );
    }
    for required in [
        "lean/core/WrelaCore/Constitution/Bridge.lean",
        "lean/core/WrelaCore/Constitution/Defaults.lean",
        "lean/core/WrelaCore/Core/Canonical.lean",
        "lean/core/WrelaCore/Core/ElaborationWitness.lean",
        "lean/core/WrelaCore/Core/ResidentDelta.lean",
        "lean/core/WrelaCore/Isa/Rv64.lean",
        "lean/core/WrelaCore/Semantics.lean",
        "lean/core/WrelaCore/TargetMachine.lean",
        "tcb/wrela-admit/src/lib.rs",
        "tcb/wrela-admit/src/canon_roundtrip.rs",
        "tcb/wrela-admit/src/main.rs",
        "tcb/wrela-admit/src/cas/mod.rs",
        "tcb/wrela-admit/src/cas/libraries.rs",
        "tcb/wrela-admit/src/cas/records.rs",
        "tcb/wrela-admit/src/comparator/mod.rs",
        "tcb/wrela-admit/src/comparator/inspect.rs",
        "tcb/wrela-admit/src/elf.rs",
        "tcb/wrela-admit/src/json.rs",
        "tcb/wrela-admit/src/kernel_id.rs",
        "tooling/wrela-spec/Cargo.toml",
    ] {
        assert!(
            id.files.iter().any(|f| f.rel_path == required),
            "missing audited Tier 0A file {required}"
        );
    }
    for forbidden_prefix in [
        "lean/targets/",
        "lean/ci/",
        "crates/wrela-serve/",
        "runtime/wrela-serve-core/src/",
        "tooling/wrela-sidecars/src/",
        "crates/wrela-spec/",
        "tooling/wrela-spec/src/",
        "tooling/wrela-cli/src/",
        "tooling/wrela-policy/src/",
        "tooling/wrela-dst/src/",
        "tooling/wrela-obs/src/",
        "crates/wrela-gate/",
    ] {
        assert!(
            id.files
                .iter()
                .all(|f| !f.rel_path.starts_with(forbidden_prefix)),
            "{forbidden_prefix}** must NEVER leak into CoreKernelId"
        );
    }

    let rt = compute_runtime_identity(repo_root).expect("real repo RuntimeId must succeed");
    assert!(
        rt.files
            .iter()
            .any(|f| f.rel_path == "runtime/wrela-serve-core/src/lib.rs")
    );
    assert!(
        rt.files
            .iter()
            .any(|f| f.rel_path == "runtime/wrela-serve-core/Cargo.toml")
    );
    assert!(
        rt.files
            .iter()
            .all(|f| !f.rel_path.starts_with("tooling/wrela-sidecars/")),
        "tooling/wrela-sidecars/** must NEVER leak into RuntimeId"
    );

    let itree_cone =
        compute_target_cone_identity(repo_root, &["WrelaTargets.Devices.ITree".to_string()])
            .expect("real repo ITree target cone must succeed");
    assert!(
        itree_cone
            .modules
            .contains(&"WrelaTargets.Devices.ITree".to_string())
    );
    assert!(
        itree_cone
            .modules
            .contains(&"WrelaTargets.Isa.Rv64Priv".to_string())
    );
    assert!(
        itree_cone
            .modules
            .contains(&"WrelaTargets.Devices.Uart16550".to_string())
    );
    assert!(
        itree_cone
            .modules
            .contains(&"WrelaTargets.Devices.VirtioBlk".to_string())
    );
}

#[test]
fn b2_token_level_lean_import_lexer_handles_all_six_syntax_forms_and_rejects_guillemets() {
    let multiline = "import\n  WrelaTargets.Isa.Simt\ndef x := 1\n";
    assert_eq!(
        parse_wrela_lean_imports(multiline),
        vec!["WrelaTargets.Isa.Simt"]
    );
    assert_eq!(
        collect_target_imports_from_sources(multiline, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    let same_line = "import WrelaCore.Constitution.Bridge import WrelaTargets.Isa.Simt\n";
    assert_eq!(
        parse_wrela_lean_imports(same_line),
        vec!["WrelaCore.Constitution.Bridge", "WrelaTargets.Isa.Simt"]
    );

    let with_line_comment = "import -- c\n WrelaTargets.Isa.Simt\n";
    assert_eq!(
        collect_target_imports_from_sources(with_line_comment, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    let with_nested_block =
        "/- outer /- inner -/ -/\nimport /- a /- b -/ -/ WrelaTargets.Isa.Simt\n";
    assert_eq!(
        collect_target_imports_from_sources(with_nested_block, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    let with_header_kws =
        "module\nprelude\npublic meta import all WrelaTargets.Isa.Simt\nprivate def foo := 1\n";
    assert_eq!(
        collect_target_imports_from_sources(with_header_kws, None).unwrap(),
        vec!["WrelaTargets.Isa.Simt"]
    );

    for guil_target in [
        "import «WrelaTargets».Isa.Simt\n",
        "import WrelaTargets.«Isa».Simt\n",
        "import «WrelaTargets.Isa.Simt»\n",
    ] {
        assert_eq!(
            parse_wrela_lean_imports(guil_target),
            vec!["WrelaTargets.Isa.Simt"]
        );
        assert!(collect_target_imports_from_sources(guil_target, None).is_err());
    }

    for ci_bypass in [
        "import «WrelaCI».DiffRunner\n",
        "import\n  «WrelaCI».DiffRunner\n",
        "import WrelaCore.Constitution.Bridge import «WrelaCI».DiffRunner\n",
        "import -- sneaky\n «WrelaCI».DiffRunner\n",
        "import WrelaCI.DiffRunner\n",
    ] {
        let err = collect_target_imports_from_sources(ci_bypass, None)
            .expect_err("WrelaCI import MUST fail closed");
        assert!(err.to_string().contains("WrelaCI"));
    }

    assert!(parse_lean_header_imports("/- unclosed\nimport WrelaTargets.Isa.Simt").is_err());
    assert!(parse_lean_header_imports("import «WrelaTargets").is_err());
}

#[test]
fn header_lexer_fails_closed_on_unexpected_chars_attached_to_import_name() {
    for malicious in [
        "import Foo?Bar\nimport WrelaTargets.Isa.Simt\n",
        "import Foo!Bar\nimport WrelaCI.DiffRunner\n",
        "import Foo\u{2118}Bar\nimport WrelaTargets.Isa.Simt\n",
        "import Foo\u{03F6}Bar\nimport WrelaTargets.Isa.Simt\n",
        "import all?Bar\nimport WrelaTargets.Isa.Simt\n",
    ] {
        assert!(parse_lean_header_imports(malicious).is_err());
        assert!(collect_target_imports_from_sources(malicious, None).is_err());
    }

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
        fs::write(repo.join(shadowing_rel), "-- shadowing config\n").unwrap();

        assert!(matches!(
            compute_core_kernel_identity(&repo),
            Err(KernelIdError::ShadowingConfigRejected { ref rel_path, .. }) if rel_path == shadowing_rel
        ));
        assert!(matches!(
            compute_runtime_identity(&repo),
            Err(KernelIdError::ShadowingConfigRejected { ref rel_path, .. }) if rel_path == shadowing_rel
        ));

        let _ = fs::remove_dir_all(&repo);
    }
}
