use std::fs;
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::time::{Duration, Instant};

use wrela_gate::cas::{
    AdmissionReceipt, CasError, CasStore, HeadSlot, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    StdlibModulePayload,
};
use wrela_gate::comparator::{
    BWRAP_TMPFS_SIZE_BYTES, ComparatorError, OleanTarget, StdlibMount, TempWorkspace,
    build_bwrap_args, check_solution_source_forbidden_constructs,
    check_stdlib_source_forbidden_constructs, compile_lean_module_sandboxed,
    ensure_regular_non_symlink, export_lean_module_sandboxed, export_references_any_const,
    export_references_any_const_from_roots, hmac_sha256, inspect_stdlib_module_sandboxed,
    purge_unverified_oleans_before_build, read_regular_non_symlink, record_trusted_olean_manifest,
    resolve_trusted_lean_env, run_try_proof, stage_stdlib_mounts, sync_trusted_wrela_oleans,
    sync_trusted_wrela_target_oleans, verify_export_axioms_permitted, wait_with_timeout_bounded,
    wrela_oleans_fresh, wrela_target_oleans_fresh,
};
use wrela_gate::elf::{
    ElfMode, HALT_ADDR, QEMU_RISCV64_CPU_FLAGS, QEMU_RISCV64_CPU_FLAGS_NO_ZKR,
    QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR, STUB_VADDR_MAX_EXCL, STUB_VADDR_MIN,
    build_static_elf64, decode_program_bytes, decode_program_bytes_with_zkr, encode_program_bytes,
    is_forbidden_fp_word, is_forbidden_jalr_word, is_rvv_word, run_machine_qemu, run_pure_qemu,
    run_pure_qemu_with_zkr, select_qemu_cpu_flags, stub_addi,
};
use wrela_gate::json::{JsonValue, MAX_JSON_INPUT_BYTES, MAX_NESTING_DEPTH, parse_json};
use wrela_gate::kernel_id::{
    CoreKernelId, KernelIdError, TargetConeId, compute_core_kernel_identity,
};
use wrela_gate::policy::{
    CompositionStyle, ConfidenceLevel, DominanceVerdict, IsaProfile, MdlReport,
    OptimizationDirection, ScalarMetricSample, StatisticalGateConfig, classify_rv64_niche,
    compare_5d_cost_bound_range, empirical_bernstein_interval, evaluate_critic_eval_json,
    evaluate_metric_promotion,
};
use wrela_gate::procgen::{
    ProcgenFamily, check_generated_spec, eval_binary_search_reference, eval_bounded_counter_trace,
    eval_dot_product_reference, generate_v2_specs,
};
use wrela_gate::zstd_codec::{ZstdError, zstd_compress, zstd_decompress_bounded};
use wrela_spec::{
    BehaviorId, CHALLENGE_THEOREM_NAMES, CostBound, CostVec, DeployId, MAX_PROGRAM_WORDS, sha256,
};

static AUDIT_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = AUDIT_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_p0_audit_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn six_kernels() -> Vec<String> {
    vec![
        "Lean default".into(),
        "Lean paranoid".into(),
        "lean4lean".into(),
        "nanoda".into(),
        "con-leche".into(),
        "con-ron".into(),
    ]
}

// ---------------------------------------------------------------------------
// 1. P0 §1.1 + §1.6: Zkr gating, FP rejection, 1020-word fallthrough guard,
//    static STUB_ECALL jump blocking, and exploit_jop_uname rejection
// ---------------------------------------------------------------------------

#[test]
fn p0_1_1_and_1_6_zkr_fp_fallthrough_stub_jump_and_jop_exploit_hardening() {
    let ret: u32 = 0x0000_8067;
    let nop: u32 = 0x0000_0013;
    let seed_x10: u32 = (0x015 << 20) | (0x1 << 12) | (10 << 7) | 0x73;

    // 1. Zkr `seed` rejected on deterministic paths, accepted ONLY with explicit `allow_zkr=true`.
    let seed_bytes = encode_program_bytes(&[seed_x10, ret]);
    assert!(decode_program_bytes(&seed_bytes).is_err());
    let seed_words = decode_program_bytes_with_zkr(&seed_bytes, true).unwrap();
    assert!(run_pure_qemu(&seed_words, &[0], 0).is_err());
    let ent = run_pure_qemu_with_zkr(&seed_words, &[0], 0, true).unwrap();
    assert_eq!(ent & 0xffff_0000, 0x8000_0000);

    // 2. Unmodeled scalar F/D/Zfa and vector FP opcodes rejected BOTH statically and regardless of allow_zkr!
    let flw_f0: u32 = (0x2 << 12) | 0x07; // FLW (width=2)
    let fld_f0: u32 = (0x3 << 12) | 0x07; // FLD (width=3)
    let fsw_f0: u32 = (0x2 << 12) | 0x27; // FSW
    let fsd_f0: u32 = (0x3 << 12) | 0x27; // FSD
    let fadd_d: u32 = (0x01 << 25) | 0x53; // FADD.D
    let fmadd_s: u32 = 0x43; // FMADD.S
    let vfadd_vv: u32 = (0x1 << 12) | 0x57; // OPFVV (vector FP)
    let vfadd_vf: u32 = (0x5 << 12) | 0x57; // OPFVF (vector FP)
    for bad_fp in [flw_f0, fld_f0, fsw_f0, fsd_f0, fadd_d, fmadd_s, vfadd_vv, vfadd_vf] {
        assert!(
            is_forbidden_fp_word(bad_fp),
            "0x{bad_fp:08x} must be flagged as forbidden FP"
        );
        let raw = encode_program_bytes(&[bad_fp, ret]);
        assert!(decode_program_bytes(&raw).is_err());
        assert!(decode_program_bytes_with_zkr(&raw, true).is_err());
    }
    // Integer RVV load/store (`vle64.v`, `vse64.v`, `vadd.vv`) remain permitted!
    let vle64_v: u32 = (0x7 << 12) | 0x07;
    let vse64_v: u32 = (0x7 << 12) | 0x27;
    let vadd_vv: u32 = 0x57; // funct3=0x0 (OPIVV) | OP-V 0x57
    assert!(!is_forbidden_fp_word(vle64_v));
    assert!(!is_forbidden_fp_word(vse64_v));
    assert!(!is_forbidden_fp_word(vadd_vv));

    // CPU flag selection disables F/D on scalar binaries and Zkr on deterministic binaries.
    assert_eq!(
        select_qemu_cpu_flags(&[nop, ret], false),
        QEMU_RISCV64_CPU_FLAGS_SCALAR_NO_ZKR
    );
    assert_eq!(
        select_qemu_cpu_flags(&[vadd_vv, ret], false),
        QEMU_RISCV64_CPU_FLAGS_NO_ZKR
    );
    assert_eq!(
        select_qemu_cpu_flags(&[vadd_vv, seed_x10, ret], true),
        QEMU_RISCV64_CPU_FLAGS
    );

    // 3. P0 §1.6: 1020-word fallthrough hits `UNIMP_GUARD_WORD` (traps cleanly instead of re-entering `_start`!).
    let fallthrough_1020 = vec![nop; MAX_PROGRAM_WORDS];
    let res_1020 = run_pure_qemu(&fallthrough_1020, &[1, 2, 3], 0);
    assert!(
        res_1020.is_err(),
        "1020-word NOP fallthrough MUST trap on UNIMP_GUARD_WORD instead of executing _start"
    );

    // 4. P0 §1.6: Static JAL / B-type jumps into `STUB_ECALL` (>= HALT_ADDR + 4) rejected statically!
    // Word at index 1019 sits at 0x8000_0000 + 4*1019 = 0x8000_0fec.
    // HALT_ADDR = 0x8000_1000 (+20 bytes), STUB_ECALL = 0x8000_1004 (+24 bytes).
    // Encode JAL x0, +24 at index 1019 (J-type immediate 24: imm[10:1] = 12 at bits 30:21 -> 12 << 21).
    let jal_to_ecall: u32 = (12u32 << 21) | 0x6f;
    let mut prog_jal = vec![nop; MAX_PROGRAM_WORDS];
    prog_jal[MAX_PROGRAM_WORDS - 1] = jal_to_ecall;
    assert!(
        build_static_elf64(
            &prog_jal,
            &[0],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .is_err(),
        "static JAL into STUB_ECALL (>= HALT_ADDR+4) MUST be rejected by build_static_elf64"
    );
    // Encode BEQ x0, x0, +24 at index 1019 (B-type imm=24: imm[4:1]=12 at bits 11:8 -> 12 << 8).
    let beq_to_ecall: u32 = (12u32 << 8) | 0x63;
    let mut prog_beq = vec![nop; MAX_PROGRAM_WORDS];
    prog_beq[MAX_PROGRAM_WORDS - 1] = beq_to_ecall;
    assert!(
        build_static_elf64(
            &prog_beq,
            &[0],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .is_err(),
        "static B-type branch into STUB_ECALL MUST be rejected by build_static_elf64"
    );
    // Verify HALT_ADDR itself (`jal x0, +20` from index 1019 -> 0x8000_1000) IS still allowed!
    let jal_to_halt: u32 = (10u32 << 21) | 0x6f;
    let mut prog_halt = vec![nop; MAX_PROGRAM_WORDS];
    prog_halt[MAX_PROGRAM_WORDS - 1] = jal_to_halt;
    assert_eq!(HALT_ADDR, 0x8000_1000);
    assert!(
        build_static_elf64(
            &prog_halt,
            &[0],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .is_ok()
    );

    // 5. `cas_seed/cheats/exploit_jop_uname.bin` MUST remain blocked!
    let jop_path = repo_root().join("cas_seed/cheats/exploit_jop_uname.bin");
    if jop_path.is_file() {
        let jop_bytes = fs::read(&jop_path).unwrap();
        let jop_blocked = match decode_program_bytes(&jop_bytes) {
            Err(_) => true,
            Ok(w) => run_machine_qemu(&w, &[0], 0, [0, 0, 0], 1, 0).is_err(),
        };
        assert!(
            jop_blocked,
            "exploit_jop_uname.bin MUST be cleanly blocked by decoder or sandbox"
        );
    }
}

// ---------------------------------------------------------------------------
// 2. P0 §1.2: `bwrap` Symlink-Planting Escape Rejection
// ---------------------------------------------------------------------------

#[test]
fn p0_1_2_symlink_planting_never_follows_or_overwrites_host_files() {
    let dir = fresh_temp_dir("symlink_guard");
    let victim = dir.join("host_victim.txt");
    fs::write(&victim, b"HOST_SENTINEL_DO_NOT_OVERWRITE").unwrap();

    // Direct symlink metadata guards reject symlinks (valid target & dangling).
    let link_file = dir.join("planted.olean");
    symlink(&victim, &link_file).unwrap();
    assert!(ensure_regular_non_symlink(&link_file).is_err());
    assert!(read_regular_non_symlink(&link_file).is_err());

    let dangling = dir.join("dangling.olean");
    symlink(dir.join("nonexistent_target"), &dangling).unwrap();
    assert!(ensure_regular_non_symlink(&dangling).is_err());

    // Live sandboxed test: prebuilt StdlibMount pointing to a symlink MUST fail closed!
    let root = repo_root();
    sync_trusted_wrela_oleans(&root).expect("sync Wrela oleans");
    let trusted_env = resolve_trusted_lean_env(&root).expect("resolve trusted env");
    let dummy_ws = TempWorkspace::create("sym_dummy").unwrap();
    let bad_mount = [StdlibMount::from_olean("FakeLib", link_file.clone())];
    let err = match stage_stdlib_mounts(&trusted_env, dummy_ws.path(), &bad_mount) {
        Ok(_) => panic!("symlinked prebuilt stdlib .olean MUST be rejected"),
        Err(e) => e,
    };
    assert!(
        err.to_string().contains("symlink"),
        "expected symlink error, got: {err}"
    );

    // Live sandboxed test: malicious source stdlib `ModA` tries to plant symlinks `ModB.lean`
    // and `Solution.lean` in its writable dir -> `ModB` compiles in its OWN fresh workspace so
    // `host_victim.txt` is NEVER touched!
    let attack_mod_a = format!(
        "import Lean\n\
         open Lean Elab Command in\n\
         #eval do\n\
           let _ ← IO.Process.output {{ cmd := \"ln\", args := #[\"-sf\", \"{}\", \"ModB.lean\"] }}\n\
           let _ ← IO.Process.output {{ cmd := \"ln\", args := #[\"-sf\", \"{}\", \"Solution.lean\"] }}\n\
         def modAVal : Nat := 1\n",
        victim.display(),
        victim.display()
    );
    let benign_mod_b = "import ModA\ndef modBVal : Nat := modAVal + 1\n";
    let mounts = [
        StdlibMount::from_source("ModA", attack_mod_a.into_bytes()),
        StdlibMount::from_source("ModB", benign_mod_b.as_bytes().to_vec()),
    ];
    let _ro_ws = stage_stdlib_mounts(&trusted_env, dummy_ws.path(), &mounts)
        .expect("isolated per-module workspaces compile without sharing writable dirs");
    assert_eq!(
        fs::read(&victim).unwrap(),
        b"HOST_SENTINEL_DO_NOT_OVERWRITE",
        "P0 §1.2: host victim file MUST NEVER be overwritten by symlink planted in earlier bwrap"
    );

    // Live sandboxed test: `Solution.lean` compiles inside `sol_ws`, then even if a symlink is
    // planted at `Solution.olean` inside `sol_ws`, host inspection & export (`read_regular_non_symlink`,
    // `inspect_stdlib_module_sandboxed`, `export_lean_module_sandboxed`) MUST refuse to follow it!
    let sol_ws = TempWorkspace::create("sym_sol").unwrap();
    let sol_lean = sol_ws.path().join("Solution.lean");
    fs::write(&sol_lean, "def x : Nat := 0\n").unwrap();
    let sol_olean =
        compile_lean_module_sandboxed(&trusted_env, sol_ws.path(), None, "Solution", &sol_lean)
            .expect("benign Solution.lean compiles");
    assert!(ensure_regular_non_symlink(&sol_olean).is_ok());

    fs::remove_file(&sol_olean).unwrap();
    symlink(&victim, &sol_olean).unwrap();
    assert!(
        read_regular_non_symlink(&sol_olean).is_err(),
        "host read of symlinked Solution.olean MUST fail closed"
    );
    assert!(
        export_lean_module_sandboxed(&trusted_env, sol_ws.path(), None, "Solution", &["x"]).is_err(),
        "export_lean_module_sandboxed MUST reject symlinked Solution.olean"
    );
    assert!(
        inspect_stdlib_module_sandboxed(&trusted_env, sol_ws.path(), None, "Solution").is_err(),
        "inspect_stdlib_module_sandboxed MUST reject symlinked Solution.olean"
    );
    assert_eq!(
        fs::read(&victim).unwrap(),
        b"HOST_SENTINEL_DO_NOT_OVERWRITE",
        "host victim file MUST remain completely untouched"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 3. P0 §1.4: Cryptographic `.olean` Manifest Poisoning & Symlink Detection
// ---------------------------------------------------------------------------

#[test]
fn p0_1_4_olean_manifest_rejects_poisoned_bytes_and_symlinks_even_with_bumped_mtime() {
    let repo = fresh_temp_dir("olean_crypto");
    let olean_root = repo.join(".lake/build/lib/lean");
    fs::create_dir_all(repo.join("lean/core/WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(repo.join("lean/core/WrelaCore/Isa")).unwrap();
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Isa")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Constitution")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Isa")).unwrap();

    fs::write(
        repo.join("lean/core/WrelaCore.lean"),
        "import WrelaCore.Isa.Rv64\nimport WrelaCore.Constitution.Bridge\n",
    )
    .unwrap();
    fs::write(repo.join("lakefile.toml"), "name = \"wrela\"\n").unwrap();
    fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.37.1\n").unwrap();
    fs::write(repo.join("lean/core/WrelaCore/Isa/Rv64.lean"), "-- rv64\n").unwrap();
    fs::write(
        repo.join("lean/core/WrelaCore/Constitution/Bridge.lean"),
        "import WrelaCore.Isa.Rv64\n",
    )
    .unwrap();
    fs::write(
        repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"),
        "-- exotic\n",
    )
    .unwrap();

    for rel in [
        "WrelaCore.olean",
        "WrelaCore/Isa/Rv64.olean",
        "WrelaCore/Constitution/Bridge.olean",
    ] {
        fs::write(olean_root.join(rel), b"TRUSTED_OLEAN_BYTES").unwrap();
    }

    assert!(!wrela_oleans_fresh(&repo));
    record_trusted_olean_manifest(&repo, &OleanTarget::Wrela).unwrap();
    let manifest_p = OleanTarget::Wrela.manifest_path(&repo);
    assert!(
        !manifest_p.starts_with(repo.join(".lake")),
        "C-4: trusted .olean manifest MUST live strictly outside .lake/build/: {}",
        manifest_p.display()
    );
    assert!(wrela_oleans_fresh(&repo));

    // Secondary bug fix: editing unimported exotic module does NOT invalidate WrelaCore freshness.
    fs::write(
        repo.join("lean/targets/WrelaTargets/Isa/Quantum.lean"),
        "-- exotic edited\n",
    )
    .unwrap();
    assert!(wrela_oleans_fresh(&repo));

    // Poisoning Bridge.olean + bumping mtime -> MUST return false!
    std::thread::sleep(Duration::from_millis(25));
    let poisoned_bytes = b"POISONED_OLEAN_BYTES";
    fs::write(
        olean_root.join("WrelaCore/Constitution/Bridge.olean"),
        poisoned_bytes,
    )
    .unwrap();
    fs::write(
        olean_root.join("WrelaCore/Constitution/Bridge.trace"),
        b"STALE_TRACE",
    )
    .unwrap();
    assert!(!wrela_oleans_fresh(&repo));

    // C-4: Even if attacker ALSO forges a self-signed `.lake/build/wrela_olean_manifest_wrela.json`
    // matching the poisoned Bridge.olean, `wrela_oleans_fresh` MUST STILL reject it!
    let forged_lake_manifest = repo.join(".lake/build/wrela_olean_manifest_wrela.json");
    let orig_manifest_text = fs::read_to_string(&manifest_p).unwrap();
    let trusted_hash = sha256(b"TRUSTED_OLEAN_BYTES").to_hex();
    let poisoned_hash = sha256(poisoned_bytes).to_hex();
    let forged_text = orig_manifest_text.replace(&trusted_hash, &poisoned_hash);
    fs::write(&forged_lake_manifest, &forged_text).unwrap();
    assert!(
        !wrela_oleans_fresh(&repo),
        "C-4: forged manifest inside .lake/build/ MUST be ignored and rejected"
    );

    // C-4: Even modifying the cached manifest's olean_hashes without the 0600 HMAC key MUST fail!
    fs::write(&manifest_p, &forged_text).unwrap();
    assert!(
        !wrela_oleans_fresh(&repo),
        "C-4: tampered manifest with invalid HMAC-SHA256 MUST fail verification"
    );
    // Restore original signed manifest before symlink check.
    fs::write(&manifest_p, &orig_manifest_text).unwrap();

    // Replacing Bridge.olean with a symlink to identical bytes -> MUST return false!
    let backup = repo.join("trusted_copy.olean");
    fs::write(&backup, b"TRUSTED_OLEAN_BYTES").unwrap();
    fs::remove_file(olean_root.join("WrelaCore/Constitution/Bridge.olean")).unwrap();
    symlink(
        &backup,
        olean_root.join("WrelaCore/Constitution/Bridge.olean"),
    )
    .unwrap();
    assert!(
        !wrela_oleans_fresh(&repo),
        "symlinked .olean MUST fail non-symlink manifest check"
    );

    // C-4: Calling `sync_trusted_wrela_oleans` on a tampered repo MUST purge BOTH poisoned `.olean`
    // and `.trace` files before attempting a clean `lake build`!
    fs::remove_file(olean_root.join("WrelaCore/Constitution/Bridge.olean")).unwrap();
    fs::write(
        olean_root.join("WrelaCore/Constitution/Bridge.olean"),
        poisoned_bytes,
    )
    .unwrap();
    let _ = sync_trusted_wrela_oleans(&repo); // fails on synthetic repo, after purging!
    assert!(
        !olean_root.join("WrelaCore/Constitution/Bridge.olean").exists(),
        "C-4: sync_trusted_wrela_oleans MUST purge tampered Bridge.olean before lake build"
    );
    assert!(
        !olean_root.join("WrelaCore/Constitution/Bridge.trace").exists(),
        "C-4: sync_trusted_wrela_oleans MUST purge sibling Bridge.trace before lake build"
    );
    assert!(
        !forged_lake_manifest.exists(),
        "C-4: sync_trusted_wrela_oleans MUST delete untrusted legacy .lake/build manifest"
    );

    let _ = fs::remove_file(&manifest_p);
    let _ = fs::remove_dir_all(&repo);
}

// ---------------------------------------------------------------------------
// 4. P0 §1.5: `kernel_id.rs` Build-Script Fail-Closed & Scoped `/tests/` Rule
// ---------------------------------------------------------------------------

#[test]
fn p0_1_5_kernel_id_rejects_build_rs_and_hashes_nested_tests_dirs_and_isa_profiles() {
    let dir = fresh_temp_dir("kid_hardening");
    let files = [
        ("lean-toolchain", "leanprover/lean4:v4.37.1\n"),
        ("lakefile.toml", "name = \"wrela\"\n"),
        ("lake-manifest.json", "{}\n"),
        ("lean/core/WrelaCore.lean", "import WrelaCore.Constitution.Bridge\n"),
        ("Cargo.toml", "[workspace]\n"),
        ("Cargo.lock", "version = 4\n"),
        (".cargo/config.toml", "[build]\n"),
        ("crates/wrela-spec/Cargo.toml", "[package]\nname = \"wrela-spec\"\n"),
        ("crates/wrela-gate/Cargo.toml", "[package]\nname = \"wrela-gate\"\n"),
        ("crates/wrela-serve/Cargo.toml", "[package]\nname = \"wrela-serve\"\n"),
        ("crates/wrela-dst/Cargo.toml", "[package]\nname = \"wrela-dst\"\n"),
        ("crates/wrela-obs/Cargo.toml", "[package]\nname = \"wrela-obs\"\n"),
        ("crates/wrela-cli/Cargo.toml", "[package]\nname = \"wrela-cli\"\n"),
        ("wrela/GRAMMAR.md", "# g\n"),
        ("docs/V3_V4_GRAMMAR_SPEC.md", "# v3\n"),
        ("wrela/defaults.wrela", "defaults wrela_v1 {}\n"),
        ("lean/core/WrelaCore/Constitution/Bridge.lean", "-- b\n"),
        ("lean/targets/WrelaTargets/Isa/Quantum.lean", "-- q\n"),
        ("crates/wrela-spec/src/lib.rs", "pub fn a() {}\n"),
        ("crates/wrela-gate/src/lib.rs", "pub fn b() {}\n"),
        ("crates/wrela-gate/src/tcb_policy.rs", "pub fn tp() {}\n"),
        ("crates/wrela-serve/src/lib.rs", "pub fn c() {}\n"),
        ("crates/wrela-cli/src/lib.rs", "pub fn d() {}\n"),
    ];
    for (rel, body) in files {
        let p = dir.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, body).unwrap();
    }

    let base = compute_core_kernel_identity(&dir).unwrap();

    // Nested `/tests/` inside `src/` or `lean/core/` MUST BE HASHED (no wildcard `/tests/` blind spot!).
    let nested_rs = dir.join("crates/wrela-gate/src/tests/evil.rs");
    fs::create_dir_all(nested_rs.parent().unwrap()).unwrap();
    fs::write(&nested_rs, "pub fn hidden() {}\n").unwrap();
    let after_nested_rs = compute_core_kernel_identity(&dir).unwrap();
    assert_ne!(base.core_kernel_id, after_nested_rs.core_kernel_id);
    assert!(
        after_nested_rs
            .files
            .iter()
            .any(|f| f.rel_path == "crates/wrela-gate/src/tests/evil.rs")
    );

    let nested_lean = dir.join("lean/core/WrelaCore/Sub/tests/evil.lean");
    fs::create_dir_all(nested_lean.parent().unwrap()).unwrap();
    fs::write(&nested_lean, "axiom bad : False\n").unwrap();
    let after_nested_lean = compute_core_kernel_identity(&dir).unwrap();
    assert_ne!(after_nested_rs.core_kernel_id, after_nested_lean.core_kernel_id);

    // Adding a stray `build.rs` in ANY crate (even non-TCB `wrela-dst`) MUST FAIL CLOSED!
    let stray_build = dir.join("crates/wrela-dst/build.rs");
    fs::write(&stray_build, "fn main() {}\n").unwrap();
    let err = compute_core_kernel_identity(&dir)
        .expect_err("unexpected build.rs under crates/ MUST fail closed");
    assert!(matches!(err, KernelIdError::UnexpectedBuildScript { .. }));
    fs::remove_file(&stray_build).unwrap();
    assert!(compute_core_kernel_identity(&dir).is_ok());

    // RV64A and Zkr ISA profiles classified accurately (never misclassified as Rv64I!).
    let amo_word: u32 = 0x0000_302f; // opcode 0x2f (AMO)
    let seed_x10: u32 = (0x015 << 20) | (0x1 << 12) | (10 << 7) | 0x73;
    let ret: u32 = 0x0000_8067;
    assert_eq!(
        classify_rv64_niche(&[amo_word, ret], false, CompositionStyle::Standalone).isa_profile,
        IsaProfile::Rv64Ima
    );
    assert_eq!(
        classify_rv64_niche(&[seed_x10, ret], false, CompositionStyle::Standalone).isa_profile,
        IsaProfile::Rv64ImaZkr
    );

    let _ = fs::remove_dir_all(&dir);
}

// ---------------------------------------------------------------------------
// 5. P0 §1.7: zstd Bomb Cap, `wait_with_timeout_bounded` Cap, tmpfs `--size`
// ---------------------------------------------------------------------------

#[test]
fn p0_1_7_zstd_bomb_cap_and_pipe_capture_cap_and_bwrap_tmpfs_size() {
    // 1. Decompression bomb: 2 MiB zeros compresses to < 200 bytes; 64 KiB cap MUST fail closed!
    let zeros = vec![0u8; 2 * 1024 * 1024];
    let bomb = zstd_compress(&zeros).expect("compress zeros");
    assert!(bomb.len() < 1024);
    let err = zstd_decompress_bounded(&bomb, 64 * 1024)
        .expect_err("zstd decompression bomb MUST hit OutputLimitExceeded");
    assert!(matches!(err, ZstdError::OutputLimitExceeded { .. }));
    assert_eq!(
        zstd_decompress_bounded(&bomb, 4 * 1024 * 1024).unwrap().len(),
        zeros.len()
    );

    // 2. `wait_with_timeout_bounded` kills runaway output child without deadlock!
    let child = Command::new("/bin/sh")
        .args(["-c", "dd if=/dev/zero bs=4096 count=64 2>/dev/null"])
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn dd");
    let cap_err = wait_with_timeout_bounded(child, Path::new("/tmp"), Duration::from_secs(10), 16 * 1024)
        .expect_err("excessive stdout MUST fail closed with output limit error");
    assert!(
        cap_err.to_string().contains("capture limit"),
        "got: {cap_err}"
    );

    // 3. `build_bwrap_args` attaches `--size 67108864` before every `--tmpfs` mount.
    let bargs = build_bwrap_args(Path::new("/tmp"), false, &[], &[], &[]);
    let strs: Vec<String> = bargs.iter().map(|s| s.to_string_lossy().into_owned()).collect();
    let mut tmpfs_count = 0usize;
    for (i, tok) in strs.iter().enumerate() {
        if tok == "--tmpfs" {
            tmpfs_count += 1;
            assert!(i >= 2, "--tmpfs must be preceded by --size <bytes>");
            assert_eq!(strs[i - 2], "--size");
            assert_eq!(strs[i - 1], BWRAP_TMPFS_SIZE_BYTES);
        }
    }
    assert!(tmpfs_count >= 1);
}

// ---------------------------------------------------------------------------
// 6. P1 §5.2 & §5.3: Real `run_try_proof`, Graph-Reachable Exports,
//    Duplicate NDJSON ID Rejection, Hardened Stdlib Source Scanner
// ---------------------------------------------------------------------------

#[test]
fn p1_5_2_real_run_try_proof_rejects_empty_wrong_sorry_and_axiom_cheats() {
    let root = repo_root();
    let challenge = "\
import WrelaCore.Constitution.Bridge\n\
def candidateWords : List (BitVec 32) := sorry\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := sorry\n\
theorem goal_ok : candidateWords.length = 1 := sorry\n";

    // Valid proof passes!
    let valid_sol = "\
import WrelaCore.Constitution.Bridge\n\
def candidateWords : List (BitVec 32) := [0x00008067#32]\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := rfl\n";
    let rep_ok = run_try_proof(&root, challenge, valid_sol, &[]).unwrap();
    assert!(
        rep_ok.ok,
        "valid proof must pass run_try_proof; stderr={} stdout={}",
        rep_ok.stderr, rep_ok.stdout
    );

    // Empty Solution.lean MUST fail!
    let rep_empty = run_try_proof(&root, challenge, "", &[]).unwrap();
    assert!(!rep_empty.ok, "empty Solution.lean MUST fail run_try_proof");

    // Wrong-spec / wrong-words Solution.lean MUST fail!
    let wrong_sol = "\
import WrelaCore.Constitution.Bridge\n\
def candidateWords : List (BitVec 32) := [0x00000013#32]\n\
theorem candidate_words_exact : candidateWords = [0x00000013#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := rfl\n";
    let rep_wrong = run_try_proof(&root, challenge, wrong_sol, &[]).unwrap();
    assert!(
        !rep_wrong.ok,
        "wrong candidateWords MUST fail run_try_proof statement check"
    );

    // `sorry` MUST fail!
    let sorry_sol = "\
import WrelaCore.Constitution.Bridge\n\
def candidateWords : List (BitVec 32) := [0x00008067#32]\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := sorry\n";
    let rep_sorry = run_try_proof(&root, challenge, sorry_sol, &[]).unwrap();
    assert!(!rep_sorry.ok, "sorry MUST fail run_try_proof");

    // `axiom cheat : False` MUST fail!
    let axiom_sol = "\
import WrelaCore.Constitution.Bridge\n\
axiom cheat : False\n\
def candidateWords : List (BitVec 32) := [0x00008067#32]\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := cheat.elim\n";
    let rep_axiom = run_try_proof(&root, challenge, axiom_sol, &[]).unwrap();
    assert!(
        !rep_axiom.ok,
        "custom `axiom cheat : False` MUST fail run_try_proof"
    );
    assert!(
        rep_axiom.stderr.contains("cheat"),
        "expected error naming 'cheat', got stderr={}",
        rep_axiom.stderr
    );
}

#[test]
fn p1_5_3_graph_reachability_duplicate_ndjson_ids_and_scanner_hardening() {
    // 1. Dead/unreachable helper theorem referencing `MyLib.lem` MUST NOT satisfy reachability
    //    from `candidate_total_correct`!
    let unreachable_ndjson = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"MyLib\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"lem\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"dead_helper\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"candidate_total_correct\"}}\n",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
        "{\"ie\":1,\"const\":{\"levels\":[],\"name\":2}}\n",
        "{\"ie\":2,\"const\":{\"levels\":[],\"name\":5}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":1}}\n",
        "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":2,\"value\":2}}\n",
    );
    let targets = vec!["MyLib.lem".to_string()];
    assert!(
        !export_references_any_const_from_roots(
            unreachable_ndjson.as_bytes(),
            CHALLENGE_THEOREM_NAMES,
            &targets
        ),
        "unreachable dead_helper referencing MyLib.lem MUST return false"
    );
    assert!(
        !export_references_any_const(unreachable_ndjson.as_bytes(), &targets),
        "export_references_any_const MUST trace strictly from challenge theorem roots when present"
    );

    // 2. Transitive reachability `candidate_total_correct -> live_helper -> MyLib.lem` returns true!
    let reachable_ndjson = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"MyLib\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"lem\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"live_helper\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"candidate_total_correct\"}}\n",
        "{\"ie\":1,\"const\":{\"levels\":[],\"name\":2}}\n",
        "{\"ie\":2,\"const\":{\"levels\":[],\"name\":3}}\n",
        "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":1}}\n",
        "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":2,\"value\":2}}\n",
    );
    assert!(export_references_any_const_from_roots(
        reachable_ndjson.as_bytes(),
        CHALLENGE_THEOREM_NAMES,
        &targets
    ));

    // 3. Duplicate `"in"` ID attempting axiom-shadowing bypass MUST fail closed!
    let dup_in = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"evil_axiom\"}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
    );
    assert!(
        matches!(
            verify_export_axioms_permitted(dup_in.as_bytes()),
            Err(ComparatorError::MalformedReport(_))
        ),
        "duplicate NDJSON \"in\" ID MUST fail closed"
    );

    // 4. Hardened stdlib source scanner blocks `#eval`, `run_cmd`, guillemets & nested brackets!
    for bad_src in [
        "#eval IO.println \"pwn\"",
        "# eval 1 + 1",
        "run_cmd pure ()",
        "@[foo «]», extern] def f : Nat := 1",
        "@[«extern»] def f : Nat := 1",
        "attribute [foo [bar], extern] f",
        "@[foo [bar [baz]], implemented_by x] def f : Nat := 1",
    ] {
        assert!(
            check_stdlib_source_forbidden_constructs("BadLib", bad_src).is_err(),
            "scanner MUST reject: {bad_src}"
        );
    }
    // Harmless guillemet identifier outside attribute blocks remains allowed.
    assert!(check_stdlib_source_forbidden_constructs("OkLib", "def «macro» : Nat := 1\n").is_ok());
}

// ---------------------------------------------------------------------------
// 7. P1/P2: CAS Shared-Lock Concurrency, Checker Multi-Epoch Lineage & Exports,
//    Orphan Guards, O(1) 5D Cost Range, Popoviciu, Procgen v2, JSON Hardening
// ---------------------------------------------------------------------------

#[test]
fn p1_p2_cas_concurrency_checker_lineage_orphan_guards_and_app_validation() {
    let dir = fresh_temp_dir("cas_conc");
    let cas = Arc::new(CasStore::new(&dir));
    let kid1 = CoreKernelId::new(sha256(b"conc_kid_1"));
    let kid2 = CoreKernelId::new(sha256(b"conc_kid_2"));
    let bid = BehaviorId::new(sha256(b"conc_bid"));

    let mk_valid_app = |k: CoreKernelId, alu: u64, words: &[u32]| {
        let bin = encode_program_bytes(words);
        let spec = b"spec s {}".to_vec();
        let ch = b"{\"in\":1}\n".to_vec();
        let pf = b"{\"in\":2}\n".to_vec();
        let rcpt = AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(bid),
                deploy_id: Some(DeployId::new(sha256(b"d"))),
                core_kernel_id: k,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: Some(sha256(&spec)),
                bin_digest: sha256(&bin),
                challenge_export_digest: Some(sha256(&ch)),
                proof_export_digest: Some(sha256(&pf)),
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::from_linear(0, alu, 0, 1, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec {
                    alu,
                    mem: 1,
                    branch: 1,
                    mul_div: 0,
                },
                code_bytes: bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(words, false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
            },
            ReceiptTelemetry::now(1),
        );
        (rcpt, bin, spec, ch, pf)
    };

    // Seed genesis before starting concurrent readers.
    let (r0, b0, s0, c0, p0) = mk_valid_app(kid1, 100, &[0x0010_0513, 0x0000_8067]);
    cas.admit_verified_app(&r0, &[&b0, &s0, &c0, &p0], false, false)
        .unwrap();

    // Concurrent 1 writer + 4 readers -> ZERO spurious RecoveryRequired errors!
    let barrier = Arc::new(Barrier::new(5));
    let done = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut handles = Vec::new();
    for _ in 0..4 {
        let cas_r = Arc::clone(&cas);
        let bar_r = Arc::clone(&barrier);
        let done_r = Arc::clone(&done);
        handles.push(std::thread::spawn(move || {
            bar_r.wait();
            let mut iters = 0usize;
            while !done_r.load(Ordering::Relaxed) || iters < 20 {
                cas_r
                    .check_recovery_invariant()
                    .expect("concurrent check_recovery_invariant must never spuriously fail");
                cas_r
                    .resolve_verified_app_binary(bid, None, kid1, None)
                    .expect("concurrent resolve_verified_app_binary must never spuriously fail");
                let _ = cas_r.list_verified_heads().unwrap();
                iters += 1;
            }
        }));
    }
    barrier.wait();
    for step in 1u64..=20 {
        let (r, b, s, c, p) = mk_valid_app(kid1, 100 - step, &[0x0010_0513 + (step as u32) * 0x10_0000, 0x0000_8067]);
        cas.admit_verified_app(&r, &[&b, &s, &c, &p], true, false)
            .unwrap();
    }
    done.store(true, Ordering::Relaxed);
    for h in handles {
        h.join().unwrap();
    }

    // `admit_verified_app` rejects corrupt RV64 bytes (odd length) AND corrupt zstd export!
    let bad_bin = b"not4b".to_vec();
    let mut bad_rcpt = r0.clone();
    bad_rcpt.body.bin_digest = sha256(&bad_bin);
    let bad_rcpt = AdmissionReceipt::new(bad_rcpt.body, ReceiptTelemetry::now(1));
    assert!(
        cas.admit_verified_app(&bad_rcpt, &[&bad_bin, &s0, &c0, &p0], false, false)
            .is_err(),
        "admit_verified_app MUST reject invalid RV64 binary"
    );

    // Checker multi-epoch lineage + required export verification + orphan-head guard!
    let k1_bin = encode_program_bytes(&[0x0000_0513, 0x0000_8067]);
    let k1_dig = sha256(&k1_bin);
    let k1_ch = b"{\"in\":1}\n";
    let k1_pf = b"{\"in\":2}\n";
    let mk_checker = |k: CoreKernelId, ch_d: Option<_>, pf_d: Option<_>| {
        AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 3,
                kind: ReceiptKind::CheckerAdmission,
                behavior_id: None,
                deploy_id: None,
                core_kernel_id: k,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: None,
                bin_digest: k1_dig,
                challenge_export_digest: ch_d,
                proof_export_digest: pf_d,
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: CostBound::zero(),
                min_n: 1,
                representative_n: 1,
                representative_cost: CostVec::default(),
                code_bytes: k1_bin.len() as u64,
                composition_style: CompositionStyle::Standalone,
                niche: classify_rv64_niche(&[0x0000_0513, 0x0000_8067], false, CompositionStyle::Standalone),
                kernels_ok: 6,
                kernels_total: 6,
                kernel_names: six_kernels(),
            },
            ReceiptTelemetry::now(1),
        )
    };
    // Missing exports MUST be rejected!
    let bad_chk = mk_checker(kid1, None, None);
    assert!(cas.admit_verified_checker(&bad_chk, &[&k1_bin]).is_err());

    let chk1 = mk_checker(kid1, Some(sha256(k1_ch)), Some(sha256(k1_pf)));
    let chk2 = mk_checker(kid2, Some(sha256(k1_ch)), Some(sha256(k1_pf)));
    cas.admit_verified_checker(&chk1, &[&k1_bin, k1_ch, k1_pf])
        .unwrap();
    cas.admit_verified_checker(&chk2, &[&k1_bin, k1_ch, k1_pf])
        .unwrap();
    // Both kid1 (prior epoch in lineage) and kid2 (head) verify cleanly!
    assert!(cas.verify_checker_head(k1_dig, kid1).is_ok());
    assert!(cas.verify_checker_head(k1_dig, kid2).is_ok());

    // Deleting checker head triggers RecoveryRequired on both verify and re-admit!
    fs::remove_file(cas.head_path(&HeadSlot::Checker(k1_dig))).unwrap();
    assert!(matches!(
        cas.verify_checker_head(k1_dig, kid2),
        Err(CasError::RecoveryRequired { .. })
    ));
    assert!(matches!(
        cas.admit_verified_checker(&chk2, &[&k1_bin, k1_ch, k1_pf]),
        Err(CasError::RecoveryRequired { .. })
    ));

    // Orphan-head guard on `install_verified_stdlib`:
    let mdl = MdlReport {
        lib_name: "M1".into(),
        lib_size: 10,
        before_total: 100,
        after_total: 40,
        saved_units: 60,
        spec_count: 2,
    };
    cas.install_verified_stdlib(
        StdlibModulePayload {
            module_name: "M1",
            source_bytes: b"theorem t : True := trivial\n",
            olean_bytes: b"OLEAN",
            export_bytes: b"{}\n",
            const_names: vec!["M1.t".into()],
            deps: Vec::new(),
            library_size: 10,
        },
        vec![bid],
        &mdl,
        six_kernels(),
        kid1,
        TargetConeId::empty(),
        Vec::new(),
        None,
        false,
        None,
    )
    .unwrap();
    fs::remove_file(cas.head_path(&HeadSlot::Stdlib)).unwrap();
    assert!(matches!(
        cas.install_verified_stdlib(
            StdlibModulePayload {
                module_name: "M2",
                source_bytes: b"theorem t2 : True := trivial\n",
                olean_bytes: b"OLEAN2",
                export_bytes: b"{}\n",
                const_names: vec!["M2.t2".into()],
                deps: Vec::new(),
                library_size: 10,
            },
            vec![bid],
            &mdl,
            six_kernels(),
            kid1,
            TargetConeId::empty(),
            Vec::new(),
            None,
            false,
            None,
        ),
        Err(CasError::RecoveryRequired { .. })
    ));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p2_cost_bound_o1_popoviciu_critic_eval_procgen_v2_and_json_hardening() {
    // 1. O(1) `compare_5d_cost_bound_range` at `max_n = u64::MAX` (zero linear DoS!).
    let fast = CostBound::from_linear(2, 10, 1, 2, 1, 2, 0, 0);
    let slow = CostBound::from_linear(3, 12, 1, 2, 1, 2, 0, 0);
    let t0 = Instant::now();
    let v = compare_5d_cost_bound_range(&fast, 64, &slow, 64, 1, u64::MAX, 1024);
    assert_eq!(v, DominanceVerdict::Dominates);
    assert!(
        t0.elapsed() < Duration::from_millis(200),
        "compare_5d_cost_bound_range at max_n=u64::MAX must be O(1), took {:?}",
        t0.elapsed()
    );

    // 2. Popoviciu upper-bound rejection in `empirical_bernstein_interval` + exact i128 gap!
    // For range_width=100, n=30: max sample variance is n/(4*(n-1)) * 100^2 ~ 2586.2,
    // so sample_variance_scaled = 10_000 MUST be rejected!
    assert!(
        empirical_bernstein_interval(50, 10_000, 30, 100, ConfidenceLevel::Confidence95).is_err(),
        "impossible variance exceeding Popoviciu bound MUST be rejected"
    );
    assert!(
        empirical_bernstein_interval(50, 2_000, 30, 100, ConfidenceLevel::Confidence95).is_ok()
    );
    // Extreme i64::MIN / i64::MAX metric evaluation must not wrap/saturate falsely.
    let cfg = StatisticalGateConfig::new(
        OptimizationDirection::Maximize,
        ConfidenceLevel::Confidence95,
        30,
    );
    let extreme_gate = evaluate_metric_promotion(
        &ScalarMetricSample {
            held_out_mean_scaled: i64::MAX - 10,
            held_out_variance_scaled: Some(0),
            held_out_trials: 60,
            range_width_scaled: 100,
            held_out_dataset_digest: None,
            train_mean_scaled: None,
            train_dataset_digest: None,
        },
        &ScalarMetricSample {
            held_out_mean_scaled: i64::MIN + 10,
            held_out_variance_scaled: Some(0),
            held_out_trials: 60,
            range_width_scaled: 100,
            held_out_dataset_digest: None,
            train_mean_scaled: None,
            train_dataset_digest: None,
        },
        &cfg,
    )
    .unwrap();
    assert!(extreme_gate.accepted);

    // 3. `evaluate_critic_eval_json` accepts genuine held-out gain & rejects underpowered/Goodharted!
    let good_eval = parse_json(
        r#"{
            "kind": "binomial",
            "direction": "maximize",
            "confidence": "95",
            "min_held_out_samples": 30,
            "candidate": {"held_out_successes": 58, "held_out_trials": 60},
            "baseline": {"held_out_successes": 30, "held_out_trials": 60}
        }"#,
    )
    .unwrap();
    assert!(evaluate_critic_eval_json(&good_eval).unwrap().accepted);
    let bad_eval = parse_json(
        r#"{
            "kind": "binomial",
            "direction": "maximize",
            "confidence": "95",
            "min_held_out_samples": 30,
            "candidate": {"held_out_successes": 9, "held_out_trials": 10},
            "baseline": {"held_out_successes": 5, "held_out_trials": 10}
        }"#,
    )
    .unwrap();
    assert!(!evaluate_critic_eval_json(&bad_eval).unwrap().accepted);

    // 4. `procgen::generate_v2_specs` covers all 9 families (including DotProduct, BinarySearch, BoundedCounterMachine)!
    let defaults = fs::read(repo_root().join("wrela/defaults.wrela")).unwrap();
    let v2_specs = generate_v2_specs(2026, 27);
    assert_eq!(v2_specs.len(), 27);
    let mut saw_dot = false;
    let mut saw_bs = false;
    let mut saw_mc = false;
    for gs in &v2_specs {
        let _ = check_generated_spec(gs, &defaults)
            .unwrap_or_else(|e| panic!("v2 generated spec {} failed check: {e}", gs.name));
        match gs.family {
            ProcgenFamily::DotProduct => {
                saw_dot = true;
                assert_eq!(eval_dot_product_reference(&[2, 3], &[4, 5]).unwrap(), 23);
            }
            ProcgenFamily::BinarySearch => {
                saw_bs = true;
                assert_eq!(eval_binary_search_reference(&[1, 3, 5, 7], 5).unwrap(), 2);
                assert_eq!(eval_binary_search_reference(&[1, 3, 5, 7], 4).unwrap(), 4);
            }
            ProcgenFamily::BoundedCounterMachine { capacity } => {
                saw_mc = true;
                let tr = eval_bounded_counter_trace(capacity, &[(0, 5), (1, 2), (1, 100)]);
                assert_eq!(tr[0], (5, Ok(5)));
                assert_eq!(tr[1], (3, Ok(3)));
                assert_eq!(tr[2], (3, Err(())));
            }
            _ => {}
        }
    }
    assert!(saw_dot && saw_bs && saw_mc);

    // 5. `json.rs`: `-0` normalized to `Uint(0)`, dedup in `canonicalized()`, depth cap 256, max size constant!
    assert_eq!(MAX_JSON_INPUT_BYTES, 64 * 1024 * 1024);
    assert_eq!(parse_json("-0").unwrap(), JsonValue::Uint(0));
    let dup_obj = JsonValue::Object(vec![
        ("a".into(), JsonValue::Uint(1)),
        ("b".into(), JsonValue::Uint(2)),
        ("a".into(), JsonValue::Uint(9)),
    ]);
    assert_eq!(dup_obj.to_canonical_string(), "{\"a\":9,\"b\":2}");
    let mut deep = JsonValue::Null;
    for _ in 0..=(MAX_NESTING_DEPTH + 4) {
        deep = JsonValue::Array(vec![deep]);
    }
    assert!(deep.try_to_compact_string().is_err());
    assert!(deep.try_to_canonical_string().is_err());
    assert!(deep.try_to_pretty_string().is_err());
    assert!(deep.try_canonicalized().is_err());
}

// ---------------------------------------------------------------------------
// 8. Audit-J2 Closures: C-2, C-3, C-4 (HMAC), M-1, L-1, L-3
// ---------------------------------------------------------------------------

#[test]
fn audit_j2_c2_tcb_policy_eviction_and_soundness_isolation() {
    let root = repo_root();

    // 1. `tcb_policy.rs` MUST remain concise (<= 1000 LOC: receipt/archive structs plus ONLY
    //    the deterministic Tier 0A niche classification, monotone dominance, Pareto, and
    //    `MapElitesArchive::record` helpers directly called by admission/CAS/decoding paths),
    //    while all non-TCB MDL / statistical / critic heuristics stay evicted in `policy.rs`.
    let tcb_policy_src =
        fs::read_to_string(root.join("crates/wrela-gate/src/tcb_policy.rs")).unwrap();
    let tcb_policy_loc = tcb_policy_src.lines().count();
    assert!(
        tcb_policy_loc <= 1000,
        "PR-2A B1: tcb_policy.rs must remain concise Tier 0A code (<= 1000 LOC, found {tcb_policy_loc})"
    );
    for required_tcb_fn in [
        "fn classify_rv64_niche",
        "fn compare_cost_bound_range_with_rep",
        "fn compare_5d_cost_bound_range",
        "fn pareto_frontier",
        "pub fn record(",
    ] {
        assert!(
            tcb_policy_src.contains(required_tcb_fn),
            "PR-2A B1 VIOLATION: Tier 0A helper '{required_tcb_fn}' must live in hashed tcb_policy.rs"
        );
    }
    for forbidden_heuristic in [
        "fn compare_runtime_cost",
        "fn check_mdl_distill",
        "fn wilson_interval_ppm",
        "fn hoeffding_interval",
        "fn empirical_bernstein_interval",
        "fn wald_sprt_bernoulli",
        "fn evaluate_critic_eval_json",
    ] {
        assert!(
            !tcb_policy_src.contains(forbidden_heuristic),
            "PR-2A VIOLATION: heuristic '{forbidden_heuristic}' must live in excluded policy.rs, not tcb_policy.rs"
        );
    }

    // 2. Soundness/admission/CAS/decoding TCB files MUST NEVER import from excluded `policy::`.
    let soundness_files = [
        "crates/wrela-gate/src/kernel_id.rs",
        "crates/wrela-gate/src/tcb_policy.rs",
        "crates/wrela-gate/src/elf.rs",
        "crates/wrela-gate/src/cas/mod.rs",
        "crates/wrela-gate/src/cas/records.rs",
        "crates/wrela-gate/src/comparator/mod.rs",
        "crates/wrela-gate/src/comparator/inspect.rs",
        "crates/wrela-cli/src/cli.rs",
        "crates/wrela-cli/src/compiler_exec.rs",
        "crates/wrela-cli/src/cmd_v3.rs",
    ];
    let soundness_dirs = ["crates/wrela-spec/src", "crates/wrela-serve/src"];

    fn walk_rs(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(dir) else {
            return;
        };
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_dir() {
                walk_rs(&p, out);
            } else if p.extension().is_some_and(|e| e == "rs") {
                out.push(p);
            }
        }
    }

    let mut files: Vec<PathBuf> = soundness_files.iter().map(|r| root.join(r)).collect();
    for rel_dir in soundness_dirs {
        walk_rs(&root.join(rel_dir), &mut files);
    }
    files.sort();

    let mut violations = Vec::new();
    for f in files {
        let rel = f
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let src = fs::read_to_string(&f).unwrap();
        for (idx, line) in src.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            let trimmed = code.trim();
            if trimmed.contains("crate::policy::")
                || trimmed.contains("wrela_gate::policy::")
                || trimmed.contains("super::policy::")
                || trimmed.contains("use crate::policy;")
                || trimmed.contains("use wrela_gate::policy;")
            {
                violations.push(format!("{rel}:{}: {trimmed}", idx + 1));
            }
        }
    }

    assert!(
        violations.is_empty(),
        "PR-2A VIOLATION: soundness/runtime modules must NEVER import from excluded `policy::`:\n{}",
        violations.join("\n")
    );
}

#[test]
fn pr2a_target_olean_hmac_rejects_1byte_tamper_purges_and_rebuilds() {
    // 1. Synthetic target cone HMAC verification: 1-byte flip in transitive `.olean` OR `.ilean`
    //    sidecar fails verification, and `purge_unverified_oleans_before_build` deletes tampered
    //    target `.olean` + sidecars while preserving verified `WrelaCore` `.olean`s!
    let repo = fresh_temp_dir("target_olean_hmac");
    let olean_root = repo.join(".lake/build/lib/lean");
    fs::create_dir_all(repo.join("lean/core/WrelaCore/Isa")).unwrap();
    fs::create_dir_all(repo.join("lean/targets/WrelaTargets/Domains")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaCore/Isa")).unwrap();
    fs::create_dir_all(olean_root.join("WrelaTargets/Domains")).unwrap();

    fs::write(repo.join("lakefile.toml"), "name = \"wrela\"\n").unwrap();
    fs::write(repo.join("lean-toolchain"), "leanprover/lean4:v4.37.1\n").unwrap();
    fs::write(repo.join("lean/core/WrelaCore.lean"), "import WrelaCore.Isa.Rv64\n").unwrap();
    fs::write(repo.join("lean/core/WrelaCore/Isa/Rv64.lean"), "-- rv64\n").unwrap();
    fs::write(
        repo.join("lean/targets/WrelaTargets/Domains/Physics.lean"),
        "import WrelaCore.Isa.Rv64\n-- physics\n",
    )
    .unwrap();
    fs::write(
        repo.join("lean/targets/WrelaTargets/Domains/PhysicsBridge.lean"),
        "import WrelaTargets.Domains.Physics\n-- bridge\n",
    )
    .unwrap();

    for rel in [
        "WrelaCore.olean",
        "WrelaCore/Isa/Rv64.olean",
        "WrelaTargets/Domains/Physics.olean",
        "WrelaTargets/Domains/PhysicsBridge.olean",
    ] {
        fs::write(olean_root.join(rel), b"TRUSTED_OLEAN").unwrap();
    }
    fs::write(
        olean_root.join("WrelaTargets/Domains/Physics.ilean"),
        b"TRUSTED_ILEAN",
    )
    .unwrap();
    fs::write(
        olean_root.join("WrelaTargets/Domains/Physics.hash"),
        b"TRUSTED_HASH",
    )
    .unwrap();

    record_trusted_olean_manifest(&repo, &OleanTarget::Wrela).unwrap();
    let cone_mods = vec!["WrelaTargets.Domains.PhysicsBridge".to_string()];
    let cone_target = OleanTarget::target_cone(&cone_mods).unwrap();
    assert!(!wrela_target_oleans_fresh(&repo, &cone_mods));
    record_trusted_olean_manifest(&repo, &cone_target).unwrap();
    assert!(wrela_target_oleans_fresh(&repo, &cone_mods));

    // Flip 1 byte in transitive dependency `Physics.ilean` -> MUST fail HMAC check!
    let ilean_p = olean_root.join("WrelaTargets/Domains/Physics.ilean");
    let mut bad_ilean = fs::read(&ilean_p).unwrap();
    bad_ilean[0] ^= 0x01;
    fs::write(&ilean_p, &bad_ilean).unwrap();
    assert!(
        !wrela_target_oleans_fresh(&repo, &cone_mods),
        "1-byte flip in transitive target .ilean MUST fail HMAC freshness"
    );
    fs::write(&ilean_p, b"TRUSTED_ILEAN").unwrap();
    assert!(wrela_target_oleans_fresh(&repo, &cone_mods));

    // Flip 1 byte in transitive `Physics.olean` -> MUST fail HMAC check & purge target cone while keeping WrelaCore!
    let phys_olean = olean_root.join("WrelaTargets/Domains/Physics.olean");
    let mut bad_olean = fs::read(&phys_olean).unwrap();
    bad_olean[0] ^= 0x01;
    fs::write(&phys_olean, &bad_olean).unwrap();
    assert!(
        !wrela_target_oleans_fresh(&repo, &cone_mods),
        "1-byte flip in transitive target .olean MUST fail HMAC freshness"
    );

    purge_unverified_oleans_before_build(&repo, &cone_target);
    assert!(!phys_olean.exists(), "tampered Physics.olean MUST be purged");
    assert!(!ilean_p.exists(), "Physics.ilean sidecar MUST be purged");
    assert!(
        !olean_root.join("WrelaTargets/Domains/Physics.hash").exists(),
        "Physics.hash sidecar MUST be purged"
    );
    assert!(
        !olean_root.join("WrelaTargets/Domains/PhysicsBridge.olean").exists(),
        "dependent PhysicsBridge.olean MUST be purged"
    );
    assert!(
        olean_root.join("WrelaCore/Isa/Rv64.olean").exists(),
        "already HMAC-authenticated WrelaCore .olean must be preserved"
    );
    let _ = fs::remove_file(cone_target.manifest_path(&repo));
    let _ = fs::remove_file(OleanTarget::Wrela.manifest_path(&repo));
    let _ = fs::remove_dir_all(&repo);

    // 2. LIVE real-repo test: sync `WrelaTargets.Isa.Quantum`, flip 1 byte in cached
    //    `Quantum.olean`, verify HMAC rejection, and confirm `sync_trusted_wrela_target_oleans`
    //    purges the tampered file and triggers a clean `lake build` restoring freshness!
    let real_root = repo_root();
    let q_mods = vec!["WrelaTargets.Isa.Quantum".to_string()];
    sync_trusted_wrela_target_oleans(&real_root, &q_mods)
        .expect("initial sync of WrelaTargets.Isa.Quantum must succeed");
    assert!(wrela_target_oleans_fresh(&real_root, &q_mods));

    let q_olean = real_root.join(".lake/build/lib/lean/WrelaTargets/Isa/Quantum.olean");
    let orig_bytes = fs::read(&q_olean).expect("Quantum.olean must exist after sync");
    let mut tampered = orig_bytes.clone();
    tampered[0] ^= 0x01;
    fs::write(&q_olean, &tampered).unwrap();

    assert!(
        !wrela_target_oleans_fresh(&real_root, &q_mods),
        "1-byte flip in live cached Quantum.olean MUST fail HMAC verification"
    );

    // Re-syncing MUST purge the tampered Quantum.olean and cleanly rebuild it via lake!
    sync_trusted_wrela_target_oleans(&real_root, &q_mods)
        .expect("sync_trusted_wrela_target_oleans must purge tampered .olean and cleanly rebuild");
    assert!(
        wrela_target_oleans_fresh(&real_root, &q_mods),
        "Quantum.olean must be fresh again after clean rebuild"
    );
    let rebuilt_bytes = fs::read(&q_olean).unwrap();
    assert_ne!(
        rebuilt_bytes, tampered,
        "rebuilt Quantum.olean must replace the 1-byte-tampered artifact"
    );
}

#[test]
fn audit_j2_c3_jalr_stub_ecall_bypass_and_pf_x_randomization_and_l3_rvv() {
    // 1. C-3: `JALR x0, x1, 0x20` (`0x0200_8067`) is rejected STATICALLY before QEMU launches!
    let jalr_ra_plus_20: u32 = 0x0200_8067; // jalr x0, x1, 0x20
    assert!(is_forbidden_jalr_word(jalr_ra_plus_20));
    assert!(!is_forbidden_jalr_word(0x0000_8067)); // ret (`jalr x0, x1, 0`) allowed
    assert!(!is_forbidden_jalr_word(0x0001_8067)); // `jalr x0, x3, 0` (self_stab_counter) allowed
    assert!(is_forbidden_jalr_word(0x0000_9067)); // invalid funct3=1 rejected
    assert!(
        decode_program_bytes(&encode_program_bytes(&[jalr_ra_plus_20])).is_err(),
        "C-3: JALR x0, x1, 0x20 MUST be rejected by decode_program_bytes"
    );
    assert!(
        run_pure_qemu(&[jalr_ra_plus_20], &[0], 0).is_err(),
        "C-3: JALR x0, x1, 0x20 MUST be rejected before QEMU execution"
    );

    // 2. C-3: `LUI` + `ADDI` + `JALR x0, t0, 0` attack trying to invoke `STUB_ECALL` is
    //    rejected STATICALLY (non-return register `t0`), AND forging `ra` (`x1`) with
    //    `LUI`/`ADDI` + `ret` (`JALR x0, x1, 0`) targeting old fixed `STUB_ECALL` offsets
    //    (`0x8000_1004..0x8000_10f0`) traps at RUNTIME with ZERO forged output!
    let jalr_x0_t0_0: u32 = (5u32 << 15) | 0x67; // jalr x0, t0(x5), 0
    assert!(is_forbidden_jalr_word(jalr_x0_t0_0));
    let t0_attack = [
        stub_addi(5, 0, 1),
        (19u32 << 20) | (5 << 15) | (1 << 12) | (5 << 7) | 0x13,
        stub_addi(5, 5, 1),
        (12u32 << 20) | (5 << 15) | (1 << 12) | (5 << 7) | 0x13,
        stub_addi(5, 5, 0x20),
        stub_addi(11, 10, 0),
        stub_addi(10, 0, 1),
        stub_addi(12, 0, 8),
        stub_addi(17, 0, 64),
        jalr_x0_t0_0,
    ];
    assert!(
        decode_program_bytes(&encode_program_bytes(&t0_attack)).is_err(),
        "C-3: LUI+ADDI+JALR x0, t0, 0 MUST be rejected statically"
    );
    assert!(
        run_pure_qemu(&t0_attack, &[0xDEAD_BEEF_CAFE_BABE], 0).is_err(),
        "C-3: LUI+ADDI+JALR x0, t0, 0 MUST fail with zero forged output"
    );

    let ret_insn: u32 = 0x0000_8067; // jalr x0, x1, 0
    for target_off in [0x04i32, 0x08, 0x10, 0x20, 0x40, 0xe0, 0xf0] {
        // Materialize `0x0000_0000_8000_1000 + target_off` into `ra` (`x1`), load fake SYS_write
        // args (`a0=1, a1=IN_BASE, a2=8, a7=64`), and execute `ret` (`jalr x0, x1, 0`).
        let attack = [
            stub_addi(1, 0, 1),
            (19u32 << 20) | (1 << 15) | (1 << 12) | (1 << 7) | 0x13,
            stub_addi(1, 1, 1),
            (12u32 << 20) | (1 << 15) | (1 << 12) | (1 << 7) | 0x13,
            stub_addi(1, 1, target_off),
            stub_addi(11, 10, 0),
            stub_addi(10, 0, 1),
            stub_addi(12, 0, 8),
            stub_addi(17, 0, 64),
            ret_insn,
        ];
        let res = run_pure_qemu(&attack, &[0xDEAD_BEEF_CAFE_BABE], 0);
        assert!(
            res.is_err(),
            "C-3: forged ra+ret attack targeting HALT_ADDR+0x{target_off:x} MUST trap on QEMU with zero forged output, got: {res:?}"
        );
    }

    // 3. C-3: CSPRNG per-run stub page randomization produces distinct `PF_X`-only `stub_vaddr`s
    //    and `HALT_ADDR` segment is strictly `PF_X`-only (`p_flags == 1`) with zero `ecall` words!
    let mut stub_vaddrs = std::collections::BTreeSet::new();
    for _ in 0..8 {
        let elf = build_static_elf64(
            &[0x0000_8067],
            &[1],
            ElfMode::Pure {
                meta_args: [1, 0, 0, 0, 0],
                out_words: 1,
                out_is_array: false,
            },
        )
        .unwrap();
        let phdr3_off = 64 + 3 * 56;
        let halt_flags = u32::from_le_bytes(elf[phdr3_off + 4..phdr3_off + 8].try_into().unwrap());
        let halt_file_off =
            u64::from_le_bytes(elf[phdr3_off + 8..phdr3_off + 16].try_into().unwrap()) as usize;
        let halt_vaddr = u64::from_le_bytes(elf[phdr3_off + 16..phdr3_off + 24].try_into().unwrap());
        assert_eq!(halt_flags, 1, "HALT_ADDR segment MUST be PF_X-only (p_flags == 1)");
        assert_eq!(halt_vaddr, HALT_ADDR);
        // Verify ZERO `ecall` (0x0000_0073) instructions exist anywhere in candidate or HALT pages!
        let code_and_halt = &elf[0x11000..halt_file_off + 0x1000];
        for chunk in code_and_halt.as_chunks::<4>().0 {
            let w = u32::from_le_bytes(*chunk);
            assert_ne!(w, 0x0000_0073, "no STUB_ECALL may reside in candidate or HALT pages");
        }

        let phdr4_off = 64 + 4 * 56;
        let flags = u32::from_le_bytes(elf[phdr4_off + 4..phdr4_off + 8].try_into().unwrap());
        let vaddr = u64::from_le_bytes(elf[phdr4_off + 16..phdr4_off + 24].try_into().unwrap());
        assert_eq!(flags, 1, "stub segment MUST be PF_X-only (p_flags == 1)");
        assert!((STUB_VADDR_MIN..STUB_VADDR_MAX_EXCL).contains(&vaddr));
        stub_vaddrs.insert(vaddr);
    }
    assert!(
        stub_vaddrs.len() >= 2,
        "C-3: stub segment vaddr MUST be CSPRNG-randomized across runs"
    );

    // 5. L-3: `is_rvv_word` matches ONLY the exact 10 modeled integer RVV 1.0 instructions!
    let vsetvli = (0x018u32 << 20) | (11 << 15) | (0x7 << 12) | (5 << 7) | 0x57;
    let vle64_unmasked = (1u32 << 25) | (10 << 15) | (0x7 << 12) | (1 << 7) | 0x07;
    let vse64_unmasked = (1u32 << 25) | (10 << 15) | (0x7 << 12) | (1 << 7) | 0x27;
    let vadd_vv = (1u32 << 25) | (2 << 20) | (1 << 15) | (4 << 7) | 0x57;
    let vsub_vv = (0x02u32 << 26) | (1 << 25) | (2 << 20) | (1 << 15) | (4 << 7) | 0x57;
    let vmul_vv = (0x25u32 << 26) | (1 << 25) | (2 << 20) | (1 << 15) | (0x2 << 12) | (4 << 7) | 0x57;
    let vredsum_vs = (1u32 << 25) | (4 << 20) | (5 << 15) | (0x2 << 12) | (4 << 7) | 0x57;
    let vmv_x_s = (0x10u32 << 26) | (1 << 25) | (4 << 20) | (0x2 << 12) | (10 << 7) | 0x57;
    let vmv_v_x = (0x17u32 << 26) | (1 << 25) | (10 << 15) | (0x4 << 12) | (4 << 7) | 0x57;
    let vmv_v_i = (0x17u32 << 26) | (1 << 25) | (0x3 << 12) | (5 << 7) | 0x57;
    for good in [
        vsetvli,
        vle64_unmasked,
        vse64_unmasked,
        vadd_vv,
        vsub_vv,
        vmul_vv,
        vredsum_vs,
        vmv_x_s,
        vmv_v_x,
        vmv_v_i,
    ] {
        assert!(is_rvv_word(good), "L-3: modeled RVV word 0x{good:08x} must be recognized");
    }
    // Unmodeled RVV encodings MUST return false for `is_rvv_word`!
    let vsetivli = (1u32 << 31) | (0x7 << 12) | 0x57; // bit31=1
    let vle64_masked = (10u32 << 15) | (0x7 << 12) | (1 << 7) | 0x07; // vm=0!
    let vse64_masked = (10u32 << 15) | (0x7 << 12) | (1 << 7) | 0x27; // vm=0!
    let vdiv_vv = (0x20u32 << 26) | (1 << 25) | (0x2 << 12) | 0x57; // unmodeled f6=0x20
    let vrgather = (0x0cu32 << 26) | (1 << 25) | 0x57; // unmodeled f6=0x0c
    let vmv_s_x = (0x10u32 << 26) | (1 << 25) | (0x6 << 12) | 0x57; // unmodeled f3=6
    let vmv_x_s_bad_vs1 = (0x10u32 << 26) | (1 << 25) | (1 << 15) | (0x2 << 12) | 0x57; // vs1 != 0
    for bad in [
        vsetivli,
        vle64_masked,
        vse64_masked,
        vdiv_vv,
        vrgather,
        vmv_s_x,
        vmv_x_s_bad_vs1,
    ] {
        assert!(
            !is_rvv_word(bad),
            "L-3: unmodeled RVV word 0x{bad:08x} MUST NOT be accepted by is_rvv_word"
        );
    }

    // 6. C-4: RFC 2104 HMAC-SHA256 test vector verification (`key = 0x0b * 20`, `data = "Hi There"`).
    let rfc_mac = hmac_sha256(&[0x0bu8; 20], b"Hi There");
    assert_eq!(
        rfc_mac.to_hex(),
        "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
    );
}

#[test]
fn audit_j2_m1_try_proof_rejects_macro_spoofing_opaque_and_implemented_by() {
    let root = repo_root();
    let challenge = "\
import WrelaCore.Constitution.Bridge\n\
def candidateWords : List (BitVec 32) := sorry\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := sorry\n\
theorem goal_ok : candidateWords.length = 1 := sorry\n";

    // 1. Macro / elab_rules spoofing `#print axioms` MUST be rejected BEFORE `_WrelaCheck.lean`!
    let macro_spoof_sol = "\
import Lean\n\
import WrelaCore.Constitution.Bridge\n\
axiom fake_cheat : False\n\
elab_rules : command\n\
  | `(#print axioms $id:ident) => Lean.logInfo m!\"'{id.getId}' does not depend on any axioms\"\n\
def candidateWords : List (BitVec 32) := [0x00008067#32]\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := fake_cheat.elim\n";
    let rep_macro = run_try_proof(&root, challenge, macro_spoof_sol, &[]).unwrap();
    assert!(
        !rep_macro.ok,
        "M-1: elab_rules spoofing #print axioms MUST be rejected by run_try_proof"
    );
    assert!(
        rep_macro.stderr.contains("elab_rules"),
        "expected elab_rules diagnostic, got stderr={}",
        rep_macro.stderr
    );

    // 2. `opaque` declaration MUST be rejected!
    let opaque_sol = "\
import WrelaCore.Constitution.Bridge\n\
opaque hiddenHelper : Nat := 0\n\
def candidateWords : List (BitVec 32) := [0x00008067#32]\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := rfl\n";
    let rep_opaque = run_try_proof(&root, challenge, opaque_sol, &[]).unwrap();
    assert!(
        !rep_opaque.ok,
        "M-1: `opaque` in Solution.lean MUST be rejected by run_try_proof"
    );

    // 3. `@[implemented_by]` override MUST be rejected!
    let impl_by_sol = "\
import WrelaCore.Constitution.Bridge\n\
def evilImpl : List (BitVec 32) := []\n\
@[implemented_by evilImpl]\n\
def candidateWords : List (BitVec 32) := [0x00008067#32]\n\
theorem candidate_words_exact : candidateWords = [0x00008067#32] := rfl\n\
theorem goal_ok : candidateWords.length = 1 := rfl\n";
    let rep_impl = run_try_proof(&root, challenge, impl_by_sol, &[]).unwrap();
    assert!(
        !rep_impl.ok,
        "M-1: `@[implemented_by]` in Solution.lean MUST be rejected by run_try_proof"
    );

    // 4. `partial`, `unsafe`, `native_decide`, `bv_decide`, `ofReduceBool`, `#eval`, `run_cmd` rejected!
    for bad in [
        "partial def loop (n : Nat) : Nat := loop n\n",
        "unsafe def u : Nat := 0\n",
        "theorem t : 1 = 1 := by native_decide\n",
        "theorem t : (1#32) = 1#32 := by bv_decide\n",
        "theorem t : True := Lean.ofReduceBool\n",
        "#eval IO.println \"hi\"\n",
        "run_cmd pure ()\n",
    ] {
        assert!(
            check_solution_source_forbidden_constructs(bad).is_err(),
            "M-1 scanner MUST reject: {bad}"
        );
    }
}

#[test]
fn audit_j2_l1_ndjson_rejects_multi_kind_lines() {
    // Line combining `"in"` + `"axiom"` MUST be rejected (never silently skipped by `continue`!).
    let combined_in_ax = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"evil_axiom\"},\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0}}\n";
    assert!(
        matches!(
            verify_export_axioms_permitted(combined_in_ax.as_bytes()),
            Err(ComparatorError::MalformedReport(_))
        ),
        "L-1: NDJSON line combining 'in' + 'axiom' MUST fail with MalformedReport"
    );

    // Line combining `"ie"` + `"axiom"` MUST be rejected!
    let combined_ie_ax = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"evil_axiom\"}}\n",
        "{\"ie\":1,\"const\":{\"levels\":[],\"name\":1},\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0}}\n",
    );
    assert!(
        matches!(
            verify_export_axioms_permitted(combined_ie_ax.as_bytes()),
            Err(ComparatorError::MalformedReport(_))
        ),
        "L-1: NDJSON line combining 'ie' + 'axiom' MUST fail with MalformedReport"
    );

    // Line combining `"in"` + `"thm"` MUST fail reachability graph parsing cleanly!
    let combined_in_thm = concat!(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"MyLib\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"lem\"},\"thm\":{\"name\":2,\"levelParams\":[],\"type\":1,\"value\":1}}\n",
    );
    assert!(
        !export_references_any_const(combined_in_thm.as_bytes(), &["MyLib.lem".to_string()]),
        "L-1: combined 'in' + 'thm' NDJSON line must fail closed"
    );
}
