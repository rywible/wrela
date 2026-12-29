mod common;
use common::fix_admit_app;

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::{
    AdmissionReceipt, CasStore, CompositionStyle, CostBound as AdmitCostBound,
    CostVec as AdmitCostVec, HeadSlot, ReceiptBody, ReceiptKind, ReceiptTelemetry,
    classify_rv64_niche,
};
use wrela_admit::elf::encode_program_bytes;
use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::{CoreKernelId, TargetConeId, core_kernel_identity_digest};
use wrela_admit::sha256::{Digest, sha256 as admit_sha256};
use wrela_policy::bridge::{to_admit_behavior_id, to_admit_deploy_id};
use wrela_spec::check_bytes;

static CLI_AUDIT_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = CLI_AUDIT_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_cli_p0_audit_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn wrela_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela"))
}

fn run_wrela(args: &[&str]) -> Output {
    Command::new(wrela_bin())
        .args(args)
        .output()
        .expect("spawn wrela")
}

fn run_wrela_json(args: &[&str]) -> JsonValue {
    let out = run_wrela(args);
    assert!(
        out.status.success(),
        "wrela {:?} failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        args,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_json(stdout.trim())
        .unwrap_or_else(|e| panic!("invalid JSON from wrela {args:?}: {e}\n{stdout}"))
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

fn make_fake_tcb_repo(tag: &str) -> PathBuf {
    let dir = fresh_temp_dir(tag);
    let defaults = fs::read(repo_root().join("wrela/defaults.wrela")).unwrap();
    let files: &[(&str, &[u8])] = &[
        ("lean-toolchain", b"leanprover/lean4:v4.37.1\n"),
        ("lakefile.toml", b"name = \"wrela\"\n"),
        ("lake-manifest.json", b"{}\n"),
        (
            "lean/core/WrelaCore.lean",
            b"import WrelaCore.Constitution.Bridge\n",
        ),
        ("Cargo.toml", b"[workspace]\n"),
        ("Cargo.lock", b"version = 4\n"),
        (".cargo/config.toml", b"[build]\n"),
        (
            "tcb/wrela-admit/Cargo.toml",
            b"[package]\nname = \"wrela-admit\"\n",
        ),
        (
            "tooling/wrela-spec/Cargo.toml",
            b"[package]\nname = \"wrela-spec\"\n",
        ),
        (
            "runtime/wrela-serve-core/Cargo.toml",
            b"[package]\nname = \"wrela-serve-core\"\n",
        ),
        (
            "tooling/wrela-sidecars/Cargo.toml",
            b"[package]\nname = \"wrela-sidecars\"\n",
        ),
        (
            "tooling/wrela-policy/Cargo.toml",
            b"[package]\nname = \"wrela-policy\"\n",
        ),
        (
            "tooling/wrela-dst/Cargo.toml",
            b"[package]\nname = \"wrela-dst\"\n",
        ),
        (
            "tooling/wrela-obs/Cargo.toml",
            b"[package]\nname = \"wrela-obs\"\n",
        ),
        (
            "tooling/wrela-cli/Cargo.toml",
            b"[package]\nname = \"wrela-cli\"\n",
        ),
        ("wrela/GRAMMAR.md", b"# g\n"),
        ("wrela/defaults.wrela", &defaults),
        ("lean/core/WrelaCore/Constitution/Bridge.lean", b"-- b\n"),
        ("lean/core/WrelaCore/TargetMachine.lean", b"-- tm\n"),
        ("lean/targets/WrelaTargets/Isa/Quantum.lean", b"-- target\n"),
        ("tcb/wrela-admit/src/lib.rs", b"pub mod cas;\n"),
        ("tooling/wrela-spec/src/lib.rs", b"pub fn a() {}\n"),
        ("runtime/wrela-serve-core/src/lib.rs", b"pub fn c() {}\n"),
        ("tooling/wrela-sidecars/src/lib.rs", b"pub fn sc() {}\n"),
        ("tooling/wrela-policy/src/lib.rs", b"pub mod policy;\n"),
        ("tooling/wrela-cli/src/lib.rs", b"pub fn d() {}\n"),
    ];
    for (rel, body) in files {
        let p = dir.join(rel);
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(p, body).unwrap();
    }
    dir
}

// ---------------------------------------------------------------------------
// 1. `capabilities --json` tool SHA-256 digests, `compile` ephemeral scratch
//    (no dangling paths), `distill --dry-run` (`verified: false, accepted: false`),
//    `eval-bin --require-isa-oracle` + Zkr gating
// ---------------------------------------------------------------------------

#[test]
fn cli_capabilities_digests_ephemeral_compile_dry_run_distill_and_eval_bin() {
    let real_root = repo_root();
    let repo = make_fake_tcb_repo("cap_compile_distill");
    let cas_dir = repo.join(".cas");

    // 1. `wrela capabilities --json` reports 64-hex SHA-256 digests for pinned tools!
    let cap_json = run_wrela_json(&[
        "capabilities",
        "--root",
        real_root.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--json",
    ]);
    let digests = cap_json.req_object("tool_digests").unwrap();
    for tool in ["qemu-riscv64", "bwrap", "zstd", "lean", "lake"] {
        let h = digests
            .req_str(tool)
            .unwrap_or_else(|e| panic!("missing digest for {tool}: {e}"));
        assert!(
            Digest::from_hex(h).is_ok(),
            "{tool} digest must be valid 64-hex: {h}"
        );
    }

    // 2. `wrela compile --compiler <cmd>` without `--out`: null paths + valid `bin_digest`!
    let spec_p = repo.join("sum1.wrela");
    fs::write(
        &spec_p,
        "spec sum1 {\n  input xs: Array<U64>[1..8]\n  output res: U64\n  ensure res == sum(xs)\n  budget steps <= 20 * len(xs) + 32\n}\n",
    )
    .unwrap();
    let compiler_sh = repo.join("fake_comp.sh");
    fs::write(
        &compiler_sh,
        "#!/bin/sh\nset -e\nOUT=\"$WRELA_OUT_DIR\"\nprintf '\\023\\005\\000\\000\\147\\200\\000\\000' > \"$OUT/prog.bin\"\nprintf '0,2,0,0,0,1,0,0\\n' > \"$OUT/cost.csv\"\nprintf 'theorem t : True := trivial\\n' > \"$OUT/Solution.lean\"\n",
    )
    .unwrap();
    let mut perms = fs::metadata(&compiler_sh).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&compiler_sh, perms).unwrap();

    let comp_json = run_wrela_json(&[
        "compile",
        spec_p.to_str().unwrap(),
        "--compiler",
        compiler_sh.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert!(comp_json.req_bool("ephemeral_scratch").unwrap());
    assert_eq!(comp_json.get("out_dir"), Some(&JsonValue::Null));
    assert_eq!(comp_json.get("bin_path"), Some(&JsonValue::Null));
    assert_eq!(comp_json.get("cost_path"), Some(&JsonValue::Null));
    assert_eq!(comp_json.get("solution_lean"), Some(&JsonValue::Null));
    assert!(comp_json.req_bool("has_solution_lean").unwrap());
    assert!(Digest::from_hex(comp_json.req_str("bin_digest").unwrap()).is_ok());
    assert_eq!(comp_json.req_u64("word_count").unwrap(), 2);

    // 3. `wrela distill --dry-run --json` MUST emit `dry_run: true, verified: false, accepted: false`!
    let spec2_p = repo.join("sum2.wrela");
    fs::write(
        &spec2_p,
        "spec sum2 {\n  input ys: Array<U64>[1..12]\n  output out: U64\n  ensure out == sum(ys)\n  budget steps <= 24 * len(ys) + 40\n}\n",
    )
    .unwrap();
    let shared = "theorem shared_l (a b c d : Nat) (h1 : a <= b) (h2 : b <= c) (h3 : c <= d) : a + b <= c + d := by\n  have h13 : a <= c := Nat.le_trans h1 h2\n  have h24 : b <= d := Nat.le_trans h2 h3\n  exact Nat.add_le_add h13 h24\n";
    let lib_p = repo.join("DryLib.lean");
    let b1 = repo.join("b1.lean");
    let b2 = repo.join("b2.lean");
    let r1 = repo.join("r1.lean");
    let r2 = repo.join("r2.lean");
    fs::write(&lib_p, shared).unwrap();
    fs::write(&b1, format!("{shared}theorem p1 : True := trivial\n")).unwrap();
    fs::write(&b2, format!("{shared}theorem p2 : True := trivial\n")).unwrap();
    fs::write(&r1, "import DryLib\ntheorem p1 := DryLib.shared_l\n").unwrap();
    fs::write(&r2, "import DryLib\ntheorem p2 := DryLib.shared_l\n").unwrap();
    let base_arg = format!(
        "{}:{}, {}:{}",
        spec_p.display(),
        b1.display(),
        spec2_p.display(),
        b2.display()
    );
    let ref_arg = format!(
        "{}:{}, {}:{}",
        spec_p.display(),
        r1.display(),
        spec2_p.display(),
        r2.display()
    );

    let dry_json = run_wrela_json(&[
        "distill",
        "--lib",
        lib_p.to_str().unwrap(),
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
    ]);
    assert!(dry_json.req_bool("dry_run").unwrap());
    assert!(!dry_json.req_bool("verified").unwrap());
    assert!(!dry_json.req_bool("accepted").unwrap());
    assert!(dry_json.req_bool("mdl_gate_passed").unwrap());

    // 4. `wrela eval-bin`: `--require-isa-oracle` fails closed when `rv64_diff_runner` absent,
    //    default emits `"isa_checked": false` + `"isa_oracle_warning"`, and Zkr rejected unless `--allow-zkr`!
    let det_bin = repo.join("det.bin");
    fs::write(&det_bin, encode_program_bytes(&[0x0070_0513, 0x0000_8067])).unwrap();
    let req_err = run_wrela(&[
        "eval-bin",
        "--bin",
        det_bin.to_str().unwrap(),
        "--mode",
        "pure",
        "--input",
        "1",
        "--require-isa-oracle",
        "--root",
        repo.to_str().unwrap(),
    ]);
    assert!(
        !req_err.status.success(),
        "--require-isa-oracle MUST fail when rv64_diff_runner is absent"
    );
    let eval_json = run_wrela_json(&[
        "eval-bin",
        "--bin",
        det_bin.to_str().unwrap(),
        "--mode",
        "pure",
        "--input",
        "1",
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert!(!eval_json.req_bool("isa_checked").unwrap());
    assert!(
        eval_json
            .req_str("isa_oracle_warning")
            .unwrap()
            .contains("rv64_diff_runner")
    );
    assert_eq!(eval_json.req_u64("result").unwrap(), 7);

    let seed_x10: u32 = (0x015 << 20) | (0x1 << 12) | (10 << 7) | 0x73;
    let zkr_bin = repo.join("zkr.bin");
    fs::write(&zkr_bin, encode_program_bytes(&[seed_x10, 0x0000_8067])).unwrap();
    assert!(
        !run_wrela(&[
            "eval-bin",
            "--bin",
            zkr_bin.to_str().unwrap(),
            "--mode",
            "pure",
            "--input",
            "1",
            "--root",
            repo.to_str().unwrap(),
        ])
        .status
        .success(),
        "eval-bin MUST reject Zkr seed without --allow-zkr"
    );
    let zkr_ok = run_wrela_json(&[
        "eval-bin",
        "--bin",
        zkr_bin.to_str().unwrap(),
        "--mode",
        "pure",
        "--input",
        "1",
        "--allow-zkr",
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(zkr_ok.req_u64("result").unwrap() & 0xffff_0000, 0x8000_0000);

    let _ = fs::remove_dir_all(&repo);
}

// ---------------------------------------------------------------------------
// 2. Unverified v3 deploy clauses on v2 specs rejected, K1 conflicting flags
//    rejected, `promote --critic-eval`, lifted `wrela run`, `inspect --root`,
//    and `gc --root` cache pruning
// ---------------------------------------------------------------------------

#[test]
fn cli_critic_promote_inspect_and_gc_cache() {
    let repo = make_fake_tcb_repo("cli_core_ops");
    let cas_dir = repo.join(".cas");
    let cas = CasStore::new(&cas_dir);
    let kid = core_kernel_identity_digest(&repo).unwrap();
    let defaults = fs::read(repo.join("wrela/defaults.wrela")).unwrap();

    let k1_ch = b"{\"in\":1}\n";
    let k1_pf = b"{\"in\":2}\n";

    let clean_spec = repo.join("clean.wrela");
    let clean_spec_bytes = b"spec clean {\n  input xs: Array<U64>[1..8]\n  output res: U64\n  ensure res == sum(xs)\n  budget steps <= 20 * len(xs) + 32\n}\n";
    fs::write(&clean_spec, clean_spec_bytes).unwrap();
    let clean_checked = check_bytes(clean_spec_bytes, &defaults).unwrap();

    // 1. `wrela promote --critic-eval <eval.json>`: rejects Goodharted/small-n eval, accepts genuine gain!
    let b1 = encode_program_bytes(&[0x0010_0513, 0x0000_8067]);
    let b2 = encode_program_bytes(&[0x0020_0513, 0x0000_8067]);
    let mk_app = |k: CoreKernelId, words: &[u32], bin: &[u8], alu: u64| {
        AdmissionReceipt::new(
            ReceiptBody {
                schema_version: 1,
                kind: ReceiptKind::AppAdmission,
                behavior_id: Some(to_admit_behavior_id(clean_checked.behavior_id)),
                deploy_id: Some(to_admit_deploy_id(clean_checked.deploy_id)),
                core_kernel_id: k,
                target_cone_id: TargetConeId::empty(),
                target_modules: Vec::new(),
                checker_mode: "root".into(),
                sandboxed: true,
                spec_digest: Some(admit_sha256(clean_spec_bytes)),
                bin_digest: admit_sha256(bin),
                challenge_export_digest: Some(admit_sha256(k1_ch)),
                proof_export_digest: Some(admit_sha256(k1_pf)),
                solution_source_digest: None,
                stdlib_digest: None,
                cost_bound: AdmitCostBound::from_linear(0, alu, 0, 1, 0, 1, 0, 0),
                min_n: 1,
                representative_n: 8,
                representative_cost: AdmitCostVec {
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
                source_authority: None,
                checker_version: None,
                authored_provenance: None,
            },
            ReceiptTelemetry::now(1),
        )
    };
    let r_base = mk_app(kid, &[0x0010_0513, 0x0000_8067], &b1, 20);
    let r_better = mk_app(kid, &[0x0020_0513, 0x0000_8067], &b2, 10);
    fix_admit_app(&cas, &r_base, &[clean_spec_bytes, &b1, k1_ch, k1_pf]);
    fix_admit_app(&cas, &r_better, &[clean_spec_bytes, &b2, k1_ch, k1_pf]);

    let bad_eval_file = repo.join("bad_eval.json");
    fs::write(
        &bad_eval_file,
        r#"{"kind":"binomial","direction":"maximize","confidence":"95","min_held_out_samples":30,"candidate":{"held_out_successes":9,"held_out_trials":10},"baseline":{"held_out_successes":5,"held_out_trials":10}}"#,
    )
    .unwrap();
    let bad_prom = run_wrela(&[
        "promote",
        "--spec",
        clean_spec.to_str().unwrap(),
        "--receipt",
        &r_better.receipt_id.to_hex(),
        "--critic-eval",
        bad_eval_file.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
    ]);
    assert!(
        !bad_prom.status.success(),
        "underpowered critic eval MUST block promotion"
    );

    let good_eval_file = repo.join("good_eval.json");
    fs::write(
        &good_eval_file,
        r#"{"kind":"binomial","direction":"maximize","confidence":"95","min_held_out_samples":30,"candidate":{"held_out_successes":58,"held_out_trials":60},"baseline":{"held_out_successes":30,"held_out_trials":60}}"#,
    )
    .unwrap();
    let good_prom = run_wrela_json(&[
        "promote",
        "--spec",
        clean_spec.to_str().unwrap(),
        "--receipt",
        &r_better.receipt_id.to_hex(),
        "--critic-eval",
        good_eval_file.to_str().unwrap(),
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(
        good_prom.req_str("receipt_id").unwrap(),
        r_better.receipt_id.to_hex()
    );
    assert!(
        good_prom
            .req_object("statistical_gate")
            .unwrap()
            .req_bool("accepted")
            .unwrap()
    );

    // 2. Seed a stale-epoch app head and verify `wrela inspect --root <dir>` enforces `kernel_id` match!
    let stale_spec_p = repo.join("stale_spec.wrela");
    let stale_spec_bytes = b"spec stale_spec {\n  input xs: Array<U64>[1..8]\n  output res: U64\n  ensure res == sum(xs)\n  budget steps <= 20 * len(xs) + 32\n}\n";
    fs::write(&stale_spec_p, stale_spec_bytes).unwrap();
    let stale_checked = check_bytes(stale_spec_bytes, &defaults).unwrap();
    let prior_kid = CoreKernelId::new(admit_sha256(b"prior_epoch_for_inspect"));
    let ret42_words = [0x02a0_0513u32, 0x0000_8067u32];
    let ret42_bytes = encode_program_bytes(&ret42_words);
    let stale_rcpt = AdmissionReceipt::new(
        ReceiptBody {
            schema_version: 1,
            kind: ReceiptKind::AppAdmission,
            behavior_id: Some(to_admit_behavior_id(stale_checked.behavior_id)),
            deploy_id: Some(to_admit_deploy_id(stale_checked.deploy_id)),
            core_kernel_id: prior_kid,
            target_cone_id: TargetConeId::empty(),
            target_modules: Vec::new(),
            checker_mode: "root".into(),
            sandboxed: true,
            spec_digest: Some(admit_sha256(stale_spec_bytes)),
            bin_digest: admit_sha256(&ret42_bytes),
            challenge_export_digest: Some(admit_sha256(k1_ch)),
            proof_export_digest: Some(admit_sha256(k1_pf)),
            solution_source_digest: None,
            stdlib_digest: None,
            cost_bound: AdmitCostBound::from_linear(0, 2, 0, 0, 0, 1, 0, 0),
            min_n: 1,
            representative_n: 8,
            representative_cost: AdmitCostVec {
                alu: 2,
                mem: 0,
                branch: 1,
                mul_div: 0,
            },
            code_bytes: ret42_bytes.len() as u64,
            composition_style: CompositionStyle::Standalone,
            niche: classify_rv64_niche(&ret42_words, false, CompositionStyle::Standalone),
            kernels_ok: 6,
            kernels_total: 6,
            kernel_names: six_kernels(),
            source_authority: None,
            checker_version: None,
            authored_provenance: None,
        },
        ReceiptTelemetry::now(1),
    );
    fix_admit_app(
        &cas,
        &stale_rcpt,
        &[stale_spec_bytes, &ret42_bytes, k1_ch, k1_pf],
    );

    let app_slot =
        HeadSlot::App(to_admit_behavior_id(clean_checked.behavior_id)).canonical_slot_key();
    let insp_ok = run_wrela_json(&[
        "inspect",
        &app_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert!(insp_ok.req_bool("kernel_id_matches").unwrap());

    let stale_app_slot =
        HeadSlot::App(to_admit_behavior_id(stale_checked.behavior_id)).canonical_slot_key();
    let insp_stale = run_wrela(&[
        "inspect",
        &stale_app_slot,
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        !insp_stale.status.success(),
        "inspect --root MUST fail closed on stale-epoch head"
    );

    // 3. `wrela gc --root <dir>` prunes stale `.wrela-runtime/cache/<other_kid>` while keeping current `<kid>`!
    let stale_cache = repo.join(
        ".wrela-runtime/cache/0000000000000000000000000000000000000000000000000000000000000000",
    );
    let live_cache = repo.join(".wrela-runtime/cache").join(kid.to_hex());
    fs::create_dir_all(&stale_cache).unwrap();
    fs::create_dir_all(&live_cache).unwrap();
    fs::write(
        stale_cache.join("base_cone.ndjson.zst"),
        b"STALE_CACHE_DATA",
    )
    .unwrap();
    fs::write(live_cache.join("base_cone.ndjson.zst"), b"LIVE_CACHE_DATA").unwrap();

    let gc_dry = run_wrela_json(&[
        "gc",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--dry-run",
        "--json",
    ]);
    assert_eq!(gc_dry.req_u64("pruned_cache_dirs").unwrap(), 1);
    assert!(
        stale_cache.exists(),
        "dry-run gc must NOT delete stale cache"
    );

    let gc_real = run_wrela_json(&[
        "gc",
        "--cas",
        cas_dir.to_str().unwrap(),
        "--root",
        repo.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(gc_real.req_u64("pruned_cache_dirs").unwrap(), 1);
    assert!(gc_real.req_u64("reclaimed_cache_bytes").unwrap() >= 16);
    assert!(
        !stale_cache.exists(),
        "gc --root MUST delete stale cache dir"
    );
    assert!(
        live_cache.exists(),
        "gc --root MUST preserve current kernel_id cache dir"
    );

    let _ = fs::remove_dir_all(&repo);
}
