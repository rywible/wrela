//! Live 6-kernel end-to-end CLI tests for TargetId binding, dual RV64 profiles
//! (`rv64im` and `rv64im_standard_16m`) under ONE `BehaviorId`, `wrela select`,
//! `wrela ls --json`, `wrela run --target`, `wrela rollback`, GC protection,
//! and transitive `WrelaTargets` closure via `--prooflib`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::cas::CasStore;
use wrela_admit::json::parse_json;

static CLI_SEL_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn temp_dir(tag: &str) -> PathBuf {
    let seq = CLI_SEL_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "wrela_cli_target_sel_{tag}_{}_{}",
        std::process::id(),
        seq
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Builds a real zero-sorry 6-kernel `rv64im_standard_16m` Solution.lean for `min_u64`
/// by adapting `cas_seed/canonical/min_u64/Solution.lean` to `WrelaCore.TargetMachine.rv64Standard16mFrame`.
fn build_min_u64_16m_solution(root: &Path) -> String {
    let base = fs::read_to_string(root.join("cas_seed/canonical/min_u64/Solution.lean")).unwrap();
    base.replace(
        "import WrelaCore.Core.Canonical",
        "import WrelaCore.Core.Canonical\nimport WrelaCore.TargetMachine",
    )
    .replace("target := \"rv64im\"", "target := \"rv64im_standard_16m\"")
    .replace("maxMemBytes := 4096", "maxMemBytes := 16777216")
    .replace(
        "WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame",
        "WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.TargetMachine.rv64Standard16mFrame",
    )
    .replace(
        "initPureStateAtFrame standardFrame",
        "initPureStateAtFrame WrelaCore.TargetMachine.rv64Standard16mFrame",
    )
    .replace(
        "HALT_ADDR",
        "WrelaCore.TargetMachine.rv64Standard16mFrame.haltAddr",
    )
}

#[test]
fn live_six_kernel_two_rv64_profiles_one_behavior_select_run_and_gc() {
    let root = repo_root();
    let dir = temp_dir("live_two_profiles");
    let cas_dir = dir.join(".cas");
    let wrela_bin = env!("CARGO_BIN_EXE_wrela");

    let seed_dir = root.join("cas_seed/canonical/min_u64");
    let spec_64k_path = seed_dir.join("spec.wrela");
    let sol_64k_path = seed_dir.join("Solution.lean");
    let prog_path = seed_dir.join("prog.bin");
    let cost_str = fs::read_to_string(seed_dir.join("cost.txt"))
        .unwrap()
        .trim()
        .to_string();

    // Author a second spec for the EXACT SAME canonical behavior targeting `rv64im_standard_16m`.
    let spec_64k_src = fs::read_to_string(&spec_64k_path).unwrap();
    let spec_16m_src = spec_64k_src
        .replace("target rv64im;", "target rv64im_standard_16m;")
        .replace("max_mem_bytes <= 4096;", "max_mem_bytes <= 16777216;");
    let spec_16m_path = dir.join("spec_16m.wrela");
    let sol_16m_path = dir.join("Solution_16m.lean");
    fs::write(&spec_16m_path, &spec_16m_src).unwrap();
    fs::write(&sol_16m_path, build_min_u64_16m_solution(&root)).unwrap();

    // 1. Live 6-kernel admit `rv64im` candidate into fresh `.cas/`.
    let admit_64k = Command::new(wrela_bin)
        .args([
            "admit",
            "--spec",
            spec_64k_path.to_str().unwrap(),
            "--bin",
            prog_path.to_str().unwrap(),
            "--solution-lean",
            sol_64k_path.to_str().unwrap(),
            "--cost",
            &cost_str,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        admit_64k.status.success(),
        "live 6-kernel admit rv64im failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&admit_64k.stdout),
        String::from_utf8_lossy(&admit_64k.stderr)
    );
    let j_64k = parse_json(std::str::from_utf8(&admit_64k.stdout).unwrap()).unwrap();
    let bid_hex = j_64k
        .get("behavior_id")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    let rid_64k = j_64k
        .get("receipt_id")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    let tid_64k = j_64k
        .get("target_id")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    assert_eq!(
        j_64k.get("memory_mode").unwrap().as_str().unwrap(),
        "private"
    );
    assert_eq!(
        j_64k.get("mem_profile").unwrap().as_str().unwrap(),
        "standard_64k"
    );

    // 2. Live 6-kernel admit `rv64im_standard_16m` candidate for the EXACT SAME BehaviorId!
    let admit_16m = Command::new(wrela_bin)
        .args([
            "admit",
            "--spec",
            spec_16m_path.to_str().unwrap(),
            "--bin",
            prog_path.to_str().unwrap(),
            "--solution-lean",
            sol_16m_path.to_str().unwrap(),
            "--cost",
            &cost_str,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        admit_16m.status.success(),
        "live 6-kernel admit rv64im_standard_16m failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&admit_16m.stdout),
        String::from_utf8_lossy(&admit_16m.stderr)
    );
    let j_16m = parse_json(std::str::from_utf8(&admit_16m.stdout).unwrap()).unwrap();
    assert_eq!(
        j_16m.get("behavior_id").unwrap().as_str().unwrap(),
        bid_hex,
        "both targets must share the exact same BehaviorId"
    );
    let rid_16m = j_16m
        .get("receipt_id")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    let tid_16m = j_16m
        .get("target_id")
        .unwrap()
        .as_str()
        .unwrap()
        .to_string();
    assert_ne!(
        tid_64k, tid_16m,
        "distinct RV64 profiles must have distinct TargetIds"
    );
    assert_ne!(rid_64k, rid_16m);
    assert_eq!(
        j_16m.get("memory_mode").unwrap().as_str().unwrap(),
        "private"
    );
    assert_eq!(
        j_16m.get("mem_profile").unwrap().as_str().unwrap(),
        "standard_16m"
    );

    // 3. `wrela ls --json` exposes both indexed candidates for the BehaviorId.
    let ls_out = Command::new(wrela_bin)
        .args([
            "ls",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        ls_out.status.success(),
        "wrela ls failed: {}",
        String::from_utf8_lossy(&ls_out.stderr)
    );
    let ls_json = parse_json(std::str::from_utf8(&ls_out.stdout).unwrap()).unwrap();
    let indexed_behaviors = ls_json
        .get("indexed_candidates")
        .unwrap()
        .as_array()
        .unwrap();
    assert_eq!(indexed_behaviors.len(), 1);
    let cands = indexed_behaviors[0]
        .get("candidates")
        .unwrap()
        .as_array()
        .unwrap();
    assert_eq!(cands.len(), 2);

    // 4. `wrela select` deterministically chooses each target profile.
    for (tname, expected_rid, expected_tid) in [
        ("rv64im", rid_64k.as_str(), tid_64k.as_str()),
        ("rv64im_standard_16m", rid_16m.as_str(), tid_16m.as_str()),
    ] {
        let sel = Command::new(wrela_bin)
            .args([
                "select",
                "--behavior",
                &bid_hex,
                "--target",
                tname,
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            sel.status.success(),
            "wrela select --target {tname} failed: {}",
            String::from_utf8_lossy(&sel.stderr)
        );
        let sj = parse_json(std::str::from_utf8(&sel.stdout).unwrap()).unwrap();
        let chosen = sj.get("selected").unwrap();
        assert_eq!(
            chosen.get("receipt_id").unwrap().as_str().unwrap(),
            expected_rid
        );
        assert_eq!(
            chosen.get("target_id").unwrap().as_str().unwrap(),
            expected_tid
        );
        assert_eq!(
            chosen.get("memory_mode").unwrap().as_str().unwrap(),
            "private"
        );
    }

    // 5. `wrela select` fails closed for restricted/unrecognized target and unsupported memory mode.
    for bad_args in [
        vec!["--target", "wasm_frame_adapter"],
        vec!["--target", "wasm_relaxed_simd"],
        vec!["--memory-mode", "shared_regions"],
    ] {
        let mut args = vec![
            "select",
            "--behavior",
            &bid_hex,
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ];
        args.extend(bad_args);
        let bad = Command::new(wrela_bin).args(&args).output().unwrap();
        assert!(
            !bad.status.success(),
            "expected fail-closed refusal for {args:?}"
        );
    }

    // 6. Live `wrela run` executes BOTH `rv64im` AND `rv64im_standard_16m` under bwrap + seccomp + qemu!
    for (spec_p, tname, expected_rid, expected_tid) in [
        (&spec_64k_path, "rv64im", rid_64k.as_str(), tid_64k.as_str()),
        (
            &spec_16m_path,
            "rv64im_standard_16m",
            rid_16m.as_str(),
            tid_16m.as_str(),
        ),
    ] {
        let run_out = Command::new(wrela_bin)
            .args([
                "run",
                "--spec",
                spec_p.to_str().unwrap(),
                "--target",
                tname,
                "--args",
                "42,17",
                "--cas",
                cas_dir.to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
                "--json",
            ])
            .output()
            .unwrap();
        assert!(
            run_out.status.success(),
            "wrela run --target {tname} failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        );
        let rj = parse_json(std::str::from_utf8(&run_out.stdout).unwrap()).unwrap();
        assert_eq!(
            rj.get("receipt_id").unwrap().as_str().unwrap(),
            expected_rid
        );
        assert_eq!(rj.get("target_id").unwrap().as_str().unwrap(), expected_tid);
        assert_eq!(rj.get("memory_mode").unwrap().as_str().unwrap(), "private");
        assert_eq!(rj.get("result").unwrap().as_u64().unwrap(), 17);
    }

    // 7. `wrela gc` protects ALL indexed candidates across BOTH target scopes!
    let gc_out = Command::new(wrela_bin)
        .args([
            "gc",
            "--cas",
            cas_dir.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .output()
        .unwrap();
    assert!(
        gc_out.status.success(),
        "wrela gc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&gc_out.stdout),
        String::from_utf8_lossy(&gc_out.stderr)
    );
    let gc_json = parse_json(std::str::from_utf8(&gc_out.stdout).unwrap()).unwrap();
    assert_eq!(
        gc_json
            .get("deleted_receipts")
            .or_else(|| gc_json.get("removed_receipts"))
            .and_then(|v| v.as_u64())
            .unwrap_or(0),
        0
    );
    let cas = CasStore::new(&cas_dir);
    assert!(
        cas.receipt_path(wrela_admit::sha256::Digest::from_hex(&rid_64k).unwrap())
            .exists()
    );
    assert!(
        cas.receipt_path(wrela_admit::sha256::Digest::from_hex(&rid_16m).unwrap())
            .exists()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn indirect_target_cone_through_prooflib_is_captured_in_target_cone_id() {
    let root = repo_root();
    let dir = temp_dir("indirect_target_cone");
    let wrela_bin = env!("CARGO_BIN_EXE_wrela");

    // Create a prooflib module that imports `WrelaTargets.Isa.Quantum`,
    // and a proof that imports ONLY that prooflib (no direct WrelaTargets import in Solution.lean!).
    let lib_src = "\
import WrelaTargets.Isa.Quantum
namespace IndirectQuantumLib
theorem qubit_helper : WrelaTargets.Isa.Quantum.DyadicCyc.eqv { a := 0, b := 0, c := 0, d := 0, k := 0 } { a := 0, b := 0, c := 0, d := 0, k := 0 } := by
  exact ⟨rfl, rfl, rfl, rfl⟩
end IndirectQuantumLib
";
    let lib_path = dir.join("IndirectQuantumLib.lean");
    fs::write(&lib_path, lib_src).unwrap();

    // Verify prooflib via wrela-admit (adjacent to wrela).
    let admit_bin = Path::new(wrela_bin).parent().unwrap().join("wrela-admit");
    let olean_out = dir.join("IndirectQuantumLib.olean");
    let vlib = Command::new(&admit_bin)
        .args([
            "verify-stdlib",
            "--name",
            "IndirectQuantumLib",
            "--source",
            lib_path.to_str().unwrap(),
            "--out-olean",
            olean_out.to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        vlib.status.success(),
        "verify-stdlib failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&vlib.stdout),
        String::from_utf8_lossy(&vlib.stderr)
    );
    let vlib_json = parse_json(std::str::from_utf8(&vlib.stdout).unwrap()).unwrap();
    let lib_cone_mods: Vec<String> = vlib_json
        .get("target_modules")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert!(
        lib_cone_mods
            .iter()
            .any(|m| m == "WrelaTargets.Isa.Quantum"),
        "verify-stdlib must capture WrelaTargets.Isa.Quantum in target_modules, got {lib_cone_mods:?}"
    );

    // Now verify a challenge/solution that imports IndirectQuantumLib (without directly importing WrelaTargets!).
    let chal_src = "theorem main_thm : True := sorry\n";
    let sol_src = "\
import IndirectQuantumLib
theorem main_thm : True := by
  have _ := IndirectQuantumLib.qubit_helper
  trivial
";
    let chal_path = dir.join("Challenge.lean");
    let sol_path = dir.join("Solution.lean");
    fs::write(&chal_path, chal_src).unwrap();
    fs::write(&sol_path, sol_src).unwrap();

    let vch = Command::new(&admit_bin)
        .args([
            "verify-challenge",
            "--challenge-lean",
            chal_path.to_str().unwrap(),
            "--solution-lean",
            sol_path.to_str().unwrap(),
            "--prooflib-olean",
            &format!("IndirectQuantumLib={}", olean_out.to_str().unwrap()),
            "--prooflib-source",
            &format!("IndirectQuantumLib={}", lib_path.to_str().unwrap()),
            "--defs",
            "",
            "--theorems",
            "main_thm",
            "--root",
            root.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        vch.status.success(),
        "verify-challenge with indirect WrelaTargets prooflib failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&vch.stdout),
        String::from_utf8_lossy(&vch.stderr)
    );
    let vch_json = parse_json(std::str::from_utf8(&vch.stdout).unwrap()).unwrap();
    let ch_cone_mods: Vec<String> = vch_json
        .get("target_modules")
        .unwrap()
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    assert!(
        ch_cone_mods.iter().any(|m| m == "WrelaTargets.Isa.Quantum"),
        "verify-challenge MUST transitively capture WrelaTargets.Isa.Quantum imported through --prooflib, got {ch_cone_mods:?}"
    );

    let _ = fs::remove_dir_all(&dir);
}
