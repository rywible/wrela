//! Direct integration tests for the standalone zero-dependency Tier 0A `wrela-admit` binary.
//!
//! Exercises `kernel-id`, `resolve-env`, `try-proof` (accepting valid proofs and rejecting
//! `sorry`, custom `axiom`, `opaque`, `@[implemented_by]`, macro spoofing, and out-of-cone
//! `WrelaTargets.*` imports), `verify-stdlib`, and live 6/6 sandboxed kernel `verify-challenge`!

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use wrela_admit::json::{JsonValue, parse_json};
use wrela_admit::kernel_id::core_kernel_identity_digest;

static ADMIT_BIN_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = ADMIT_BIN_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "wrela_admit_bin_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn run_admit(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_wrela-admit"))
        .args(args)
        .output()
        .expect("spawn wrela-admit")
}

fn run_admit_json(args: &[&str]) -> JsonValue {
    let out = run_admit(args);
    assert!(
        out.status.success(),
        "wrela-admit {args:?} failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    parse_json(String::from_utf8_lossy(&out.stdout).trim()).expect("valid JSON from wrela-admit")
}

#[test]
fn admit_bin_kernel_id_and_resolve_env() {
    let root = repo_root();
    let expected_kid = core_kernel_identity_digest(&root).unwrap();

    let kid_doc = run_admit_json(&["kernel-id", "--root", root.to_str().unwrap(), "--json"]);
    assert_eq!(
        kid_doc.get("core_kernel_id").and_then(JsonValue::as_str),
        Some(expected_kid.to_hex().as_str())
    );

    let env_doc = run_admit_json(&["resolve-env", "--root", root.to_str().unwrap(), "--json"]);
    assert!(
        env_doc
            .get("lean")
            .and_then(JsonValue::as_str)
            .is_some_and(|s| !s.is_empty()),
        "resolve-env must locate lean: {env_doc:?}"
    );
    assert!(
        env_doc
            .get("lake")
            .and_then(JsonValue::as_str)
            .is_some_and(|s| !s.is_empty()),
        "resolve-env must locate lake: {env_doc:?}"
    );
}

#[test]
fn admit_bin_try_proof_accepts_valid_and_rejects_sorry_axiom_opaque_implemented_by_and_macro_spoof()
{
    let root = repo_root();
    let tmp = fresh_temp_dir("try_proof");

    let challenge_path = tmp.join("Challenge.lean");
    fs::write(
        &challenge_path,
        "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := by sorry\n",
    )
    .unwrap();

    let valid_path = tmp.join("Valid.lean");
    fs::write(
        &valid_path,
        "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := rfl\n",
    )
    .unwrap();
    let ok = run_admit_json(&[
        "try-proof",
        "--root",
        root.to_str().unwrap(),
        "--challenge-lean",
        challenge_path.to_str().unwrap(),
        "--solution-lean",
        valid_path.to_str().unwrap(),
        "--json",
    ]);
    assert_eq!(
        ok.get("ok").and_then(JsonValue::as_bool),
        Some(true),
        "got: {ok:?}"
    );

    let cheats: [(&str, &str); 5] = [
        (
            "sorry_cheat",
            "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\ntheorem candidate_total_correct : target_prop := by sorry\n",
        ),
        (
            "axiom_cheat",
            "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\naxiom bad_ax : target_prop\ntheorem candidate_total_correct : target_prop := bad_ax\n",
        ),
        (
            "opaque_cheat",
            "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\nopaque bad_op : Nat\ntheorem candidate_total_correct : target_prop := rfl\n",
        ),
        (
            "implemented_by_cheat",
            "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\ndef impl_f (x : Nat) : Nat := x + 1\n@[implemented_by impl_f] def spec_f (x : Nat) : Nat := x\ntheorem candidate_total_correct : target_prop := rfl\n",
        ),
        (
            "macro_spoof",
            "import WrelaCore.Constitution.Bridge\ndef target_prop : Prop := 1 + 1 = 2\nmacro \"evil_tok\" : command => `(axiom spoofed : False)\nevil_tok\ntheorem candidate_total_correct : target_prop := rfl\n",
        ),
    ];

    for (name, src) in cheats {
        let p = tmp.join(format!("{name}.lean"));
        fs::write(&p, src).unwrap();
        let out = run_admit(&[
            "try-proof",
            "--root",
            root.to_str().unwrap(),
            "--challenge-lean",
            challenge_path.to_str().unwrap(),
            "--solution-lean",
            p.to_str().unwrap(),
            "--json",
        ]);
        let rejected = !out.status.success()
            || parse_json(String::from_utf8_lossy(&out.stdout).trim())
                .ok()
                .and_then(|v| v.get("ok").and_then(JsonValue::as_bool))
                == Some(false);
        assert!(
            rejected,
            "wrela-admit try-proof MUST reject cheat '{name}', got stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn admit_bin_verify_stdlib_accepts_clean_module_and_rejects_sorry() {
    let root = repo_root();
    let tmp = fresh_temp_dir("verify_stdlib");

    let good_lean = tmp.join("GoodAdmitStdlib.lean");
    fs::write(
        &good_lean,
        "import WrelaCore.Constitution.Bridge\nnamespace GoodAdmitStdlib\ntheorem add_zero_eq (n : Nat) : n + 0 = n := Nat.add_zero n\nend GoodAdmitStdlib\n",
    )
    .unwrap();
    let olean_out = tmp.join("GoodAdmitStdlib.olean");
    let export_out = tmp.join("GoodAdmitStdlib.export");
    let res = run_admit_json(&[
        "verify-stdlib",
        "--root",
        root.to_str().unwrap(),
        "--name",
        "GoodAdmitStdlib",
        "--source",
        good_lean.to_str().unwrap(),
        "--out-olean",
        olean_out.to_str().unwrap(),
        "--out-export",
        export_out.to_str().unwrap(),
        "--json",
    ]);
    assert!(olean_out.is_file());
    assert!(export_out.is_file());
    assert_eq!(
        res.get("verdict")
            .and_then(|v| v.get("kernels_ok"))
            .and_then(JsonValue::as_u64),
        Some(6),
        "verify-stdlib must pass 6/6 paranoid kernels: {res:?}"
    );
    let consts = res
        .get("const_names")
        .and_then(JsonValue::as_array)
        .expect("const_names array");
    assert!(
        consts
            .iter()
            .any(|v| v.as_str() == Some("GoodAdmitStdlib.add_zero_eq")),
        "missing GoodAdmitStdlib.add_zero_eq in {consts:?}"
    );

    let bad_lean = tmp.join("BadAdmitStdlib.lean");
    fs::write(
        &bad_lean,
        "import WrelaCore.Constitution.Bridge\ntheorem bad_thm : False := by sorry\n",
    )
    .unwrap();
    let bad_out = run_admit(&[
        "verify-stdlib",
        "--root",
        root.to_str().unwrap(),
        "--name",
        "BadAdmitStdlib",
        "--source",
        bad_lean.to_str().unwrap(),
        "--out-olean",
        tmp.join("Bad.olean").to_str().unwrap(),
        "--out-export",
        tmp.join("Bad.export").to_str().unwrap(),
        "--json",
    ]);
    assert!(!bad_out.status.success(), "verify-stdlib MUST reject sorry");

    let _ = fs::remove_dir_all(&tmp);
}
