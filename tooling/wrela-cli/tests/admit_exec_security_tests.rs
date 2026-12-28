//! Security tests for hardened Tier 2A `wrela` -> Tier 0A `wrela-admit` subprocess invocation.
//!
//! Verifies:
//! 1. Executable decoy `wrela-admit` placed FIRST on `PATH` is completely ignored (zero marker
//!    file written, real adjacent `wrela-admit` runs cleanly).
//! 2. Adjacent symlink `wrela-admit` next to a copied `wrela` binary fails closed.
//! 3. Missing adjacent `wrela-admit` fails closed even when real `wrela-admit` is on `PATH`.
//! 4. `.env_clear()` strips hostile environment variables (`LD_PRELOAD`, `LD_LIBRARY_PATH`,
//!    `PYTHONPATH`, `BASH_ENV`, custom secrets) before executing `wrela-admit`.

use std::env;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use wrela_admit::json::parse_json;

static SEC_SEQ: AtomicU64 = AtomicU64::new(0);
/// Prevents Linux multi-threaded fork/write `ETXTBSY` races across sibling tests.
static EXEC_WRITE_LOCK: Mutex<()> = Mutex::new(());

fn write_exec_file(path: &Path, bytes: &[u8]) {
    let _g = EXEC_WRITE_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    fs::write(path, bytes).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn copy_exec_file(src: &Path, dst: &Path) {
    let _g = EXEC_WRITE_LOCK.lock().unwrap_or_else(|p| p.into_inner());
    fs::copy(src, dst).unwrap();
    fs::set_permissions(dst, fs::Permissions::from_mode(0o755)).unwrap();
}

fn run_cmd_retry_etxtbsy(cmd: &mut Command, label: &str) -> Output {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for _ in 0..8 {
        let res = {
            let _g = EXEC_WRITE_LOCK.lock().unwrap_or_else(|p| p.into_inner());
            cmd.spawn()
        };
        match res {
            Ok(child) => return child.wait_with_output().expect(label),
            Err(e) if e.raw_os_error() == Some(26) => std::thread::sleep(Duration::from_millis(15)),
            Err(e) => panic!("{label}: {e}"),
        }
    }
    cmd.output().expect(label)
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn fresh_temp_dir(tag: &str) -> PathBuf {
    let seq = SEC_SEQ.fetch_add(1, Ordering::Relaxed);
    let d = env::temp_dir().join(format!(
        "wrela_admit_exec_sec_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    d
}

fn wrela_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_wrela"))
}

#[test]
fn path_decoy_wrela_admit_is_completely_ignored_in_favor_of_adjacent_binary() {
    let tmp = fresh_temp_dir("path_decoy");
    let decoy_bin_dir = tmp.join("decoy_bin");
    fs::create_dir_all(&decoy_bin_dir).unwrap();
    let marker = tmp.join("DECOY_EXECUTED");
    let decoy_admit = decoy_bin_dir.join("wrela-admit");
    write_exec_file(
        &decoy_admit,
        format!(
            "#!/bin/sh\necho PWNED > \"{}\"\nexit 42\n",
            marker.display()
        )
        .as_bytes(),
    );

    let orig_path = env::var("PATH").unwrap_or_default();
    let poisoned_path = format!("{}:{orig_path}", decoy_bin_dir.display());
    let root = repo_root();

    // `wrela capabilities --json` delegates `resolve-env` to `wrela-admit`!
    let mut cmd = Command::new(wrela_bin());
    cmd.args(["capabilities", "--root", root.to_str().unwrap(), "--json"])
        .env("PATH", &poisoned_path);
    let out = run_cmd_retry_etxtbsy(&mut cmd, "spawn wrela capabilities with decoy PATH");
    assert!(
        out.status.success(),
        "wrela capabilities must ignore PATH decoy and invoke adjacent wrela-admit:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert!(
        !marker.exists(),
        "PATH decoy wrela-admit MUST NOT have been executed!"
    );
    let doc = parse_json(String::from_utf8_lossy(&out.stdout).trim()).unwrap();
    assert!(doc.get("core_kernel_id").is_some());

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn missing_or_symlink_adjacent_wrela_admit_fails_closed_even_with_real_bin_on_path() {
    let tmp = fresh_temp_dir("symlink_and_missing");
    let real_wrela = wrela_bin();
    let real_admit_dir = real_wrela.parent().unwrap();
    let real_admit = real_admit_dir.join("wrela-admit");
    assert!(
        real_admit.is_file(),
        "expected built wrela-admit at {}",
        real_admit.display()
    );

    let isolated_dir = tmp.join("isolated");
    fs::create_dir_all(&isolated_dir).unwrap();
    let copied_wrela = isolated_dir.join("wrela");
    copy_exec_file(&real_wrela, &copied_wrela);

    let orig_path = env::var("PATH").unwrap_or_default();
    let path_with_real_admit = format!("{}:{orig_path}", real_admit_dir.display());
    let root = repo_root();

    // 1. No adjacent wrela-admit -> MUST fail closed even though real wrela-admit is FIRST on PATH!
    let mut cmd_missing = Command::new(&copied_wrela);
    cmd_missing
        .args([
            "capabilities",
            "--warm-cache",
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .env("PATH", &path_with_real_admit);
    let out_missing = run_cmd_retry_etxtbsy(
        &mut cmd_missing,
        "spawn isolated wrela without adjacent wrela-admit",
    );
    assert!(
        !out_missing.status.success(),
        "isolated wrela without adjacent wrela-admit MUST fail closed"
    );
    let err_missing = String::from_utf8_lossy(&out_missing.stderr);
    assert!(
        err_missing.contains("adjacent Tier 0A binary"),
        "expected adjacent-binary error, got: {err_missing}"
    );

    // 2. Symlink at adjacent wrela-admit -> MUST fail closed!
    let sym_admit = isolated_dir.join("wrela-admit");
    symlink(&real_admit, &sym_admit).unwrap();
    let mut cmd_sym = Command::new(&copied_wrela);
    cmd_sym
        .args([
            "capabilities",
            "--warm-cache",
            "--root",
            root.to_str().unwrap(),
            "--json",
        ])
        .env("PATH", &path_with_real_admit);
    let out_sym = run_cmd_retry_etxtbsy(
        &mut cmd_sym,
        "spawn isolated wrela with symlinked wrela-admit",
    );
    assert!(
        !out_sym.status.success(),
        "symlinked adjacent wrela-admit MUST fail closed"
    );
    let err_sym = String::from_utf8_lossy(&out_sym.stderr);
    assert!(
        err_sym.contains("refusing symlink"),
        "expected symlink refusal error, got: {err_sym}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn env_clear_strips_hostile_env_vars_across_wrela_admit_boundary() {
    let tmp = fresh_temp_dir("env_clear");
    let real_wrela = wrela_bin();
    let isolated_dir = tmp.join("isolated");
    fs::create_dir_all(&isolated_dir).unwrap();
    let copied_wrela = isolated_dir.join("wrela");
    copy_exec_file(&real_wrela, &copied_wrela);

    // Place a regular non-symlink spy binary at adjacent `wrela-admit` ONLY inside this isolated
    // test copy to inspect the EXACT environment passed across `.env_clear()`.
    let env_dump = tmp.join("received_env.txt");
    let spy_admit = isolated_dir.join("wrela-admit");
    write_exec_file(
        &spy_admit,
        format!(
            "#!/bin/sh\nenv > \"{}\"\nprintf '{{\"lean\":\"\",\"lake\":\"\",\"leanexport\":\"\"}}\\n'\n",
            env_dump.display()
        )
        .as_bytes(),
    );

    let root = repo_root();
    let mut cmd = Command::new(&copied_wrela);
    cmd.args(["capabilities", "--root", root.to_str().unwrap(), "--json"])
        .env("LD_PRELOAD", "/nonexistent/evil.so")
        .env("LD_LIBRARY_PATH", "/nonexistent/evil_lib")
        .env("PYTHONPATH", "/nonexistent/evil_py")
        .env("BASH_ENV", "/nonexistent/evil.sh")
        .env("WRELA_SUPER_SECRET_TOKEN", "top_secret_value_12345");
    let out = run_cmd_retry_etxtbsy(&mut cmd, "spawn isolated wrela with hostile env");
    assert!(
        out.status.success(),
        "isolated wrela spy run failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let dumped = fs::read_to_string(&env_dump).expect("spy env dump must exist");
    for forbidden in [
        "LD_PRELOAD",
        "LD_LIBRARY_PATH",
        "PYTHONPATH",
        "BASH_ENV",
        "WRELA_SUPER_SECRET_TOKEN",
        "top_secret_value_12345",
    ] {
        assert!(
            !dumped.contains(forbidden),
            "hostile env '{forbidden}' leaked into wrela-admit! dumped env:\n{dumped}"
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
