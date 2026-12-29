#!/usr/bin/env python3
"""Shared Tier 2B parallel 6-kernel hardened-`bwrap` Lean export verifier.

Mirrors Tier 0A `tcb/wrela-admit/src/comparator/mod.rs` (`run_lake_and_parallel_kernels`):
runs `lake check --json --from-export` (or `lake comparator --json`) for `Lean default` +
`check_axioms` (+ `compare_statements`) IN PARALLEL with the 5 bundled independent kernels
(`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`), each executed inside a
hardened read-only `bwrap` sandbox with full namespace isolation and bounded output capture.

Returns the exact same JSON schema as `lake check --paranoid --json --from-export` /
`lake comparator --paranoid --json` so all Tier 2B / Tier 3 verification harnesses get
identical fail-closed 6/6 kernel guarantees at ~3-4x lower wall-clock latency.
"""

from __future__ import annotations

import concurrent.futures
import json
import os
import selectors
import shutil
import subprocess
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

PERMITTED_AXIOMS: Tuple[str, ...] = ("propext", "Quot.sound", "Classical.choice")

EXPECTED_SIX_KERNELS: Tuple[str, ...] = (
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
)

# Exact bundled parallel kernels matching `tcb/wrela-admit/src/comparator/mod.rs`.
BUNDLED_PARALLEL_KERNELS: Tuple[Tuple[str, str, Tuple[str, ...], bool], ...] = (
    ("Lean paranoid", "leanchecker-paranoid", ("--silent", "--from-export"), False),
    ("lean4lean", "lean4lean", ("--import",), False),
    ("nanoda", "nanoda_bin", (), True),
    ("con-leche", "con-leche", ("--jobs=2",), False),
    ("con-ron", "con-ron", ("--jobs=2",), False),
)

BWRAP_TMPFS_SIZE_BYTES = "67108864"  # 64 MiB
MAX_KERNEL_CAPTURE_BYTES = 32 * 1024 * 1024


def should_skip_lake_build() -> bool:
    """Return True when the caller (e.g., verify.sh upfront build) already built Lean targets."""
    return os.environ.get("WRELA_SKIP_LAKE_BUILD", "0") == "1"


def inner_jobs(default: int = 4, cap: int = 16) -> int:
    """Resolve bounded inner concurrency from `WRELA_INNER_JOBS` or CPU count."""
    raw = os.environ.get("WRELA_INNER_JOBS", "").strip()
    if raw.isdigit() and int(raw) >= 1:
        return max(1, min(cap, int(raw)))
    return max(1, min(cap, default))


def _run_bounded(
    cmd: Sequence[str],
    *,
    cwd: Optional[Path] = None,
    env: Optional[Dict[str, str]] = None,
    timeout: int = 300,
    max_bytes: int = MAX_KERNEL_CAPTURE_BYTES,
) -> Tuple[int, str, str, Optional[str]]:
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    sel = selectors.DefaultSelector()
    out_buf = bytearray()
    err_buf = bytearray()
    limit_err: Optional[str] = None
    deadline = time.monotonic() + timeout
    try:
        assert proc.stdout is not None and proc.stderr is not None
        os.set_blocking(proc.stdout.fileno(), False)
        os.set_blocking(proc.stderr.fileno(), False)
        sel.register(proc.stdout, selectors.EVENT_READ, "stdout")
        sel.register(proc.stderr, selectors.EVENT_READ, "stderr")

        while sel.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                limit_err = f"timed out after {timeout}s"
                proc.kill()
                break
            for key, _ in sel.select(timeout=min(0.25, remaining)):
                fd = key.fileobj.fileno()
                try:
                    chunk = os.read(fd, 65536)
                except BlockingIOError:
                    continue
                if not chunk:
                    sel.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                if key.data == "stdout":
                    if len(out_buf) + len(chunk) > max_bytes:
                        limit_err = f"stdout exceeded capture cap ({max_bytes} bytes)"
                        proc.kill()
                        break
                    out_buf.extend(chunk)
                else:
                    if len(err_buf) + len(chunk) > max_bytes:
                        limit_err = f"stderr exceeded capture cap ({max_bytes} bytes)"
                        proc.kill()
                        break
                    err_buf.extend(chunk)
            if limit_err is not None:
                break

        for key in list(sel.get_map().values()):
            sel.unregister(key.fileobj)
            try:
                key.fileobj.close()
            except OSError:
                pass

        rem = max(1.0, deadline - time.monotonic())
        try:
            rc = proc.wait(timeout=rem if limit_err is None else 5.0)
        except subprocess.TimeoutExpired:
            proc.kill()
            rc = proc.wait()
            if limit_err is None:
                limit_err = f"timed out after {timeout}s"
        return (
            rc,
            out_buf.decode("utf-8", errors="replace"),
            err_buf.decode("utf-8", errors="replace"),
            limit_err,
        )
    finally:
        sel.close()
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def _build_nanoda_config(export_path: Path, threads: int = 2) -> Dict[str, Any]:
    return {
        "use_stdin": False,
        "export_file_path": str(export_path.resolve()),
        "permitted_axioms": list(PERMITTED_AXIOMS),
        "unpermitted_axiom_hard_error": False,
        "num_threads": max(1, min(4, threads)),
        "nat_extension": True,
        "string_extension": True,
    }


def _run_bundled_kernel_bwrap(
    bwrap_bin: str,
    sysroot: str,
    ws_dir: Path,
    export_path: Path,
    nanoda_cfg_path: Path,
    spec: Tuple[str, str, Tuple[str, ...], bool],
    timeout: int,
) -> Tuple[str, Dict[str, Any]]:
    name, exe, extra_args, is_nanoda = spec
    sr = Path(sysroot).resolve()
    bin_path = sr / "bin" / exe
    if not bin_path.is_file():
        return name, {
            "judgement": "failure",
            "output": {"proc": {"stdout": "", "stderr": f"missing kernel binary: {bin_path}"}},
        }

    exp_abs = export_path.resolve()
    cfg_abs = nanoda_cfg_path.resolve()
    ws_abs = ws_dir.resolve()

    cmd: List[str] = [
        bwrap_bin,
        "--ro-bind", "/", "/",
    ]
    for mask in ("/home", "/root", "/tmp", "/var", "/run"):
        if os.path.exists(mask):
            cmd.extend(["--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", mask])
    cmd.extend([
        "--dev", "/dev",
        "--proc", "/proc",
        "--clearenv",
        "--unshare-all",
        "--new-session",
        "--die-with-parent",
    ])

    ro_seen: Set[str] = set()
    ro_dirs = [
        str(sr),
        os.path.realpath(str(sr)),
        str(ws_abs),
        str(exp_abs.parent),
    ]
    for d in ro_dirs:
        if d and os.path.isdir(d) and d not in ro_seen:
            ro_seen.add(d)
            cmd.extend(["--ro-bind", d, d])

    ld_parts = [str(p) for p in (sr / "lib" / "lean", sr / "lib") if p.is_dir()]
    threads = os.environ.get("LEAN_NUM_THREADS", "2").strip() or "2"
    cmd.extend([
        "--chdir", str(ws_abs),
        "--setenv", "HOME", "/tmp",
        "--setenv", "PATH", f"{sr / 'bin'}:/usr/bin:/bin",
        "--setenv", "LEAN_ABORT_ON_PANIC", "1",
        "--setenv", "LEAN_NUM_THREADS", threads,
    ])
    if ld_parts:
        cmd.extend(["--setenv", "LD_LIBRARY_PATH", ":".join(ld_parts)])

    target_arg = str(cfg_abs) if is_nanoda else str(exp_abs)
    cmd.extend(["--", str(bin_path), *extra_args, target_arg])

    rc, out, err, lim = _run_bounded(cmd, timeout=timeout)
    if lim is not None:
        return name, {
            "judgement": "failure",
            "output": {"proc": {"stdout": out, "stderr": f"{name}: {lim}\n{err}"}},
        }
    return name, {
        "judgement": "success" if rc == 0 else "failure",
        "output": {"proc": {"stdout": out, "stderr": err}},
    }


def _parse_lake_json(raw_out: str, err: str, label: str, rc: int) -> Dict[str, Any]:
    s = raw_out.strip()
    if not s:
        raise RuntimeError(f"{label} produced empty output (rc={rc}): {err[:2000]}")
    jstart = s.find("{")
    if jstart == -1:
        raise RuntimeError(f"{label} did not return JSON (rc={rc}): {s[:1000]} | {err[:1000]}")
    return json.loads(s[jstart:])


def _merge_reports(
    base_payload: Dict[str, Any],
    base_rc: int,
    extra_reports: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    sandboxed = bool(base_payload.get("sandboxed", False))
    report = base_payload.get("report")
    if not isinstance(report, dict):
        report = {}
        base_payload["report"] = report
    k_reports = report.get("kernel_reports")
    if not isinstance(k_reports, dict):
        k_reports = {}
        report["kernel_reports"] = k_reports

    for kname, kdetail in extra_reports.items():
        if kname in k_reports:
            raise RuntimeError(f"duplicate kernel report for `{kname}`")
        k_reports[kname] = kdetail

    check_ax = report.get("check_axioms")
    ax_ok = isinstance(check_ax, dict) and check_ax.get("judgement") == "success"
    all_six_ok = all(
        isinstance(k_reports.get(k), dict) and k_reports[k].get("judgement") == "success"
        for k in EXPECTED_SIX_KERNELS
    )
    base_accepted = base_rc == 0 and base_payload.get("judgement") == "accepted"

    if base_accepted and sandboxed and ax_ok and all_six_ok:
        base_payload["judgement"] = "accepted"
        base_payload["_returncode"] = 0
    else:
        base_payload["judgement"] = "rejected"
        base_payload["_returncode"] = base_rc if base_rc != 0 else 1
    return base_payload


def run_parallel_six_kernels_check(
    repo_root: Path,
    sysroot: str,
    ndjson_path: Path,
    ws_dir: Path,
    *,
    lake_bin: Optional[str] = None,
    bwrap_bin: Optional[str] = None,
    timeout: int = 600,
    pkg_name: str = "wrela_check_ws",
) -> Dict[str, Any]:
    """Run `lake check --json --from-export` in parallel with all 5 bundled paranoid kernels in bwrap."""
    bwrap = bwrap_bin or shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError("bwrap not found on PATH")
    lake = lake_bin or str(Path(sysroot) / "bin" / "lake")
    if not Path(lake).is_file():
        lake = shutil.which("lake") or "lake"

    ws_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(repo_root / "lean-toolchain", ws_dir / "lean-toolchain")
    manifest = repo_root / "lake-manifest.json"
    if manifest.is_file():
        shutil.copy2(manifest, ws_dir / "lake-manifest.json")
    (ws_dir / "lakefile.toml").write_text(
        f'name = "{pkg_name}"\nversion = "0.1.0"\n', encoding="utf-8"
    )

    exp_abs = ndjson_path.resolve()
    ncfg = ws_dir / "nanoda_config.json"
    ncfg.write_text(json.dumps(_build_nanoda_config(exp_abs)), encoding="utf-8")

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        base_fut = pool.submit(
            _run_bounded,
            [lake, "check", "--json", "--from-export", str(exp_abs)],
            cwd=ws_dir,
            timeout=timeout,
        )
        k_futs = [
            pool.submit(_run_bundled_kernel_bwrap, bwrap, sysroot, ws_dir, exp_abs, ncfg, spec, timeout)
            for spec in BUNDLED_PARALLEL_KERNELS
        ]

        base_rc, base_out, base_err, base_lim = base_fut.result()
        extra_reports: Dict[str, Dict[str, Any]] = {}
        for kf in k_futs:
            kname, kdet = kf.result()
            extra_reports[kname] = kdet

    if base_lim is not None:
        raise RuntimeError(f"lake check aborted ({base_lim}): {base_err[:1000]}")
    payload = _parse_lake_json(base_out, base_err, f"lake check ({ndjson_path.name})", base_rc)
    return _merge_reports(payload, base_rc, extra_reports)


def run_parallel_six_kernels_comparator(
    repo_root: Path,
    sysroot: str,
    cfg_path: Path,
    challenge_export: Path,
    solution_export: Path,
    ws_dir: Path,
    *,
    lake_bin: Optional[str] = None,
    bwrap_bin: Optional[str] = None,
    extra_env: Optional[Dict[str, str]] = None,
    cwd: Optional[Path] = None,
    timeout: int = 600,
) -> Dict[str, Any]:
    """Run `lake comparator --json` in parallel with all 5 bundled paranoid kernels on `solution_export`."""
    bwrap = bwrap_bin or shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError("bwrap not found on PATH")
    lake = lake_bin or str(Path(sysroot) / "bin" / "lake")
    if not Path(lake).is_file():
        lake = shutil.which("lake") or "lake"

    ws_dir.mkdir(parents=True, exist_ok=True)
    sol_abs = solution_export.resolve()
    ch_abs = challenge_export.resolve()
    ncfg = ws_dir / "nanoda_config.json"
    ncfg.write_text(json.dumps(_build_nanoda_config(sol_abs)), encoding="utf-8")

    run_env = os.environ.copy()
    if extra_env:
        run_env.update(extra_env)

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        base_fut = pool.submit(
            _run_bounded,
            [
                lake, "comparator", "--json",
                "--config", str(cfg_path.resolve()),
                "--challenge-from-export", str(ch_abs),
                "--solution-from-export", str(sol_abs),
            ],
            cwd=cwd or repo_root,
            env=run_env,
            timeout=timeout,
        )
        k_futs = [
            pool.submit(_run_bundled_kernel_bwrap, bwrap, sysroot, ws_dir, sol_abs, ncfg, spec, timeout)
            for spec in BUNDLED_PARALLEL_KERNELS
        ]

        base_rc, base_out, base_err, base_lim = base_fut.result()
        extra_reports: Dict[str, Dict[str, Any]] = {}
        for kf in k_futs:
            kname, kdet = kf.result()
            extra_reports[kname] = kdet

    if base_lim is not None:
        raise RuntimeError(f"lake comparator aborted ({base_lim}): {base_err[:1000]}")
    payload = _parse_lake_json(base_out, base_err, f"lake comparator ({solution_export.name})", base_rc)
    return _merge_reports(payload, base_rc, extra_reports)
