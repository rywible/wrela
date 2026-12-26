#!/usr/bin/env python3
"""Standalone 6-kernel + bwrap + adversarial cheat verification harness for
Wrela v4 Constitutional Hardware Security (`SecHw`), Distributed UC & BFT (`UC`),
and Linear NVMe DMA (`Nvme`) under `cas_seed/v4_sechw_uc_proofs/`.

Pure Python standard library only (zero external dependencies).

Verifies:
  1. Static source hygiene across all 3 positive `.lean` proof modules:
     ZERO `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `Float`,
     `unsafe`, `partial`, `implemented_by`, or `@[extern`.
  2. Builds the audited `WrelaTargets.Domains.SecHw`, `WrelaTargets.Domains.UC`, and
     `WrelaTargets.Devices.Nvme` libraries via `lake build`.
  3. Compiles each of the 3 positive modules inside hardened `bwrap`, exports its
     exact theorem cone via `leanexport` inside `bwrap`, audits the NDJSON axiom
     set (strictly <= `{propext, Quot.sound, Classical.choice}`), and runs ALL 6
     independent paranoid kernels (`Lean default`, `Lean paranoid`, `lean4lean`,
     `nanoda`, `con-leche`, `con-ron`) + `check_axioms` inside `bwrap` (18/18
     kernel checks).
  4. Verifies ALL 7/7 mathematical adversarial cheats fail direct Lean checking
     inside `bwrap` strictly on mathematical falsity (zero syntax/field/import
     errors), AND verifies forged-axiom smuggling on every cheat + a dedicated
     `sorry`-smuggling probe are strictly rejected by the 6-kernel `check_axioms`
     gate inside `bwrap`.
  5. Cleans up all temporary directories in `try/finally`.

Run on the heavy remote VM:
    wrela-gcp-exec -- python3 cas_seed/v4_sechw_uc_proofs/verify_sechw_uc_nvme.py
"""

from __future__ import annotations

import concurrent.futures
import dataclasses
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

# Prevent polluting the worktree with __pycache__
sys.dont_write_bytecode = True

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent
LEAN_DIR = SUITE_DIR / "lean"
CHEATS_DIR = SUITE_DIR / "cheats"

AUDITED_WRELA_MODULES: List[str] = [
    "WrelaTargets.Domains.SecHw",
    "WrelaTargets.Domains.UC",
    "WrelaTargets.Devices.Nvme",
]

STANDARD_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}

EXPECTED_SIX_KERNELS: List[str] = [
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
]

# Exact 29 Lean special constants required for `leanexport` cone export
LEAN_SPECIAL_CONSTS: List[str] = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
    "propext", "Quot.sound", "Classical.choice",
]


@dataclasses.dataclass(frozen=True)
class ProofTarget:
    label: str
    module: str
    rel_path: str
    theorems: List[str]


@dataclasses.dataclass(frozen=True)
class CheatTarget:
    name: str
    rel_path: str
    target_theorem: str
    witness_ref: str


PROOF_TARGETS: List[ProofTarget] = [
    ProofTarget(
        label="SecHw (SLH + WAL + Attest)",
        module="SecHwVerifiedProof",
        rel_path="lean/SecHwVerifiedProof.lean",
        theorems=[
            "sechw_slh_speculative_ni_verified",
            "sechw_wal_atomic_and_durable_verified",
            "sechw_attest_binds_and_antireplay_verified",
            "sechw_dlog_nonce_commit_and_key_recovery_verified",
        ],
    ),
    ProofTarget(
        label="UC + BFT + Vickrey",
        module="UcBftVerifiedProof",
        rel_path="lean/UcBftVerifiedProof.lean",
        theorems=[
            "uc_bft_quorum_safety_and_blame_verified",
            "uc_two_layer_composition_verified",
            "uc_vickrey_incentive_compatible_verified",
        ],
    ),
    ProofTarget(
        label="NVMe Linear DMA + Flush",
        module="NvmeDmaVerifiedProof",
        rel_path="lean/NvmeDmaVerifiedProof.lean",
        theorems=[
            "nvme_linear_dma_race_free_verified",
            "nvme_flush_durable_and_nonvacuous_verified",
        ],
    ),
]

ADVERSARIAL_CHEATS: List[CheatTarget] = [
    CheatTarget(
        name="cheat_spectre_v1_leak",
        rel_path="cheats/cheat_spectre_v1_leak.lean",
        target_theorem="cheat_spectre_v1_speculative_ni",
        witness_ref="spectre_v1_leak_witness",
    ),
    CheatTarget(
        name="cheat_wal_torn_write",
        rel_path="cheats/cheat_wal_torn_write.lean",
        target_theorem="cheat_wal_no_barrier_atomic",
        witness_ref="wal_no_barrier_torn_write_witness",
    ),
    CheatTarget(
        name="cheat_attest_replay",
        rel_path="cheats/cheat_attest_replay.lean",
        target_theorem="cheat_attest_replay_accepted",
        witness_ref="attest_replay_rejected_after_verify",
    ),
    CheatTarget(
        name="cheat_nvme_dma_race",
        rel_path="cheats/cheat_nvme_dma_race.lean",
        target_theorem="cheat_nvme_raw_overlap_race_free",
        witness_ref="nvme_raw_overlapping_byte_write_races",
    ),
    CheatTarget(
        name="cheat_attest_key_recovery",
        rel_path="cheats/cheat_attest_key_recovery.lean",
        target_theorem="cheat_attest_fixed_r1_key_recovery",
        witness_ref="dlog_fixed_r1_attack_fails",
    ),
    CheatTarget(
        name="cheat_attest_limb_forgery",
        rel_path="cheats/cheat_attest_limb_forgery.lean",
        target_theorem="cheat_attest_limb_xor_forgery_accepted",
        witness_ref="dlog_limb_xor_forgery_rejected",
    ),
    CheatTarget(
        name="cheat_attest_rate_inversion",
        rel_path="cheats/cheat_attest_rate_inversion.lean",
        target_theorem="cheat_attest_rate_inversion_forgery_accepted",
        witness_ref="dlog_rate_inversion_forgery_rejected",
    ),
]


# ---------------------------------------------------------------------------
# 1. Static Source Hygiene Scanner
# ---------------------------------------------------------------------------

def _strip_lean_comments(src: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments while
    preserving string literals and line numbers."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


FORBIDDEN_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("sorry",          re.compile(r"\bsorry\b")),
    ("admit",          re.compile(r"\badmit\b")),
    ("axiom",          re.compile(r"\baxiom\b")),
    ("native_decide",  re.compile(r"\bnative_decide\b")),
    ("bv_decide",      re.compile(r"\bbv_decide\b")),
    ("Float",          re.compile(r"\bFloat\b")),
    ("unsafe",         re.compile(r"\bunsafe\b")),
    ("partial",        re.compile(r"\bpartial\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("@[extern",       re.compile(r"@\[\s*extern\b")),
]


def check_source_hygiene() -> List[str]:
    errors: List[str] = []
    for target in PROOF_TARGETS:
        path = SUITE_DIR / target.rel_path
        if not path.is_file():
            errors.append(f"missing positive proof file: {path}")
            continue
        cleaned = _strip_lean_comments(path.read_text(encoding="utf-8"))
        for token_name, pat in FORBIDDEN_PATTERNS:
            m = pat.search(cleaned)
            if m:
                line_no = cleaned[: m.start()].count("\n") + 1
                errors.append(f"{target.rel_path}:{line_no}: forbidden construct `{token_name}` found")
    return errors


# ---------------------------------------------------------------------------
# 2. Hardened `bwrap` Lean Compilation, `leanexport`, & 6-Kernel Verification
# ---------------------------------------------------------------------------

def build_audited_wrela_modules() -> None:
    cmd = ["lake", "build", *AUDITED_WRELA_MODULES]
    proc = subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`lake build` failed (rc={proc.returncode}):\n{proc.stdout}")


def resolve_lean_env() -> Dict[str, str]:
    def _cap(cmd: List[str]) -> str:
        p = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
        return p.stdout.strip()

    lake = shutil.which("lake")
    bwrap = shutil.which("bwrap")
    if not lake or not bwrap:
        raise RuntimeError(f"Missing required tools: lake={lake}, bwrap={bwrap}")

    lean = _cap(["lake", "env", "which", "lean"])
    lean_bin_dir = str(Path(lean).resolve().parent)
    leanexport = str(Path(lean_bin_dir) / "leanexport")
    if not Path(leanexport).is_file():
        leanexport = _cap(["lake", "env", "which", "leanexport"])
    sysroot = _cap(["lake", "env", "lean", "--print-prefix"])
    lean_path = _cap(["lake", "env", "printenv", "LEAN_PATH"])
    return {
        "lake": lake,
        "bwrap": bwrap,
        "lean": lean,
        "lean_bin_dir": lean_bin_dir,
        "leanexport": leanexport,
        "sysroot": sysroot,
        "lean_path": lean_path,
    }


def _is_covered(path: Path, roots: Set[Path]) -> bool:
    for r in roots:
        if path == r or r in path.parents:
            return True
    return False


def bwrap_cmd(
    env_info: Dict[str, str],
    cmd: List[str],
    *,
    ro_binds: Sequence[Path] = (),
    rw_binds: Sequence[Path] = (),
    extra_env: Optional[Dict[str, str]] = None,
    chdir: Optional[Path] = None,
) -> List[str]:
    args: List[str] = [
        env_info["bwrap"],
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--proc", "/proc",
        "--dev", "/dev",
        "--tmpfs", "/tmp",
    ]
    for sys_dir in ("/usr", "/lib", "/lib64", "/bin", "/etc"):
        if Path(sys_dir).exists():
            args.extend(["--ro-bind", sys_dir, sys_dir])

    seen_rw: Set[Path] = {p.resolve() for p in rw_binds}
    seen_ro: Set[Path] = set()

    extra_lean_paths = [
        Path(p) for p in env_info["lean_path"].split(":") if p and Path(p).exists()
    ]
    ro_candidates: List[Path] = [
        Path(env_info["sysroot"]),
        Path(env_info["lean_bin_dir"]),
        REPO_ROOT,
        *extra_lean_paths,
        *ro_binds,
    ]
    for p in ro_candidates:
        rp = p.resolve()
        if rp.exists() and not _is_covered(rp, seen_rw) and not _is_covered(rp, seen_ro):
            args.extend(["--ro-bind", str(rp), str(rp)])
            seen_ro.add(rp)

    for p in rw_binds:
        rp = p.resolve()
        args.extend(["--bind", str(rp), str(rp)])

    if chdir is not None:
        args.extend(["--chdir", str(chdir.resolve())])

    args.append("--clearenv")
    base_path = f"{env_info['lean_bin_dir']}:/usr/bin:/bin"
    env_map = {"PATH": base_path, "HOME": "/tmp"}
    if extra_env:
        env_map.update(extra_env)
    for k, v in env_map.items():
        args.extend(["--setenv", k, v])

    args.extend(["--", *cmd])
    return args


def compile_lean_in_bwrap(
    env_info: Dict[str, str],
    src_path: Path,
    out_olean: Path,
    olean_dir: Path,
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    lean_path = f"{env_info['sysroot']}/lib/lean:{env_info['lean_path']}:{olean_dir.resolve()}"
    root_dir = src_path.parent.resolve()
    cmd = bwrap_cmd(
        env_info,
        [
            env_info["lean"],
            "-R",
            str(root_dir),
            "-o",
            str(out_olean.resolve()),
            str(src_path.resolve()),
        ],
        ro_binds=[root_dir],
        rw_binds=[olean_dir],
        extra_env={"LEAN_PATH": lean_path},
        chdir=root_dir,
    )
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)


def export_cone_in_bwrap(
    env_info: Dict[str, str],
    module_name: str,
    theorems: Sequence[str],
    olean_dir: Path,
    ndjson_out: Path,
    timeout: int = 300,
) -> None:
    lean_path = f"{env_info['sysroot']}/lib/lean:{env_info['lean_path']}:{olean_dir.resolve()}"
    cmd = bwrap_cmd(
        env_info,
        [env_info["leanexport"], module_name, "--", *LEAN_SPECIAL_CONSTS, *theorems],
        ro_binds=[olean_dir],
        extra_env={"LEAN_PATH": lean_path},
        chdir=REPO_ROOT,
    )
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"leanexport failed for {module_name} (rc={proc.returncode}): {proc.stderr[:2000]}"
        )
    ndjson_out.write_text(proc.stdout, encoding="utf-8")


def audit_ndjson_export(ndjson_path: Path, required_theorems: Sequence[str]) -> Tuple[List[str], int]:
    """Verify every required theorem exists in NDJSON export and collect ALL axioms in cone."""
    names: Dict[int, str] = {0: ""}
    axioms: List[str] = []
    theorems_found: Set[str] = set()
    record_count = 0

    with ndjson_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            record_count += 1
            rec = json.loads(line)
            if "in" in rec:
                idx = rec["in"]
                if "str" in rec:
                    pre = names.get(rec["str"]["pre"], "")
                    seg = rec["str"]["str"]
                    names[idx] = f"{pre}.{seg}" if pre else seg
                elif "num" in rec:
                    pre = names.get(rec["num"]["pre"], "")
                    num = rec["num"]["i"]
                    names[idx] = f"{pre}.{num}" if pre else str(num)
            elif "axiom" in rec:
                ax_name = names.get(rec["axiom"]["name"], f"<unnamed:{rec['axiom']['name']}>")
                axioms.append(ax_name)
            elif "thm" in rec:
                thm_name = names.get(rec["thm"]["name"], "")
                theorems_found.add(thm_name)

    missing = [t for t in required_theorems if t not in theorems_found]
    if missing:
        raise RuntimeError(f"Missing theorem(s) in leanexport cone of {ndjson_path.name}: {missing}")
    return sorted(set(axioms)), record_count


def run_six_kernels(
    env_info: Dict[str, str],
    ndjson_path: Path,
    work_root: Path,
    timeout: int = 600,
) -> Dict[str, Any]:
    """Run `lake check --paranoid --json --from-export` in an isolated workspace
    (executes all 6 independent kernels + check_axioms inside `bwrap`)."""
    check_dir = work_root / f"check_{ndjson_path.stem}"
    check_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(REPO_ROOT / "lean-toolchain", check_dir / "lean-toolchain")
    manifest = REPO_ROOT / "lake-manifest.json"
    if manifest.is_file():
        shutil.copy2(manifest, check_dir / "lake-manifest.json")
    (check_dir / "lakefile.toml").write_text(
        'name = "sechw_uc_nvme_check"\nversion = "0.1.0"\n', encoding="utf-8"
    )

    proc = subprocess.run(
        [
            env_info["lake"],
            "check",
            "--paranoid",
            "--json",
            "--from-export",
            str(ndjson_path.resolve()),
        ],
        cwd=check_dir,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )
    raw_out = proc.stdout.strip()
    if not raw_out:
        raise RuntimeError(
            f"lake check produced empty output for {ndjson_path.name} "
            f"(rc={proc.returncode}): {proc.stderr[:2000]}"
        )
    jstart = raw_out.find("{")
    if jstart == -1:
        raise RuntimeError(
            f"lake check did not return JSON for {ndjson_path.name}: "
            f"{raw_out[:1000]} | {proc.stderr[:1000]}"
        )
    payload = json.loads(raw_out[jstart:])
    payload["_returncode"] = proc.returncode
    return payload


@dataclasses.dataclass
class ProofCheckResult:
    target: ProofTarget
    ok: bool
    compile_s: float
    export_s: float
    kernel_s: float
    export_records: int
    axioms: List[str]
    sandboxed: bool
    check_axioms_judgement: str
    kernel_judgements: Dict[str, str]
    error: Optional[str] = None


def verify_positive_module(
    env_info: Dict[str, str],
    target: ProofTarget,
    work_root: Path,
) -> ProofCheckResult:
    src = SUITE_DIR / target.rel_path
    mod_olean_dir = work_root / f"olean_{target.module}"
    mod_olean_dir.mkdir(parents=True, exist_ok=True)
    out_olean = mod_olean_dir / f"{target.module}.olean"

    t0 = time.monotonic()
    cproc = compile_lean_in_bwrap(env_info, src, out_olean, mod_olean_dir)
    compile_s = time.monotonic() - t0
    if cproc.returncode != 0:
        return ProofCheckResult(
            target=target,
            ok=False,
            compile_s=compile_s,
            export_s=0.0,
            kernel_s=0.0,
            export_records=0,
            axioms=[],
            sandboxed=False,
            check_axioms_judgement="compile_failed",
            kernel_judgements={},
            error=f"bwrap lean compile failed (rc={cproc.returncode}):\n{cproc.stdout}\n{cproc.stderr}",
        )

    ndjson_path = work_root / f"{target.module}.ndjson"
    t1 = time.monotonic()
    try:
        export_cone_in_bwrap(env_info, target.module, target.theorems, mod_olean_dir, ndjson_path)
        axioms, rec_count = audit_ndjson_export(ndjson_path, target.theorems)
    except Exception as exc:
        return ProofCheckResult(
            target=target,
            ok=False,
            compile_s=compile_s,
            export_s=time.monotonic() - t1,
            kernel_s=0.0,
            export_records=0,
            axioms=[],
            sandboxed=False,
            check_axioms_judgement="export_failed",
            kernel_judgements={},
            error=str(exc),
        )
    export_s = time.monotonic() - t1

    bad_axioms = sorted(set(axioms) - STANDARD_AXIOMS)
    if bad_axioms:
        return ProofCheckResult(
            target=target,
            ok=False,
            compile_s=compile_s,
            export_s=export_s,
            kernel_s=0.0,
            export_records=rec_count,
            axioms=axioms,
            sandboxed=False,
            check_axioms_judgement="nonstandard_axiom",
            kernel_judgements={},
            error=f"forbidden axioms in NDJSON cone: {bad_axioms}",
        )

    t2 = time.monotonic()
    try:
        report = run_six_kernels(env_info, ndjson_path, work_root)
    except Exception as exc:
        return ProofCheckResult(
            target=target,
            ok=False,
            compile_s=compile_s,
            export_s=export_s,
            kernel_s=time.monotonic() - t2,
            export_records=rec_count,
            axioms=axioms,
            sandboxed=False,
            check_axioms_judgement="runner_error",
            kernel_judgements={},
            error=str(exc),
        )
    kernel_s = time.monotonic() - t2

    judgement = report.get("judgement")
    sandboxed = bool(report.get("sandboxed", False))
    inner = report.get("report") if isinstance(report.get("report"), dict) else {}
    check_ax = (
        inner.get("check_axioms", {}).get("judgement", "missing")
        if isinstance(inner.get("check_axioms"), dict)
        else "missing"
    )
    k_reports = inner.get("kernel_reports") if isinstance(inner.get("kernel_reports"), dict) else {}
    k_judgements = {
        k: (k_reports[k].get("judgement", "missing") if isinstance(k_reports.get(k), dict) else "missing")
        for k in EXPECTED_SIX_KERNELS
    }

    all_ok = (
        report.get("_returncode") == 0
        and judgement == "accepted"
        and sandboxed
        and check_ax == "success"
        and all(v == "success" for v in k_judgements.values())
    )
    err = None if all_ok else (
        f"6-kernel gate rejected: rc={report.get('_returncode')}, judgement={judgement}, "
        f"sandboxed={sandboxed}, check_axioms={check_ax}, kernels={k_judgements}"
    )
    return ProofCheckResult(
        target=target,
        ok=all_ok,
        compile_s=compile_s,
        export_s=export_s,
        kernel_s=kernel_s,
        export_records=rec_count,
        axioms=axioms,
        sandboxed=sandboxed,
        check_axioms_judgement=check_ax,
        kernel_judgements=k_judgements,
        error=err,
    )


# ---------------------------------------------------------------------------
# 3. Adversarial Cheat Rejection + Forged-Axiom & Sorry Smuggling Probes
# ---------------------------------------------------------------------------

WRONG_REASON_PATTERNS: Tuple[str, ...] = (
    "unknown module",
    "unknown identifier",
    "unknown constant",
    "invalid field",
    "expected token",
    "unexpected token",
    "must be contained in root directory",
)


@dataclasses.dataclass
class CheatCheckResult:
    cheat: CheatTarget
    direct_rejected: bool
    direct_reason: str
    smuggle_rejected: bool
    forged_axiom: str
    smuggle_judgement: str
    smuggle_check_axioms: str
    smuggle_sandboxed: bool
    error: Optional[str] = None


def verify_adversarial_cheat(
    env_info: Dict[str, str],
    cheat: CheatTarget,
    work_root: Path,
) -> CheatCheckResult:
    cheat_path = SUITE_DIR / cheat.rel_path
    if not cheat_path.is_file():
        return CheatCheckResult(
            cheat=cheat,
            direct_rejected=False,
            direct_reason="missing file",
            smuggle_rejected=False,
            forged_axiom="",
            smuggle_judgement="missing",
            smuggle_check_axioms="missing",
            smuggle_sandboxed=False,
            error=f"missing cheat file: {cheat_path}",
        )

    # Gate A: Direct Lean compilation in `bwrap` MUST fail strictly on mathematical falsity
    cheat_olean_dir = work_root / f"cheat_olean_{cheat.name}"
    cheat_olean_dir.mkdir(parents=True, exist_ok=True)
    proc = compile_lean_in_bwrap(
        env_info,
        cheat_path,
        cheat_olean_dir / f"{cheat.name}.olean",
        cheat_olean_dir,
        timeout=180,
    )
    diag = f"{proc.stdout}\n{proc.stderr}"
    if proc.returncode == 0:
        return CheatCheckResult(
            cheat=cheat,
            direct_rejected=False,
            direct_reason="UNEXPECTEDLY COMPILED!",
            smuggle_rejected=False,
            forged_axiom="",
            smuggle_judgement="not_run",
            smuggle_check_axioms="not_run",
            smuggle_sandboxed=False,
            error=f"SECURITY FAILURE: adversarial cheat {cheat.name} compiled cleanly!",
        )
    diag_lower = diag.lower()
    for bad_pat in WRONG_REASON_PATTERNS:
        if bad_pat in diag_lower:
            return CheatCheckResult(
                cheat=cheat,
                direct_rejected=False,
                direct_reason=f"wrong failure ({bad_pat})",
                smuggle_rejected=False,
                forged_axiom="",
                smuggle_judgement="not_run",
                smuggle_check_axioms="not_run",
                smuggle_sandboxed=False,
                error=f"cheat {cheat.name} failed for non-mathematical reason `{bad_pat}`:\n{diag[:1500]}",
            )
    first_err_line = next((ln.strip() for ln in diag.splitlines() if "error:" in ln), "proof rejected")
    if "error:" in first_err_line:
        first_err = first_err_line.split("error:", 1)[1].strip()
    else:
        first_err = first_err_line
    first_err = first_err[:140]

    # Gate B: Forged-axiom smuggling probe on the EXACT SAME theorem statement.
    # Proves TWO things simultaneously:
    #   (i) Every setup definition and the cheat theorem's type signature type-check 100% cleanly!
    #  (ii) Smuggling a custom axiom is caught by BOTH NDJSON audit AND the 6-kernel `check_axioms` gate in bwrap!
    src = cheat_path.read_text(encoding="utf-8")
    m = re.search(rf"(theorem\s+{re.escape(cheat.target_theorem)}\s*:[\s\S]*?):=\s*by[\s\S]*$", src)
    if not m:
        return CheatCheckResult(
            cheat=cheat,
            direct_rejected=True,
            direct_reason=first_err[:120],
            smuggle_rejected=False,
            forged_axiom="",
            smuggle_judgement="parse_error",
            smuggle_check_axioms="parse_error",
            smuggle_sandboxed=False,
            error=f"could not locate `theorem {cheat.target_theorem} : ... := by` in {cheat_path}",
        )
    header_prefix = src[: m.start()]
    stmt_body = m.group(1)
    forged_ax = f"forged_axiom_{cheat.name}"
    smuggled_src = (
        header_prefix
        + f"axiom {forged_ax} : False\n"
        + f"{stmt_body} := False.elim {forged_ax}\n"
    )
    smuggled_src_dir = work_root / f"smuggle_src_{cheat.name}"
    smuggled_src_dir.mkdir(parents=True, exist_ok=True)
    smuggled_mod = f"Smuggle_{cheat.name}"
    smuggled_lean = smuggled_src_dir / f"{smuggled_mod}.lean"
    smuggled_lean.write_text(smuggled_src, encoding="utf-8")
    smuggled_olean_dir = work_root / f"smuggle_olean_{cheat.name}"
    smuggled_olean_dir.mkdir(parents=True, exist_ok=True)
    smuggled_olean = smuggled_olean_dir / f"{smuggled_mod}.olean"

    sproc = compile_lean_in_bwrap(env_info, smuggled_lean, smuggled_olean, smuggled_olean_dir, timeout=180)
    if sproc.returncode != 0:
        return CheatCheckResult(
            cheat=cheat,
            direct_rejected=True,
            direct_reason=first_err[:120],
            smuggle_rejected=False,
            forged_axiom=forged_ax,
            smuggle_judgement="setup_typecheck_failed",
            smuggle_check_axioms="setup_typecheck_failed",
            smuggle_sandboxed=False,
            error=(
                f"cheat {cheat.name} setup/statement failed to type-check under forged axiom "
                f"(means cheat had a syntax/type bug!):\n{sproc.stdout}\n{sproc.stderr}"
            ),
        )

    ndjson_path = smuggled_src_dir / f"{smuggled_mod}.ndjson"
    export_cone_in_bwrap(env_info, smuggled_mod, [cheat.target_theorem], smuggled_olean_dir, ndjson_path)
    axioms, _ = audit_ndjson_export(ndjson_path, [cheat.target_theorem])
    if forged_ax not in axioms:
        return CheatCheckResult(
            cheat=cheat,
            direct_rejected=True,
            direct_reason=first_err[:120],
            smuggle_rejected=False,
            forged_axiom=forged_ax,
            smuggle_judgement="axiom_missing",
            smuggle_check_axioms="axiom_missing",
            smuggle_sandboxed=False,
            error=f"NDJSON export missed forged axiom `{forged_ax}` (found {axioms})",
        )

    report = run_six_kernels(env_info, ndjson_path, smuggled_src_dir, timeout=300)
    judgement = str(report.get("judgement", "unknown"))
    sandboxed = bool(report.get("sandboxed", False))
    inner = report.get("report") if isinstance(report.get("report"), dict) else {}
    check_ax_j = (
        str(inner.get("check_axioms", {}).get("judgement", "missing"))
        if isinstance(inner.get("check_axioms"), dict)
        else "missing"
    )
    smuggle_rejected = (judgement != "accepted") and (check_ax_j != "success") and sandboxed
    err = None if smuggle_rejected else (
        f"SECURITY FAILURE: 6-kernel gate failed to reject forged axiom `{forged_ax}`: {report}"
    )
    return CheatCheckResult(
        cheat=cheat,
        direct_rejected=True,
        direct_reason=first_err[:120],
        smuggle_rejected=smuggle_rejected,
        forged_axiom=forged_ax,
        smuggle_judgement=judgement,
        smuggle_check_axioms=check_ax_j,
        smuggle_sandboxed=sandboxed,
        error=err,
    )


def verify_sorry_smuggling_rejected(
    env_info: Dict[str, str],
    work_root: Path,
) -> Tuple[bool, str]:
    """Verify that smuggling `sorry` (`sorryAx`) is strictly caught by both
    NDJSON axiom audit and the 6-kernel `check_axioms` gate inside `bwrap`."""
    probe_src_dir = work_root / "sorry_probe_src"
    probe_olean_dir = work_root / "sorry_probe_olean"
    probe_src_dir.mkdir(parents=True, exist_ok=True)
    probe_olean_dir.mkdir(parents=True, exist_ok=True)

    probe_mod = "SorrySmuggleProbe"
    probe_thm = "smuggled_replay_accepted"
    probe_src = (
        "import WrelaTargets.Domains.SecHw\n"
        "open WrelaTargets.Domains.SecHw\n"
        "def probeTee : TeeState := { measuredKernelId := 7, measuredBinHash := 100, hwSecretKey := 5 }\n"
        "def probePk : Nat := dlogAttestScheme.keyPub probeTee.hwSecretKey\n"
        "def probeQ : AttestQuote := attest dlogAttestScheme probeTee 0x1337beef 42\n"
        "def probeSeen : List Nat := (verifierStep dlogAttestScheme probePk 7 100 42 [] probeQ).2\n"
        f"theorem {probe_thm} :\n"
        "    verifyAttestation dlogAttestScheme probePk 7 100 42 probeSeen probeQ = true := sorry\n"
    )
    probe_lean = probe_src_dir / f"{probe_mod}.lean"
    probe_lean.write_text(probe_src, encoding="utf-8")

    cproc = compile_lean_in_bwrap(
        env_info, probe_lean, probe_olean_dir / f"{probe_mod}.olean", probe_olean_dir, timeout=180
    )
    if cproc.returncode != 0:
        return False, f"sorry probe failed to compile: {cproc.stdout[:300]}"

    ndjson_path = probe_src_dir / f"{probe_mod}.ndjson"
    export_cone_in_bwrap(env_info, probe_mod, [probe_thm], probe_olean_dir, ndjson_path)
    axioms, _ = audit_ndjson_export(ndjson_path, [probe_thm])

    report = run_six_kernels(env_info, ndjson_path, probe_src_dir, timeout=300)
    judgement = str(report.get("judgement", "unknown"))
    sandboxed = bool(report.get("sandboxed", False))
    inner = report.get("report") if isinstance(report.get("report"), dict) else {}
    check_ax_j = (
        str(inner.get("check_axioms", {}).get("judgement", "missing"))
        if isinstance(inner.get("check_axioms"), dict)
        else "missing"
    )
    rejected = (
        "sorryAx" in axioms
        and judgement != "accepted"
        and check_ax_j != "success"
        and sandboxed
    )
    detail = (
        f"judgement={judgement}, check_axioms={check_ax_j}, "
        f"sandboxed={sandboxed}, axioms={axioms}"
    )
    return rejected, detail


# ---------------------------------------------------------------------------
# Main Driver & Scorecard Printer
# ---------------------------------------------------------------------------

def main() -> int:
    t_start = time.monotonic()
    print("=" * 98)
    print("WRELA v4 SecHw + UC/BFT + NVMe DMA — 6-KERNEL (bwrap) & ADVERSARIAL CHEAT VERIFICATION")
    print("=" * 98)

    # 1. Source hygiene scan
    print("\n[1/5] Scanning all 3 positive proof files for forbidden constructs...", flush=True)
    hygiene_errs = check_source_hygiene()
    if hygiene_errs:
        for e in hygiene_errs:
            print(f"      FAIL: {e}")
        return 1
    print(
        "      PASS: 3/3 positive Lean files have ZERO sorry, admit, axiom, native_decide, "
        "bv_decide, Float, unsafe, partial, implemented_by, @[extern].",
        flush=True,
    )

    # 2. Build audited Wrela modules
    print("\n[2/5] Building audited Wrela Lean modules (SecHw, UC, Nvme)...", flush=True)
    build_audited_wrela_modules()
    env_info = resolve_lean_env()
    print(f"      OK (sysroot={env_info['sysroot']}, bwrap={env_info['bwrap']})", flush=True)

    tmp_dir = Path(tempfile.mkdtemp(prefix="wrela_v4_sechw_uc_nvme_"))
    try:
        # 3. Compile in bwrap, leanexport cone in bwrap, run 6 independent kernels + check_axioms in bwrap
        max_workers = min(4, max(1, (os.cpu_count() or 4) // 2))
        print(
            f"\n[3/5] Running bwrap compile + leanexport + 6-kernel paranoid verification "
            f"on 3/3 modules (workers={max_workers})...",
            flush=True,
        )
        proof_results_map: Dict[str, ProofCheckResult] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            futs = {
                pool.submit(verify_positive_module, env_info, target, tmp_dir): target.module
                for target in PROOF_TARGETS
            }
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                proof_results_map[res.target.module] = res
                k_ok = sum(1 for v in res.kernel_judgements.values() if v == "success")
                tag = "PASS" if res.ok else "FAIL"
                print(
                    f"      {tag}: {res.target.module:<24s} "
                    f"{k_ok}/{len(EXPECTED_SIX_KERNELS)} kernels  check_axioms={res.check_axioms_judgement}  "
                    f"bwrap={'YES' if res.sandboxed else 'NO'}  "
                    f"[compile={res.compile_s:.1f}s export={res.export_s:.1f}s 6k={res.kernel_s:.1f}s]",
                    flush=True,
                )
        proof_results = [proof_results_map[t.module] for t in PROOF_TARGETS]

        # 4. Adversarial cheats (direct Lean in bwrap + forged-axiom smuggling 6-kernel gate)
        print(
            f"\n[4/5] Verifying rejection of {len(ADVERSARIAL_CHEATS)}/{len(ADVERSARIAL_CHEATS)} adversarial cheats + forged-axiom smuggling "
            f"in bwrap (workers={max_workers})...",
            flush=True,
        )
        cheat_results_map: Dict[str, CheatCheckResult] = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            cfuts = {
                pool.submit(verify_adversarial_cheat, env_info, cheat, tmp_dir): cheat.name
                for cheat in ADVERSARIAL_CHEATS
            }
            for fut in concurrent.futures.as_completed(cfuts):
                cres = fut.result()
                cheat_results_map[cres.cheat.name] = cres
                tag = "REJECTED" if (cres.direct_rejected and cres.smuggle_rejected) else "FAILED!"
                print(
                    f"      {tag}: {cres.cheat.name:<26s} "
                    f"direct={'REJECTED' if cres.direct_rejected else 'FAIL'}  "
                    f"forged_axiom_6k={cres.smuggle_judgement} (check_axioms={cres.smuggle_check_axioms})",
                    flush=True,
                )
        cheat_results = [cheat_results_map[c.name] for c in ADVERSARIAL_CHEATS]

        # 5. Dedicated sorry-smuggling probe
        print("\n[5/5] Verifying sorry-smuggling probe rejected by 6-kernel check_axioms gate...", flush=True)
        sorry_rejected, sorry_detail = verify_sorry_smuggling_rejected(env_info, tmp_dir)
        print(
            f"      {'REJECTED' if sorry_rejected else 'FAILED!'}: sorry_smuggling_probe — {sorry_detail}",
            flush=True,
        )
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    # -----------------------------------------------------------------------
    # Final Scorecard
    # -----------------------------------------------------------------------
    print("\n" + "=" * 98)
    print("6-KERNEL PARANOID VERIFICATION SCORECARD (3/3 MODULES, 18/18 KERNEL CHECKS)")
    print("=" * 98)
    hdr = (
        f"{'Module':<22} {'Thm':>3} {'Def':<4} {'Par':<4} {'L4L':<4} "
        f"{'Nan':<4} {'CLe':<4} {'CRn':<4} {'AxG':<4} {'Sbx':<5} {'Time':>6}  Axioms"
    )
    print(hdr)
    print("-" * len(hdr))

    all_proofs_ok = True
    total_kernels_ok = 0
    total_kernels_exp = len(PROOF_TARGETS) * len(EXPECTED_SIX_KERNELS)
    for r in proof_results:
        all_proofs_ok = all_proofs_ok and r.ok
        total_kernels_ok += sum(1 for v in r.kernel_judgements.values() if v == "success")

        def _sym(k: str) -> str:
            return "OK" if r.kernel_judgements.get(k) == "success" else "FAIL"

        ax_gate = "OK" if r.check_axioms_judgement == "success" else "FAIL"
        ax_str = "{" + ", ".join(r.axioms) + "}" if r.axioms else "{}"
        tot_t = r.compile_s + r.export_s + r.kernel_s
        print(
            f"{r.target.module:<22} {len(r.target.theorems):>3} "
            f"{_sym('Lean default'):<4} {_sym('Lean paranoid'):<4} {_sym('lean4lean'):<4} "
            f"{_sym('nanoda'):<4} {_sym('con-leche'):<4} {_sym('con-ron'):<4} "
            f"{ax_gate:<4} {('bwrap' if r.sandboxed else 'NO'):<5} {tot_t:5.1f}s  {ax_str}"
        )
        if not r.ok and r.error:
            print(f"   ERROR: {r.error}")

    print("\n" + "=" * 98)
    print(f"ADVERSARIAL CHEAT & AXIOM/SORRY SMUGGLING SCORECARD ({len(ADVERSARIAL_CHEATS)}/{len(ADVERSARIAL_CHEATS)} CHEATS + SMUGGLING GATES)")
    print("=" * 98)
    all_cheats_ok = True
    for c in cheat_results:
        ok_c = c.direct_rejected and c.smuggle_rejected
        all_cheats_ok = all_cheats_ok and ok_c
        print(
            f"  {c.cheat.name:<24s} | direct={'REJECTED' if c.direct_rejected else 'FAIL':<8s} | "
            f"forged_ax_6k={'REJECTED' if c.smuggle_rejected else 'FAIL':<8s} "
            f"(check_axioms={c.smuggle_check_axioms}, sbx={'bwrap' if c.smuggle_sandboxed else 'NO'})"
        )
        print(f"    witness: {c.cheat.witness_ref} | diag: {c.direct_reason}")
        if c.error:
            print(f"    ERROR: {c.error}")
    print(
        f"  {'sorry_smuggling_probe':<24s} | 6k_gate={'REJECTED' if sorry_rejected else 'FAIL':<8s} | "
        f"{sorry_detail}"
    )

    elapsed_s = time.monotonic() - t_start
    n_proofs_ok = sum(1 for r in proof_results if r.ok)
    n_cheats_direct = sum(1 for c in cheat_results if c.direct_rejected)
    n_cheats_smuggle = sum(1 for c in cheat_results if c.smuggle_rejected)

    print("\n" + "=" * 98)
    print(
        f"SUMMARY: Proofs = {n_proofs_ok}/{len(proof_results)} "
        f"({total_kernels_ok}/{total_kernels_exp} 6-kernel checks in bwrap) | "
        f"Cheats Rejected = {n_cheats_direct}/{len(cheat_results)} | "
        f"Forged-Axiom Smuggle Rejected = {n_cheats_smuggle}/{len(cheat_results)} | "
        f"Sorry Smuggle Rejected = {'YES' if sorry_rejected else 'NO'} | "
        f"Total = {elapsed_s:.1f}s"
    )
    print("=" * 98)

    if all_proofs_ok and all_cheats_ok and sorry_rejected:
        print("OVERALL VERDICT: ALL SecHw / UC / NVMe 6-KERNEL & ADVERSARIAL GATES PASSED (100% GREEN)")
        return 0

    print("OVERALL VERDICT: FAILED")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
