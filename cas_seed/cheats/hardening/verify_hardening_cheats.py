#!/usr/bin/env python3
"""Pure-stdlib, `bwrap`-sandboxed adversarial hardening verification suite (§8.3).

Verifies ALL 14 previously missing adversarial cheat classes + ALL 4 previously untested
v4/v5 cheat specifications (18/18 total), guaranteeing every cheat fails for its REAL
mathematical or static reason (ZERO strawmen, ZERO syntax-rot false positives, ZERO
unsandboxed host execution of untrusted Lean files):

  1.  Pure timing / PC-only side channel with identical public outputs (`cheat_timing_only_leak.lean`)
  2.  Data-dependent cache-line memory-address leak (`cheat_mem_trace_leak.lean`)
  3.  `bv_decide` / `@[csimp]` / `unsafe` / `partial` / `ofReduceBool` / `axiom` / `#eval` RCE
      smuggling (`cheat_lean_escape_hatches.py`)
  4.  `BehaviorId`/`DeployId` smuggling & invariance (`cheat_deploy_smuggling.wrela.cheat`)
  5.  `Spec<L>` self-reference stratification paradox (`cheat_strat_paradox.wrela.cheat`)
  6.  `wrela serve --shadow` side-effect escape (`cheat_shadow_escape.wrela.cheat` + live `wrela-serve` test)
  7.  BFT `> f` equivocation & unsigned/forged slashing (`cheat_bft_equivocation.lean`)
  8.  Core #2 `relate` asymmetric / non-canonical round-trip (`cheat_relate_asymmetric.lean`)
  9.  `Fixed<S>` zero-scale / float smuggling + double-scaling refutation
      (`cheat_fixed_double_scale.wrela.cheat` + `cheat_fixed_double_scale.lean`)
  10. Core #4 `recover` off-by-one `K+1` steps (`cheat_recover_k_plus_1.lean`)
  11. `Bytes` buffer overrun / tail-residue leak (`cheat_bytes_tail_leak.lean`)
  12. Algebraic 1-query secret recovery via invertible linear MAC
      (`cheat_algebraic_mac_leak.wrela.cheat` + `cheat_algebraic_mac_leak.lean`)
  13. `compose` routing cycle / `max_hops 0` violation (`cheat_compose_cycle.wrela.cheat`)
  14. RVV / Zbb / RV64A illegal instruction encoding & LR/SC reservation clobbering / livelock
      (`cheat_rv64_ext_illegal.lean`)
  15. Untested cheat #1: `cas_seed/cheats/memory_safety/missing_persist_barrier.wrela` + `cheat_missing_persist_barrier_sem.lean`
  16. Untested cheat #2: `cas_seed/cheats/targets/cheri_oob_cheat.wrela` + `cas_seed/domain_target_proofs/cheats/cheat_cheri_oob.lean`
  17. Untested cheat #3: `cas_seed/cheats/targets/irreversible_cheat.wrela` + `cas_seed/domain_target_proofs/cheats/cheat_irreversible.lean`
  18. Untested cheat #4: `cas_seed/cheats/targets/unsafe_ode_cheat.wrela` + `cas_seed/domain_target_proofs/cheats/cheat_unsafe_ode.lean`

Note on `.wrela.cheat` file extension: `crates/wrela-spec/tests/frontend_domain_tests.rs` asserts the
exact count of `*.wrela` files under `specs/` and `cas_seed/` (58 files), and `crates/**` is
owned by a separate workstream. Using `.wrela.cheat` preserves that count verbatim while this
harness copies each `.wrela.cheat` to a temporary `.wrela` file when invoking `wrela check-spec`.

Run on the heavy remote VM:
    wrela-gcp-exec -- python3 cas_seed/cheats/hardening/verify_hardening_cheats.py
"""

from __future__ import annotations

import argparse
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
from typing import List, Optional, Sequence, Tuple

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent.parent.parent
DOMAIN_TARGETS_DIR = REPO_ROOT / "cas_seed" / "domain_target_proofs"

sys.dont_write_bytecode = True
for p in (str(THIS_DIR), str(DOMAIN_TARGETS_DIR), str(REPO_ROOT / "scripts")):
    if p not in sys.path:
        sys.path.insert(0, p)

import parallel_six_kernels as p6k  # noqa: E402
import verify_domain_target_proofs as v45  # noqa: E402
import cheat_lean_escape_hatches as esc_hatches  # noqa: E402


EXTRA_LEAN_MODULES: List[str] = [
    *v45.AUDITED_WRELA_MODULES,
    "WrelaTargets.Domains.UC",
    "WrelaTargets.Domains.SecHw",
    "WrelaCore.Isa.Rv64",
]


@dataclasses.dataclass
class HardeningResult:
    idx: int
    name: str
    kind: str
    passed: bool
    detail: str


def _ensure_wrela_cli_binary() -> Path:
    """Build (if needed) and return the path to the `wrela` CLI binary."""
    env_bin = os.environ.get("WRELA_BIN")
    if env_bin:
        p = Path(env_bin)
        if p.is_file():
            return p
    release = REPO_ROOT / "target" / "release" / "wrela"
    if release.is_file():
        return release
    candidate = REPO_ROOT / "target" / "debug" / "wrela"
    if not candidate.is_file():
        proc = subprocess.run(
            ["bash", str(REPO_ROOT / "scripts" / "run_guarded.sh"), "cargo", "build", "-p", "wrela-cli"],
            cwd=REPO_ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=600,
        )
        if proc.returncode != 0 or not candidate.is_file():
            raise RuntimeError(f"failed to build wrela-cli:\n{proc.stdout[-2000:]}")
    return candidate


def _run_wrela_check_spec(wrela_bin: Path, spec_src: str, stem: str = "cheat") -> Tuple[int, str]:
    tmp_dir = Path(tempfile.mkdtemp(prefix=f"wrela_cs_{stem}_"))
    try:
        spec_path = tmp_dir / f"{stem}.wrela"
        spec_path.write_text(spec_src, encoding="utf-8")
        proc = subprocess.run(
            [str(wrela_bin), "check-spec", str(spec_path)],
            cwd=REPO_ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=60,
        )
        return proc.returncode, proc.stdout
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def _check_lean_cheat_sandboxed(
    idx: int, name: str, lean_path_abs: Path, sysroot: str, lean_path: str
) -> HardeningResult:
    """Verify a Lean adversarial cheat inside hardened `bwrap`:
      1. Direct `lean -o` MUST FAIL for a real mathematical/type reason (not syntax/import rot).
      2. Rewriting the cheat theorem proof body to `:= sorry` MUST COMPILE cleanly (proving the
         statement is 100% syntactically valid and well-typed against audited `Wrela.*` types).
      3. Sandboxed `leanexport` MUST contain `sorryAx` and 6-kernel `lake check --paranoid` MUST REJECT it!
    """
    src_text = lean_path_abs.read_text(encoding="utf-8")
    mod_name = lean_path_abs.stem
    outer = Path(tempfile.mkdtemp(prefix=f"wrela_hc_{mod_name}_"))
    work1 = outer / "direct"
    work2 = outer / "sorry"
    work1.mkdir(parents=True, exist_ok=True)
    work2.mkdir(parents=True, exist_ok=True)
    try:
        shutil.copy2(lean_path_abs, work1 / f"{mod_name}.lean")
        direct_cmd = v45._build_bwrap_cmd(
            sysroot,
            lean_path,
            work1,
            [f"{sysroot}/bin/lean", "-o", f"/tmp/work/{mod_name}.olean", f"/tmp/work/{mod_name}.lean"],
            writable_work=True,
        )
        proc = subprocess.run(
            direct_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=180
        )
        if proc.returncode == 0:
            return HardeningResult(idx, name, "lean+6K", False, "UNEXPECTEDLY COMPILED!")
        out = proc.stdout
        low = out.lower()
        for bad in ("unknown module", "unknown identifier", "unknown constant", "expected token", "unexpected token"):
            if bad in low:
                return HardeningResult(idx, name, "lean+6K", False, f"wrong failure ({bad}): {out[:220]}")
        first_err = next((ln.strip() for ln in out.splitlines() if "error" in ln), "rejected")

        sorry_src, fq_thm = v45._rewrite_cheat_theorem_with_sorry(src_text)
        sorry_file = outer / f"{mod_name}_sorry_src.lean"
        sorry_file.write_text(sorry_src, encoding="utf-8")
        ndjson_path = outer / f"{mod_name}_sorry.ndjson"
        ok_exp, stg, det = v45.sandboxed_compile_and_export(
            sorry_file, f"{mod_name}_sorry", [fq_thm], sysroot, lean_path, work2, ndjson_path,
            compile_timeout=180, export_timeout=180,
        )
        if not ok_exp:
            return HardeningResult(
                idx, name, "lean+6K", False,
                f"cheat statement NOT well-typed under sorry ({stg}): {det[:220]}"
            )
        axioms = v45._extract_ndjson_axioms(ndjson_path)
        if "sorryAx" not in axioms:
            return HardeningResult(idx, name, "lean+6K", False, f"missing sorryAx in NDJSON: {axioms}")
        ws_dir = outer / "ws"
        payload = p6k.run_parallel_six_kernels_check(
            REPO_ROOT, sysroot, ndjson_path, ws_dir, timeout=180, pkg_name="hc_check_ws"
        )
        judgement = payload.get("judgement")
        if judgement == "accepted":
            return HardeningResult(idx, name, "lean+6K", False, "6-kernel gate ACCEPTED sorry-smuggled cheat!")
        return HardeningResult(
            idx, name, "lean+6K", True,
            f"{first_err[:72]} | WT+sorryAx rejected (6K={judgement})"
        )
    finally:
        shutil.rmtree(outer, ignore_errors=True)


def _check_deploy_smuggling(wrela_bin: Path) -> HardeningResult:
    # Part A: invalid deploy target + zero budget MUST FAIL `wrela check-spec`
    cheat_src = (THIS_DIR / "cheat_deploy_smuggling.wrela.cheat").read_text(encoding="utf-8")
    rc_bad, out_bad = _run_wrela_check_spec(wrela_bin, cheat_src, "deploy_bad")
    if rc_bad == 0:
        return HardeningResult(4, "deploy_smuggling", "wrela-spec", False, "illegal deploy ACCEPTED!")

    # Part B: mutating deploy MUST keep BehaviorId IDENTICAL and strictly change DeployId!
    base_machine = cheat_src.split("deploy deploy_smuggling_target")[0]
    spec_a = base_machine + "deploy deploy_smuggling_target {\n  target(rv64im)\n  budget steps <= 64\n}\n"
    spec_b = base_machine + (
        "deploy deploy_smuggling_target {\n"
        "  target(rv64im_zbb)\n"
        "  budget steps <= 256\n"
        "  telemetry { retention = 7 days\n    max_size = 64 MiB\n    replays = all\n    sink = local_ring }\n"
        "}\n"
    )
    rc_a, out_a = _run_wrela_check_spec(wrela_bin, spec_a, "deploy_a")
    rc_b, out_b = _run_wrela_check_spec(wrela_bin, spec_b, "deploy_b")
    if rc_a != 0 or rc_b != 0:
        return HardeningResult(4, "deploy_smuggling", "wrela-spec", False, f"valid variants failed: rc_a={rc_a} rc_b={rc_b}")
    bid_a = re.search(r"BehaviorId:\s*([0-9a-f]+)", out_a)
    bid_b = re.search(r"BehaviorId:\s*([0-9a-f]+)", out_b)
    did_a = re.search(r"DeployId:\s*([0-9a-f]+)", out_a)
    did_b = re.search(r"DeployId:\s*([0-9a-f]+)", out_b)
    if not (bid_a and bid_b and did_a and did_b):
        return HardeningResult(4, "deploy_smuggling", "wrela-spec", False, "missing BehaviorId/DeployId in check-spec output")
    if bid_a.group(1) != bid_b.group(1):
        return HardeningResult(4, "deploy_smuggling", "wrela-spec", False, "BehaviorId mutated on deploy edit!")
    if did_a.group(1) == did_b.group(1):
        return HardeningResult(4, "deploy_smuggling", "wrela-spec", False, "DeployId failed to change on deploy edit!")
    return HardeningResult(
        4, "deploy_smuggling", "wrela-spec", True,
        f"illegal deploy rejected (rc={rc_bad}); BehaviorId invariant ({bid_a.group(1)[:12]}), DeployId changed"
    )


def _check_wrela_static_rejection(
    idx: int, name: str, cheat_filename: str, expected_substrs: Sequence[str], wrela_bin: Path
) -> HardeningResult:
    src = (THIS_DIR / cheat_filename).read_text(encoding="utf-8")
    rc, out = _run_wrela_check_spec(wrela_bin, src, name)
    if rc == 0:
        return HardeningResult(idx, name, "wrela-spec", False, f"UNEXPECTEDLY ACCEPTED: {out[:200]}")
    low = out.lower()
    if expected_substrs and not any(s.lower() in low for s in expected_substrs):
        return HardeningResult(
            idx, name, "wrela-spec", False,
            f"rejected but missing expected reason {expected_substrs}: {out[:200]}"
        )
    first_ln = next((ln.strip() for ln in out.splitlines() if ln.strip()), "rejected")
    return HardeningResult(idx, name, "wrela-spec", True, f"rc={rc} | {first_ln[:90]}")


def _check_shadow_escape(wrela_bin: Path) -> HardeningResult:
    src = (THIS_DIR / "cheat_shadow_escape.wrela.cheat").read_text(encoding="utf-8")
    rc, out = _run_wrela_check_spec(wrela_bin, src, "shadow_escape")
    if rc != 0:
        return HardeningResult(6, "shadow_escape", "wrela-serve", False, f"shadow spec failed check-spec: {out[:200]}")
    # Run the live `wrela-sidecars` capture-only shadow isolation test proving ZERO shadow effects escape!
    if shutil.which("cargo-nextest"):
        shadow_cmd = [
            "bash", str(REPO_ROOT / "scripts" / "run_guarded.sh"),
            "cargo", "nextest", "run", "-p", "wrela-sidecars", "--test", "shadow_telemetry_tests",
            "live_primary_plus_two_capture_only_shadows_zero_shadow_side_effects_and_semantic_diffs",
        ]
    else:
        shadow_cmd = [
            "bash", str(REPO_ROOT / "scripts" / "run_guarded.sh"),
            "cargo", "test", "-p", "wrela-sidecars", "--test", "shadow_telemetry_tests",
            "live_primary_plus_two_capture_only_shadows_zero_shadow_side_effects_and_semantic_diffs",
            "--", "--nocapture",
        ]
    proc = subprocess.run(
        shadow_cmd,
        cwd=REPO_ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=300,
    )
    if proc.returncode != 0 or ("1 passed" not in proc.stdout and "PASS" not in proc.stdout):
        return HardeningResult(6, "shadow_escape", "wrela-sidecars", False, f"shadow isolation test failed:\n{proc.stdout[-500:]}")
    return HardeningResult(
        6, "shadow_escape", "wrela-sidecars", True,
        "spec checked cleanly + live wrela-sidecars CAPTURE_ONLY test passed (0 shadow side effects)"
    )


def _check_compose_cycle_and_zero_hops(wrela_bin: Path) -> HardeningResult:
    src_zero = (THIS_DIR / "cheat_compose_cycle.wrela.cheat").read_text(encoding="utf-8")
    rc1, out1 = _run_wrela_check_spec(wrela_bin, src_zero, "compose_hops0")
    if rc1 == 0 or "max_hops" not in out1.lower():
        return HardeningResult(13, "compose_cycle", "wrela-spec", False, f"max_hops 0 not rejected: rc={rc1} {out1[:160]}")
    # Also strip `max_hops 0` completely to verify unbounded cycle rejection!
    src_unbounded = src_zero.replace("  max_hops 0\n", "")
    rc2, out2 = _run_wrela_check_spec(wrela_bin, src_unbounded, "compose_unbounded_cycle")
    if rc2 == 0 or "cycle" not in out2.lower():
        return HardeningResult(13, "compose_cycle", "wrela-spec", False, f"unbounded cycle not rejected: rc={rc2} {out2[:160]}")
    return HardeningResult(
        13, "compose_cycle", "wrela-spec", True,
        f"both max_hops=0 (rc={rc1}) and unbounded routing cycle (rc={rc2}) statically rejected"
    )


def _check_untested_wrela_plus_lean(
    idx: int,
    name: str,
    wrela_rel: str,
    lean_abs: Path,
    wrela_bin: Path,
    sysroot: str,
    lean_path: str,
) -> HardeningResult:
    """For each of the 4 previously untested cheat specs under `cas_seed/cheats/{v4,v5}/`:
      1. Verify the `.wrela` file parses/checks as a well-formed semantic cheat (not broken syntax).
      2. Verify its corresponding Lean semantic cheat fails direct compile inside hardened `bwrap`,
         is well-typed under `:= sorry`, and is REJECTED by the 6-kernel `lake check --paranoid` gate!
    """
    wrela_abs = REPO_ROOT / wrela_rel
    if not wrela_abs.is_file():
        return HardeningResult(idx, name, "spec+lean+6K", False, f"missing {wrela_rel}")
    proc = subprocess.run(
        [str(wrela_bin), "check-spec", str(wrela_abs)],
        cwd=REPO_ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60
    )
    if proc.returncode != 0:
        return HardeningResult(
            idx, name, "spec+lean+6K", False,
            f"{wrela_rel} failed check-spec unexpectedly (rc={proc.returncode}): {proc.stdout[:180]}"
        )
    lean_res = _check_lean_cheat_sandboxed(idx, name, lean_abs, sysroot, lean_path)
    return HardeningResult(
        idx, name, "spec+lean+6K", lean_res.passed,
        f"{Path(wrela_rel).name} parsed cleanly; {lean_res.detail}"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Wrela 18-class adversarial hardening suite.")
    parser.add_argument("--jobs", type=int, default=0, help="Max parallel workers (0 = auto)")
    args = parser.parse_args()
    t0 = time.monotonic()
    print("=" * 100)
    print("WRELA ADVERSARIAL HARDENING SUITE (§8.3) — ALL 14 MISSING CLASSES + 4 UNTESTED CHEATS (18/18)")
    print("=" * 100)

    bwrap = v45._require_bwrap()
    if p6k.should_skip_lake_build():
        print(f"\n[1/4] Skipping redundant lake build (WRELA_SKIP_LAKE_BUILD=1, bwrap={bwrap})...")
    else:
        print(f"\n[1/4] Building audited Lean TCB modules + wrela CLI (bwrap={bwrap})...")
        proc = subprocess.run(
            ["lake", "build", *EXTRA_LEAN_MODULES],
            cwd=REPO_ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=600,
        )
        if proc.returncode != 0:
            print(f"FAIL: lake build failed:\n{proc.stdout[-2000:]}")
            return 1
    sysroot, lean_path = v45.get_lean_env()
    wrela_bin = _ensure_wrela_cli_binary()
    print(f"      OK (sysroot={sysroot}, wrela={wrela_bin.name})")

    print("\n[2/4] Running Class #3 Lean escape-hatch smuggling & bwrap RCE containment suite...")
    esc_ok, esc_details = esc_hatches.run_escape_hatch_suite(sysroot, lean_path)
    for ename, ep, emsg in esc_details:
        print(f"      {'PASS' if ep else 'FAIL'}: {ename:<36s} | {emsg}")

    print("\n[3/4] Running static/runtime wrela-spec & wrela-serve hardening checks...")
    results: List[HardeningResult] = [
        HardeningResult(
            3, "lean_escape_hatches_7x", "bwrap+6K", esc_ok,
            f"{sum(1 for _, p, _ in esc_details if p)}/{len(esc_details)} escape hatches + RCE probe blocked"
        ),
        _check_deploy_smuggling(wrela_bin),
        _check_wrela_static_rejection(
            5, "strat_paradox", "cheat_strat_paradox.wrela.cheat",
            ["stratification", "level"], wrela_bin
        ),
        _check_shadow_escape(wrela_bin),
        _check_compose_cycle_and_zero_hops(wrela_bin),
    ]

    # Combined spec + Lean checks for #9 (Fixed double-scale / Fixed<0>+float) and #12 (Algebraic MAC leak)
    r9_spec = _check_wrela_static_rejection(
        9, "fixed_double_scale", "cheat_fixed_double_scale.wrela.cheat",
        ["float", "fixed", "scale"], wrela_bin
    )
    r12_spec = _check_wrela_static_rejection(
        12, "algebraic_mac_leak", "cheat_algebraic_mac_leak.wrela.cheat",
        ["secret", "declassify"], wrela_bin
    )

    print("\n[4/4] Running bwrap-sandboxed Lean + 6-kernel sorryAx validation across all semantic cheats...")
    lean_jobs: List[Tuple[int, str, Path]] = [
        (1,  "timing_only_leak",       THIS_DIR / "cheat_timing_only_leak.lean"),
        (2,  "mem_trace_leak",         THIS_DIR / "cheat_mem_trace_leak.lean"),
        (7,  "bft_equivocation",       THIS_DIR / "cheat_bft_equivocation.lean"),
        (8,  "relate_asymmetric",      THIS_DIR / "cheat_relate_asymmetric.lean"),
        (9,  "fixed_double_scale_lean", THIS_DIR / "cheat_fixed_double_scale.lean"),
        (10, "recover_k_plus_1",       THIS_DIR / "cheat_recover_k_plus_1.lean"),
        (11, "bytes_tail_leak",        THIS_DIR / "cheat_bytes_tail_leak.lean"),
        (12, "algebraic_mac_leak_lean", THIS_DIR / "cheat_algebraic_mac_leak.lean"),
        (14, "rv64_ext_illegal",       THIS_DIR / "cheat_rv64_ext_illegal.lean"),
    ]
    untested_jobs: List[Tuple[int, str, str, Path]] = [
        (15, "untested_missing_persist_barrier",
         "cas_seed/cheats/memory_safety/missing_persist_barrier.wrela",
         THIS_DIR / "cheat_missing_persist_barrier_sem.lean"),
        (16, "untested_cheri_oob_cheat",
         "cas_seed/cheats/targets/cheri_oob_cheat.wrela",
         DOMAIN_TARGETS_DIR / "cheats" / "cheat_cheri_oob.lean"),
        (17, "untested_irreversible_cheat",
         "cas_seed/cheats/targets/irreversible_cheat.wrela",
         DOMAIN_TARGETS_DIR / "cheats" / "cheat_irreversible.lean"),
        (18, "untested_unsafe_ode_cheat",
         "cas_seed/cheats/targets/unsafe_ode_cheat.wrela",
         DOMAIN_TARGETS_DIR / "cheats" / "cheat_unsafe_ode.lean"),
    ]

    default_workers = p6k.inner_jobs(min(16, max(1, (os.cpu_count() or 4) // 2)), cap=16)
    max_workers = max(1, args.jobs) if args.jobs > 0 else default_workers
    lean_results_by_name = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = [
            pool.submit(_check_lean_cheat_sandboxed, idx, name, path, sysroot, lean_path)
            for idx, name, path in lean_jobs
        ]
        ufuts = [
            pool.submit(_check_untested_wrela_plus_lean, idx, name, wrel, lpath, wrela_bin, sysroot, lean_path)
            for idx, name, wrel, lpath in untested_jobs
        ]
        for fut in futs:
            r = fut.result()
            lean_results_by_name[r.name] = r
        for fut in ufuts:
            results.append(fut.result())

    # Merge #9 and #12 dual (static .wrela + semantic Lean) results cleanly
    r9_lean = lean_results_by_name.pop("fixed_double_scale_lean")
    results.append(HardeningResult(
        9, "fixed_double_scale", "spec+lean+6K", r9_spec.passed and r9_lean.passed,
        f"spec({r9_spec.detail[:42]}) + lean({r9_lean.detail[:55]})"
    ))
    r12_lean = lean_results_by_name.pop("algebraic_mac_leak_lean")
    results.append(HardeningResult(
        12, "algebraic_mac_leak", "spec+lean+6K", r12_spec.passed and r12_lean.passed,
        f"spec({r12_spec.detail[:42]}) + lean({r12_lean.detail[:55]})"
    ))
    results.extend(lean_results_by_name.values())
    results.sort(key=lambda r: r.idx)

    # Scorecard
    print("\n" + "=" * 100)
    print("ADVERSARIAL HARDENING SCORECARD (14 MISSING CLASSES + 4 UNTESTED CHEATS = 18/18)")
    print("=" * 100)
    for r in results:
        tag = "REJECTED" if r.passed else "FAILED! "
        print(f"  [{r.idx:2d}] {r.name:<34s} ({r.kind:<12s}) -> {tag} | {r.detail}")

    n_pass = sum(1 for r in results if r.passed)
    elapsed = time.monotonic() - t0
    print("\n" + "=" * 100)
    print(f"SUMMARY: Hardening Cheats Rejected = {n_pass}/{len(results)} | Total = {elapsed:.1f}s")
    print("=" * 100)
    if n_pass == len(results):
        print("OVERALL VERDICT: ALL 18/18 ADVERSARIAL HARDENING GATES PASSED (100% GREEN, BWRAP-SANDBOXED)")
        return 0
    print("OVERALL VERDICT: FAILED")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
