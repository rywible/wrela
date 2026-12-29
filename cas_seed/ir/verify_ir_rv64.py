#!/usr/bin/env python3
"""
WrelaIR -> RV64IM End-to-End Formal, Differential, and Live 6-Kernel Admission Gate
(`cas_seed/ir/verify_ir_rv64.py`).

Checks ALL shared-IR, RV64IM lowering, and live 6-kernel admission criteria:
  1. Target independence & shared-IR pinning: ZERO ISA imports (`Rv64`, `Wasm`,
     `WrelaTargets`, `WrelaCI`, `Constitution.Bridge`) in `WrelaIR.lean` and
     `WrelaIRSpecLib.lean`, and pinned SHA-256 digests shared verbatim across lowerings.
  2. Tier 3 formal hygiene: ZERO `sorry`, `admit`, custom `axiom`, `native_decide`,
     `bv_decide`, `unsafe`, `partial`, `implemented_by`, or `Float` in code across
     all 3 IR modules AND all 4 IR-backed RV64IM `Solution.lean` fixtures.
  3. Clean zero-warning Lean compilation of `WrelaIR.lean`, `WrelaIRSpecLib.lean`,
     and `WrelaIRToRv64.lean` (`< 30s` total elaboration) plus all 4 `Solution.lean`
     fixtures into a temporary directory (cleaned up on exit).
  4. Exhaustive `#print axioms` audit on EVERY public theorem PLUS dynamic
     `Lean.collectAxioms` across ALL constants in `WrelaIR`, `WrelaIRSpecLib`,
     `WrelaIRToRv64`, AND all 4 IR-backed `Solution.lean` fixtures, asserting
     axioms strictly subset of `{propext, Quot.sound, Classical.choice}` and ZERO `sorryAx`.
  5. Live RV64IM extraction, pre-proof code-size headroom gate (`<= 510` words for all
     internal and canonical binaries), and live `bwrap + seccomp-bpf + qemu-riscv64`
     execution + 81-step `seats_bitset == seats_sorted_set` parity + 3-way Lean IR /
     Lean RV64 / QEMU parity via `ir_compiler.py`.
  6. Live 6/6 sandboxed prooflib publication (`WrelaIR` -> `WrelaIRSpecLib` ->
     `WrelaIRToRv64` into `.cas/heads/prooflib`) and live 6/6 sandboxed RV64IM
     admissions of ALL 4 IR-compiled apps (`search_argmin`, `funded_ledger`,
     `seats_sorted_set`, `seats_bitset`) in a fresh temporary `.cas/` (cleaned up on exit):
     - Verifies `seats_bitset` and `seats_sorted_set` share the EXACT IDENTICAL
       canonical `seats` `BehaviorId`, have distinct `receipt_id` and `artifact_sha256`,
       are BOTH indexed in `.cas/heads/candidates/<seats_bid>`, and BOTH execute
       identically across 81 reserve/release steps from `.cas/objects/` under live
       `bwrap + seccomp-bpf + qemu-riscv64`.
     - Verifies 2 live negative 6-kernel rejections (bad lowering + hidden observable
       change) with ZERO `.cas/` leaks.
     - Verifies prooflib immutability: publishes an edited `WrelaIR` revision to
       `.cas/heads/prooflib` and confirms ALL 4 previously admitted RV64 receipts
       still verify (`inspect`/`select`/`gc`) and execute cleanly from `.cas/objects/`.
     - Measures honest direct (`cas_seed/corpus_core/`) vs IR-backed 6-kernel
       admission wall-clock timings, LOC breakdown, and unchanged SHA-256 digests.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

# Ensure local sibling import works regardless of CWD
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ir_compiler  # noqa: E402

ALLOWED_AXIOMS: Set[str] = {"propext", "Quot.sound", "Classical.choice"}
MAX_ELAB_SECONDS: float = 30.0

EXPECTED_WRELA_IR_SHA256 = (
    "9ef72b15405469029657acbebbbc05d7300f847185e20be44bb48802820eb239"
)
EXPECTED_WRELA_IR_SPECLIB_SHA256 = (
    "1abc20c2cb9539e00b2981494a113f80fa32d811ee5d6cab4feac3084da00a66"
)

FORBIDDEN_ISA_IMPORT_TOKENS = [
    "Rv64",
    "Wasm",
    "WrelaTargets",
    "WrelaCI",
    "Constitution.Bridge",
]

FORBIDDEN_CODE_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"^\s*(?:private\s+|protected\s+)?partial\b", re.MULTILINE)),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("Float", re.compile(r"\bFloat\b")),
]

REQUIRED_NEGATIVE_THEOREMS = [
    "WrelaIRToRv64.neg_bad_lowering_wrong_branch",
    "WrelaIRToRv64.neg_hidden_observable_change",
]

REQUIRED_END_TO_END_THEOREMS = [
    "WrelaIRToRv64.compileIRToRv64_simulates",
    "WrelaIRToRv64.compileIRToRv64Canon_simulates_unobs",
    "WrelaIRToRv64.rv64_search_argmin_correct",
    "WrelaIRToRv64.rv64_funded_ledger_correct",
    "WrelaIRToRv64.rv64_seats_bitset_correct",
    "WrelaIRToRv64.rv64_seats_sorted_set_correct",
    "WrelaIRSpecLib.seatsBitsetIR_refines_seatsAbs",
    "WrelaIRSpecLib.seatsSortedSetIR_refines_seatsAbs",
    "WrelaIRSpecLib.searchArgminIR_correct",
    "WrelaIRSpecLib.fundedLedgerIR_refines_ledgerAbs",
]

IR_APP_FIXTURES: List[Dict[str, str]] = [
    {
        "name": "search_argmin",
        "spec": "cas_seed/ir/fixtures/search_argmin/spec.wrela",
        "solution": "cas_seed/ir/fixtures/search_argmin/Solution.lean",
    },
    {
        "name": "funded_ledger",
        "spec": "cas_seed/ir/fixtures/funded_ledger/spec.wrela",
        "solution": "cas_seed/ir/fixtures/funded_ledger/Solution.lean",
    },
    {
        "name": "seats_sorted_set",
        "spec": "cas_seed/ir/fixtures/seats/spec.wrela",
        "solution": "cas_seed/ir/fixtures/seats_sorted_set/Solution.lean",
    },
    {
        "name": "seats_bitset",
        "spec": "cas_seed/ir/fixtures/seats/spec.wrela",
        "solution": "cas_seed/ir/fixtures/seats_bitset/Solution.lean",
    },
]

DIRECT_CORPUS_COUNTERPARTS: List[Dict[str, str]] = [
    {
        "name": "search_argmin",
        "spec": "specs/algorithms/search_argmin_canon.wrela",
        "bin": "cas_seed/corpus_core/bins/search_argmin.bin",
        "cost": "cas_seed/corpus_core/bins/search_argmin.cost.txt",
        "solution": "cas_seed/corpus_core/SearchArgminProof.lean",
    },
    {
        "name": "funded_ledger",
        "spec": "specs/machines/funded_ledger.wrela",
        "bin": "cas_seed/corpus_core/bins/funded_ledger.bin",
        "cost": "cas_seed/corpus_core/bins/funded_ledger.cost.txt",
        "solution": "cas_seed/corpus_core/FundedLedgerProof.lean",
    },
    {
        "name": "seats_bitset",
        "spec": "specs/machines/seats_bitset.wrela",
        "bin": "cas_seed/corpus_core/bins/seats.bin",
        "cost": "cas_seed/corpus_core/bins/seats.cost.txt",
        "solution": "cas_seed/corpus_core/SeatsProof.lean",
    },
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (`-- ...`) and nested block (`/- ... -/`) comments, preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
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
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        else:
            if ch == '"':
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
    return "".join(out)


def check_target_independence(path: Path) -> List[str]:
    """Assert ZERO ISA/target imports in target-independent modules."""
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    imports: List[str] = []
    for line in stripped.splitlines():
        m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
        if m:
            mod = m.group(1)
            imports.append(mod)
            for bad in FORBIDDEN_ISA_IMPORT_TOKENS:
                if bad in mod:
                    raise AssertionError(
                        f"Target-independence violation in {path.name}: forbidden import `{mod}`"
                    )
    return imports


def check_forbidden_constructs(path: Path) -> None:
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    for label, pat in FORBIDDEN_CODE_PATTERNS:
        m = pat.search(stripped)
        if m is not None:
            line_no = stripped[: m.start()].count("\n") + 1
            raise AssertionError(
                f"Forbidden construct `{label}` found in {path}:{line_no}"
            )


def extract_public_theorems(path: Path, namespace: str) -> List[str]:
    """Extract every public `theorem` name with its full namespace qualification."""
    stripped = strip_lean_comments(path.read_text(encoding="utf-8"))
    theorems: List[str] = []
    ns_stack: List[str] = []
    ns_open = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    ns_close = re.compile(r"^end\s+([A-Za-z_][A-Za-z0-9_.]*)\s*$")
    thm_pat = re.compile(
        r"^(?:@\[[^\]]+\]\s+)*(?:protected\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
    )
    for line in stripped.splitlines():
        m_open = ns_open.match(line)
        if m_open:
            ns_stack.extend(m_open.group(1).split("."))
            continue
        m_close = ns_close.match(line)
        if m_close:
            parts = m_close.group(1).split(".")
            if len(ns_stack) >= len(parts) and ns_stack[-len(parts) :] == parts:
                del ns_stack[-len(parts) :]
            continue
        if re.match(r"^(?:@\[[^\]]+\]\s+)*private\s+", line):
            continue
        m = thm_pat.match(line)
        if m:
            prefix = ".".join(ns_stack) if ns_stack else namespace
            theorems.append(f"{prefix}.{m.group(1)}")
    return theorems


def compile_lean_modules(repo_root: Path, olean_dir: Path) -> Dict[str, float]:
    """Compile WrelaIR, WrelaIRSpecLib, WrelaIRToRv64 cleanly and return per-file timings."""
    ir_dir = repo_root / "cas_seed" / "ir"
    timings: Dict[str, float] = {}
    for mod in ("WrelaIR", "WrelaIRSpecLib", "WrelaIRToRv64"):
        src = ir_dir / f"{mod}.lean"
        out_olean = olean_dir / f"{mod}.olean"
        cmd = [
            "lake",
            "env",
            "bash",
            "-c",
            f'LEAN_PATH="{olean_dir}:$LEAN_PATH" lean -o "{out_olean}" "{src}"',
        ]
        t0 = time.monotonic()
        proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, check=False)
        dt = time.monotonic() - t0
        timings[mod] = round(dt, 3)
        if proc.returncode != 0:
            raise RuntimeError(
                f"Compilation of {mod}.lean FAILED (rc={proc.returncode}, {dt:.2f}s):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if combined:
            raise RuntimeError(
                f"Compilation of {mod}.lean produced warnings/output (must be zero-warning!):\n{combined}"
            )
    total = sum(timings.values())
    if total >= MAX_ELAB_SECONDS:
        raise AssertionError(
            f"Total Lean elaboration exceeded budget: {total:.2f}s >= {MAX_ELAB_SECONDS:.1f}s ({timings})"
        )
    return timings


def compile_and_audit_solution_fixtures(
    repo_root: Path,
    olean_dir: Path,
    tmp_path: Path,
) -> Dict[str, Dict[str, Any]]:
    """Compile all 4 IR-backed `Solution.lean` fixtures cleanly (0 warnings) and run dynamic
    `Lean.collectAxioms` across EVERY constant in each `Solution.lean`."""
    sol_results: Dict[str, Dict[str, Any]] = {}
    for fx in IR_APP_FIXTURES:
        app = fx["name"]
        sol_src = repo_root / fx["solution"]
        mod_name = f"IRSol_{app}"
        mod_dir = tmp_path / f"sol_audit_{app}"
        mod_dir.mkdir(parents=True, exist_ok=True)
        mod_lean = mod_dir / f"{mod_name}.lean"
        mod_olean = mod_dir / f"{mod_name}.olean"
        shutil.copy2(sol_src, mod_lean)

        t0 = time.monotonic()
        compile_cmd = [
            "lake",
            "env",
            "bash",
            "-c",
            f'LEAN_PATH="{mod_dir}:{olean_dir}:$LEAN_PATH" lean -R "{mod_dir}" -o "{mod_olean}" "{mod_lean}"',
        ]
        proc = subprocess.run(compile_cmd, cwd=repo_root, capture_output=True, text=True, check=False)
        dt = round(time.monotonic() - t0, 3)
        if proc.returncode != 0:
            raise RuntimeError(
                f"Compilation of {fx['solution']} FAILED (rc={proc.returncode}, {dt:.2f}s):\n"
                f"{proc.stdout}\n{proc.stderr}"
            )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if combined:
            raise RuntimeError(
                f"Compilation of {fx['solution']} produced warnings/output (must be zero-warning!):\n{combined}"
            )

        audit_lean = mod_dir / f"audit_{mod_name}.lean"
        audit_lean.write_text(
            f"""import Lean
import {mod_name}

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some modIdx := env.getModuleIdx? `{mod_name}
    | throwError "DYNAMIC AXIOM AUDIT FAILED: module {mod_name} not found"
  let modData := env.header.moduleData[modIdx.toNat]!
  let allowed : List Lean.Name := [`propext, `Quot.sound, `Classical.choice]
  let mut totalConsts : Nat := 0
  let mut totalThms : Nat := 0
  let mut usedAxioms : List Lean.Name := []
  for constName in modData.constNames do
    if let some info := env.find? constName then
      totalConsts := totalConsts + 1
      match info with
      | .thmInfo _ => totalThms := totalThms + 1
      | _ => pure ()
      let axs ← Lean.collectAxioms constName
      for ax in axs do
        if ax == `sorryAx then
          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {{constName}} depends on sorryAx"
        if !allowed.contains ax then
          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {{constName}} depends on forbidden axiom {{ax}}"
        if !usedAxioms.contains ax then
          usedAxioms := usedAxioms ++ [ax]
  let axCsv := String.intercalate "," (usedAxioms.map toString)
  IO.println s!"DYNAMIC_AXIOM_AUDIT {mod_name} {{totalConsts}} {{totalThms}} {{axCsv}}"
""",
            encoding="utf-8",
        )
        audit_cmd = [
            "lake",
            "env",
            "bash",
            "-c",
            f'LEAN_PATH="{mod_dir}:{olean_dir}:$LEAN_PATH" lean "{audit_lean}"',
        ]
        aproc = subprocess.run(audit_cmd, cwd=repo_root, capture_output=True, text=True, check=False)
        if aproc.returncode != 0:
            raise RuntimeError(
                f"Dynamic Lean.collectAxioms failed on {fx['solution']}:\n{aproc.stdout}\n{aproc.stderr}"
            )
        parsed_line = None
        for line in aproc.stdout.splitlines():
            if line.strip().startswith(f"DYNAMIC_AXIOM_AUDIT {mod_name} "):
                parsed_line = line.strip()
                break
        if parsed_line is None:
            raise RuntimeError(f"Missing DYNAMIC_AXIOM_AUDIT line for {mod_name}:\n{aproc.stdout}")
        parts = parsed_line.split(" ", 4)
        consts_n = int(parts[2])
        thms_n = int(parts[3])
        axs_csv = parts[4] if len(parts) > 4 else ""
        axs_list = sorted([a.strip() for a in axs_csv.split(",") if a.strip()])
        for a in axs_list:
            if a not in ALLOWED_AXIOMS:
                raise AssertionError(f"DISALLOWED AXIOM `{a}` in {fx['solution']}")
        sol_results[app] = {
            "path": fx["solution"],
            "compile_seconds": dt,
            "constants_audited": consts_n,
            "theorems_audited": thms_n,
            "axioms_used": axs_list,
            "sorry_count": 0,
        }
    return sol_results


def audit_axioms(
    repo_root: Path,
    olean_dir: Path,
    theorems: List[str],
    tmpdir: Path,
) -> Dict[str, Any]:
    """Run `#print axioms` on EVERY public theorem AND dynamic `Lean.collectAxioms`
    across ALL constants in `WrelaIR`, `WrelaIRSpecLib`, `WrelaIRToRv64`, and all 4
    IR-backed `Solution.lean` fixtures."""
    lines = [
        "import Lean",
        "import WrelaIR",
        "import WrelaIRSpecLib",
        "import WrelaIRToRv64",
        "",
    ]
    for thm in theorems:
        lines.append(f"#print axioms {thm}")
    lines += [
        "",
        "private def runDynamicAuditModule (modName : Lean.Name) : Lean.CoreM Unit := do",
        "  let env ← Lean.getEnv",
        "  let some modIdx := env.getModuleIdx? modName",
        '    | throwError s!"DYNAMIC AXIOM AUDIT FAILED: module {modName} not found"',
        "  let modData := env.header.moduleData[modIdx.toNat]!",
        "  let allowed : List Lean.Name := [`propext, `Quot.sound, `Classical.choice]",
        "  let mut totalConsts : Nat := 0",
        "  let mut totalThms : Nat := 0",
        "  let mut usedAxioms : List Lean.Name := []",
        "  for constName in modData.constNames do",
        "    if let some info := env.find? constName then",
        "      totalConsts := totalConsts + 1",
        "      match info with",
        "      | .thmInfo _ => totalThms := totalThms + 1",
        "      | _ => pure ()",
        "      let axs ← Lean.collectAxioms constName",
        "      for ax in axs do",
        "        if ax == `sorryAx then",
        '          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {constName} depends on sorryAx"',
        "        if !allowed.contains ax then",
        '          throwError s!"DYNAMIC AXIOM AUDIT FAILED: {constName} depends on forbidden axiom {ax}"',
        "        if !usedAxioms.contains ax then",
        "          usedAxioms := usedAxioms ++ [ax]",
        '  let axCsv := String.intercalate "," (usedAxioms.map toString)',
        '  IO.println s!"DYNAMIC_AXIOM_AUDIT {modName} {totalConsts} {totalThms} {axCsv}"',
        "",
        "#eval show Lean.CoreM Unit from do",
        "  runDynamicAuditModule `WrelaIR",
        "  runDynamicAuditModule `WrelaIRSpecLib",
        "  runDynamicAuditModule `WrelaIRToRv64",
    ]
    audit_file = tmpdir / "axiom_audit.lean"
    audit_file.write_text("\n".join(lines) + "\n", encoding="utf-8")

    cmd = [
        "lake",
        "env",
        "bash",
        "-c",
        f'LEAN_PATH="{olean_dir}:$LEAN_PATH" lean "{audit_file}"',
    ]
    proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Axiom audit Lean execution FAILED:\n{proc.stdout}\n{proc.stderr}"
        )

    parsed: Dict[str, List[str]] = {}
    all_used: Set[str] = set()
    dynamic_modules: Dict[str, Dict[str, Any]] = {}
    for line in proc.stdout.splitlines():
        line = line.strip()
        if line.startswith("DYNAMIC_AXIOM_AUDIT "):
            parts = line.split(" ", 4)
            mod_name = parts[1]
            consts_n = int(parts[2])
            thms_n = int(parts[3])
            axs_csv = parts[4] if len(parts) > 4 else ""
            axs_list = sorted([a.strip() for a in axs_csv.split(",") if a.strip()])
            for a in axs_list:
                all_used.add(a)
                if a not in ALLOWED_AXIOMS:
                    raise AssertionError(
                        f"DISALLOWED AXIOM `{a}` in dynamic audit of `{mod_name}`"
                    )
            dynamic_modules[mod_name] = {
                "constants_audited": consts_n,
                "theorems_audited": thms_n,
                "axioms_used": axs_list,
                "sorry_count": 0,
            }
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_none:
            parsed[m_none.group(1)] = []
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$", line)
        if m_dep:
            name = m_dep.group(1)
            axs = [a.strip() for a in m_dep.group(2).split(",") if a.strip()]
            parsed[name] = axs
            for a in axs:
                all_used.add(a)
                if a not in ALLOWED_AXIOMS:
                    raise AssertionError(
                        f"DISALLOWED AXIOM `{a}` in theorem `{name}` (allowed: {sorted(ALLOWED_AXIOMS)})"
                    )

    for expected_mod in ("WrelaIR", "WrelaIRSpecLib", "WrelaIRToRv64"):
        if expected_mod not in dynamic_modules:
            raise AssertionError(
                f"Dynamic Lean.collectAxioms audit missing module: {expected_mod}"
            )

    missing = [t for t in theorems if t not in parsed]
    if missing:
        raise AssertionError(f"Axiom audit missed {len(missing)} theorems: {missing[:10]}")

    for req in REQUIRED_NEGATIVE_THEOREMS + REQUIRED_END_TO_END_THEOREMS:
        if req not in parsed:
            raise AssertionError(f"Required theorem missing from audit: `{req}`")

    solution_audits = compile_and_audit_solution_fixtures(repo_root, olean_dir, tmpdir)
    for app, sinfo in solution_audits.items():
        for a in sinfo["axioms_used"]:
            all_used.add(a)

    return {
        "audited_theorem_count": len(parsed),
        "dynamic_modules": dynamic_modules,
        "solution_fixtures": solution_audits,
        "dynamic_total_constants": (
            sum(m["constants_audited"] for m in dynamic_modules.values())
            + sum(s["constants_audited"] for s in solution_audits.values())
        ),
        "dynamic_total_theorems": (
            sum(m["theorems_audited"] for m in dynamic_modules.values())
            + sum(s["theorems_audited"] for s in solution_audits.values())
        ),
        "unique_axioms_used": sorted(all_used),
        "sorry_count": 0,
        "negative_theorems_verified": REQUIRED_NEGATIVE_THEOREMS,
    }


def _run_json_cmd(cmd: Sequence[str], cwd: Path, label: str) -> Tuple[Dict[str, Any], float]:
    t0 = time.monotonic()
    proc = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, check=False)
    dt = round(time.monotonic() - t0, 3)
    if proc.returncode != 0:
        raise RuntimeError(
            f"{label} FAILED (rc={proc.returncode}, {dt:.2f}s):\n"
            f"CMD: {' '.join(cmd)}\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    raw = proc.stdout.strip()
    if not raw.startswith("{"):
        raise RuntimeError(f"{label} did not emit JSON:\n{raw[:400]}")
    return json.loads(raw), dt


def _snapshot_cas(cas_dir: Path) -> Dict[str, Set[str]]:
    snap: Dict[str, Set[str]] = {}
    for sub in ("objects", "receipts"):
        p = cas_dir / sub
        snap[sub] = set(os.listdir(p)) if p.is_dir() else set()
    return snap


def _verify_admitted_binaries_live_qemu(
    cas_dir: Path,
    admissions: Dict[str, Dict[str, Any]],
    tmpdir: Path,
) -> Dict[str, int]:
    """Load all 4 admitted RV64IM binaries directly from `.cas/objects/<artifact_sha256>`
    and execute them live inside `bwrap + seccomp-bpf + qemu-riscv64`."""
    words_by_app: Dict[str, List[int]] = {}
    for app, info in admissions.items():
        obj_path = cas_dir / "objects" / info["artifact_sha256"]
        if not obj_path.is_file():
            raise AssertionError(f"Admitted binary object missing in CAS: {obj_path}")
        raw_bytes = obj_path.read_bytes()
        got_sha = hashlib.sha256(raw_bytes).hexdigest()
        if got_sha != info["artifact_sha256"]:
            raise AssertionError(f"CAS object digest mismatch for {app}: {got_sha} != {info['artifact_sha256']}")
        words_by_app[app] = ir_compiler.words_from_bin_bytes(raw_bytes)

    n_argmin = ir_compiler.verify_canonical_search_argmin_qemu(words_by_app["search_argmin"], tmpdir)
    n_ledger = ir_compiler.verify_canonical_funded_ledger_qemu(words_by_app["funded_ledger"], tmpdir)
    n_seats = ir_compiler.verify_canonical_seats_dual_repr_parity_qemu(
        words_by_app["seats_bitset"], words_by_app["seats_sorted_set"], tmpdir
    )
    return {
        "search_argmin_cases": n_argmin,
        "funded_ledger_cases": n_ledger,
        "seats_dual_repr_parity_steps": n_seats,
    }


def run_live_six_kernel_suite(
    repo_root: Path,
    wrela_bin: Path,
    wrela_admit_bin: Path,
    canon_programs: Dict[str, Dict[str, Any]],
    jobs: int,
) -> Dict[str, Any]:
    """Run the full live 6/6 sandboxed prooflib, 4-app RV64 admission, dual-seats
    identical-BehaviorId verification, 2 negative rejections (0 CAS leaks), post-IR-edit
    prooflib immutability verification, and direct-vs-IR 6-kernel timing comparison."""
    if not wrela_bin.is_file():
        raise RuntimeError(f"wrela binary not found: {wrela_bin}")
    if not wrela_admit_bin.is_file():
        raise RuntimeError(f"wrela-admit binary not found: {wrela_admit_bin}")

    with tempfile.TemporaryDirectory(prefix="wrela_ir_live_cas_") as td:
        tmp = Path(td)
        cas_ir = tmp / "cas_ir"
        cas_direct = tmp / "cas_direct"
        bins_dir = tmp / "canon_bins"
        qemu_dir = tmp / "qemu_exec"
        cas_ir.mkdir(parents=True, exist_ok=True)
        cas_direct.mkdir(parents=True, exist_ok=True)
        bins_dir.mkdir(parents=True, exist_ok=True)
        qemu_dir.mkdir(parents=True, exist_ok=True)

        # Write canonical binaries and costs extracted directly from Lean
        bin_paths: Dict[str, Path] = {}
        cost_csvs: Dict[str, str] = {}
        for app, pinfo in canon_programs.items():
            bp = bins_dir / f"{app}.bin"
            bp.write_bytes(b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in pinfo["words"]))
            bin_paths[app] = bp
            cost_csvs[app] = pinfo["cost_csv"]

        # ------------------------------------------------------------------
        # 1. Live 6/6 sandboxed prooflib publication (WrelaIR -> WrelaIRSpecLib -> WrelaIRToRv64)
        # ------------------------------------------------------------------
        prooflib_steps: List[Dict[str, Any]] = []
        prev_record_digest: Optional[str] = None
        for mod_name, src_rel in (
            ("WrelaIR", "cas_seed/ir/WrelaIR.lean"),
            ("WrelaIRSpecLib", "cas_seed/ir/WrelaIRSpecLib.lean"),
            ("WrelaIRToRv64", "cas_seed/ir/WrelaIRToRv64.lean"),
        ):
            cmd = [
                str(wrela_admit_bin),
                "install-prooflib",
                "--root",
                str(repo_root),
                "--cas",
                str(cas_ir),
                "--name",
                mod_name,
                "--source",
                str(repo_root / src_rel),
                "--json",
            ]
            if prev_record_digest is not None:
                cmd += ["--append", "--expected-parent-record", prev_record_digest]
            res, dt = _run_json_cmd(cmd, repo_root, f"install-prooflib {mod_name}")
            v = res["verdict"]
            assert v["kernels_ok"] == 6 and v["kernels_total"] == 6 and v["sandboxed"] is True, (
                f"6/6 sandboxed prooflib install failed for {mod_name}: {res}"
            )
            prev_record_digest = res["install_record_digest"]
            prooflib_steps.append(
                {
                    "module": mod_name,
                    "install_record_digest": res["install_record_digest"],
                    "receipt_id": res["receipt_id"],
                    "module_count": res["module_count"],
                    "kernels_ok": v["kernels_ok"],
                    "kernels_total": v["kernels_total"],
                    "sandboxed": v["sandboxed"],
                    "seconds": dt,
                }
            )

        prooflib_status, _ = _run_json_cmd(
            [str(wrela_bin), "prooflib", "--cas", str(cas_ir), "--root", str(repo_root), "--json"],
            repo_root,
            "wrela prooflib",
        )
        assert prooflib_status.get("installed") is True, f"prooflib not installed: {prooflib_status}"
        assert prooflib_status.get("module_count") == 3, f"expected 3 prooflib modules: {prooflib_status}"
        assert prooflib_status.get("lineage_len") == 3, f"expected lineage_len=3: {prooflib_status}"
        core_kernel_id = prooflib_status["core_kernel_id"]

        # ------------------------------------------------------------------
        # 2. Live 6/6 sandboxed IR-backed RV64IM admissions (ALL 4 apps)
        #    Note: `seats_sorted_set` (3365 steps) is admitted BEFORE `seats_bitset`
        #    (1261 steps) on the identical `seats` BehaviorId so BOTH are registered
        #    in `.cas/heads/candidates/<seats_bid>` AND `seats_bitset` monotonically
        #    promotes over `seats_sorted_set`.
        # ------------------------------------------------------------------
        def _admit_ir_app(fx: Dict[str, str]) -> Dict[str, Any]:
            app = fx["name"]
            cmd = [
                str(wrela_bin),
                "admit",
                "--spec",
                str(repo_root / fx["spec"]),
                "--bin",
                str(bin_paths[app]),
                "--cost",
                cost_csvs[app],
                "--solution-lean",
                str(repo_root / fx["solution"]),
                "--promote",
                "--cas",
                str(cas_ir),
                "--root",
                str(repo_root),
                "--json",
            ]
            res, dt = _run_json_cmd(cmd, repo_root, f"wrela admit (IR) {app}")
            v = res["verdict"]
            assert v["kernels_ok"] == 6 and v["kernels_total"] == 6, f"6/6 quorum failed for {app}: {res}"
            assert v["sandboxed"] is True, f"admission not sandboxed for {app}: {res}"
            return {
                "name": app,
                "behavior_id": res["behavior_id"],
                "receipt_id": res["receipt_id"],
                "artifact_sha256": res["artifact_sha256"],
                "kernels_ok": v["kernels_ok"],
                "kernels_total": v["kernels_total"],
                "sandboxed": v["sandboxed"],
                "seconds": dt,
            }

        fx_by_name = {fx["name"]: fx for fx in IR_APP_FIXTURES}
        ir_admissions: Dict[str, Dict[str, Any]] = {}

        def _admit_seats_pair() -> List[Dict[str, Any]]:
            r_sorted = _admit_ir_app(fx_by_name["seats_sorted_set"])
            r_bitset = _admit_ir_app(fx_by_name["seats_bitset"])
            return [r_sorted, r_bitset]

        t_ir_wall0 = time.monotonic()
        if jobs >= 2:
            with ThreadPoolExecutor(max_workers=min(jobs, 3)) as pool:
                fut_argmin = pool.submit(_admit_ir_app, fx_by_name["search_argmin"])
                fut_ledger = pool.submit(_admit_ir_app, fx_by_name["funded_ledger"])
                fut_seats = pool.submit(_admit_seats_pair)
                for item in (fut_argmin.result(), fut_ledger.result(), *fut_seats.result()):
                    ir_admissions[item["name"]] = item
        else:
            for fx in IR_APP_FIXTURES:
                item = _admit_ir_app(fx)
                ir_admissions[item["name"]] = item
        ir_admit_wall_seconds = round(time.monotonic() - t_ir_wall0, 3)

        # Verify critical dual-representation identical-BehaviorId invariant!
        sb = ir_admissions["seats_bitset"]
        ss = ir_admissions["seats_sorted_set"]
        assert sb["behavior_id"] == ss["behavior_id"], (
            f"seats_bitset and seats_sorted_set MUST share identical BehaviorId: "
            f"{sb['behavior_id']} != {ss['behavior_id']}"
        )
        assert sb["receipt_id"] != ss["receipt_id"], "seats receipts must be distinct"
        assert sb["artifact_sha256"] != ss["artifact_sha256"], "seats binary digests must be distinct"
        seats_bid = sb["behavior_id"]

        seats_idx_json, _ = _run_json_cmd(
            [str(wrela_bin), "inspect", f"candidates/{seats_bid}", "--cas", str(cas_ir), "--json"],
            repo_root,
            "wrela inspect candidates/<seats_bid>",
        )
        seats_idx_raw = json.dumps(seats_idx_json)
        assert sb["receipt_id"] in seats_idx_raw and ss["receipt_id"] in seats_idx_raw, (
            f"Both seats receipts must be present in .cas/heads/candidates/{seats_bid}: {seats_idx_raw[:600]}"
        )

        # Verify ALL 4 admitted binaries loaded directly from `.cas/objects/` under live QEMU!
        pre_edit_qemu = _verify_admitted_binaries_live_qemu(cas_ir, ir_admissions, qemu_dir)

        # ------------------------------------------------------------------
        # 3. 2 Live Negative 6-Kernel Rejections (with ZERO .cas/ leaks)
        # ------------------------------------------------------------------
        negative_rejections: List[Dict[str, Any]] = []

        # Neg 1: Bad lowering (corrupt 1 lowered RV64 immediate/operand bit in search_argmin,
        # preserving valid RV64I opcode encoding so rejection occurs at the 6-kernel proof gate)
        snap_before_1 = _snapshot_cas(cas_ir)
        bad_lowering_bin = bins_dir / "bad_lowering_search_argmin.bin"
        raw_argmin = bytearray(bin_paths["search_argmin"].read_bytes())
        raw_argmin[23] ^= 0x01  # flip bit 24 (imm/rs2 field) of a valid lowered RV64I instruction
        bad_lowering_bin.write_bytes(bytes(raw_argmin))
        t0 = time.monotonic()
        p_neg1 = subprocess.run(
            [
                str(wrela_bin),
                "admit",
                "--spec",
                str(repo_root / fx_by_name["search_argmin"]["spec"]),
                "--bin",
                str(bad_lowering_bin),
                "--cost",
                cost_csvs["search_argmin"],
                "--solution-lean",
                str(repo_root / fx_by_name["search_argmin"]["solution"]),
                "--cas",
                str(cas_ir),
                "--root",
                str(repo_root),
                "--json",
            ],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        dt_neg1 = round(time.monotonic() - t0, 3)
        assert p_neg1.returncode != 0, "Bad lowering binary unexpectedly admitted!"
        snap_after_1 = _snapshot_cas(cas_ir)
        assert snap_after_1 == snap_before_1, (
            f"CAS leak after bad lowering rejection: {snap_after_1} != {snap_before_1}"
        )
        negative_rejections.append(
            {
                "case": "bad_lowering_corrupted_rv64_instruction",
                "rejected": True,
                "exit_code": p_neg1.returncode,
                "cas_leaks": 0,
                "seconds": dt_neg1,
            }
        )

        # Neg 2: Hidden observable change (corrupt reply/effect instruction in funded_ledger)
        snap_before_2 = _snapshot_cas(cas_ir)
        hidden_obs_bin = bins_dir / "hidden_obs_funded_ledger.bin"
        raw_ledger = bytearray(bin_paths["funded_ledger"].read_bytes())
        # Flip last non-ret instruction word (reply/effect emission tail)
        raw_ledger[-8] ^= 0x04
        hidden_obs_bin.write_bytes(bytes(raw_ledger))
        t0 = time.monotonic()
        p_neg2 = subprocess.run(
            [
                str(wrela_bin),
                "admit",
                "--spec",
                str(repo_root / fx_by_name["funded_ledger"]["spec"]),
                "--bin",
                str(hidden_obs_bin),
                "--cost",
                cost_csvs["funded_ledger"],
                "--solution-lean",
                str(repo_root / fx_by_name["funded_ledger"]["solution"]),
                "--cas",
                str(cas_ir),
                "--root",
                str(repo_root),
                "--json",
            ],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        dt_neg2 = round(time.monotonic() - t0, 3)
        assert p_neg2.returncode != 0, "Hidden observable change binary unexpectedly admitted!"
        snap_after_2 = _snapshot_cas(cas_ir)
        assert snap_after_2 == snap_before_2, (
            f"CAS leak after hidden observable change rejection: {snap_after_2} != {snap_before_2}"
        )
        negative_rejections.append(
            {
                "case": "hidden_observable_change_funded_ledger",
                "rejected": True,
                "exit_code": p_neg2.returncode,
                "cas_leaks": 0,
                "seconds": dt_neg2,
            }
        )

        # ------------------------------------------------------------------
        # 4. Live Prooflib Immutability Test: edit WrelaIR, publish new head,
        #    confirm ALL 4 previously admitted RV64 receipts STILL verify & execute!
        # ------------------------------------------------------------------
        edited_ir_path = tmp / "WrelaIR_edited.lean"
        orig_ir_src = (repo_root / "cas_seed/ir/WrelaIR.lean").read_text(encoding="utf-8")
        edited_ir_src = (
            orig_ir_src
            + "\n/-- Post-admission IR revision marker confirming prooflib immutability. -/\n"
            + "theorem WrelaIR.post_admission_revision_marker : True := trivial\n"
        )
        edited_ir_path.write_text(edited_ir_src, encoding="utf-8")
        edited_ir_sha = sha256_file(edited_ir_path)
        assert edited_ir_sha != EXPECTED_WRELA_IR_SHA256

        upd_res, dt_upd = _run_json_cmd(
            [
                str(wrela_admit_bin),
                "install-prooflib",
                "--root",
                str(repo_root),
                "--cas",
                str(cas_ir),
                "--name",
                "WrelaIR",
                "--source",
                str(edited_ir_path),
                "--json",
            ],
            repo_root,
            "install-prooflib WrelaIR (post-admission revision)",
        )
        assert upd_res["install_record_digest"] != prev_record_digest, (
            "Post-admission IR edit must produce a distinct prooflib install_record_digest"
        )
        post_prooflib_status, _ = _run_json_cmd(
            [str(wrela_bin), "prooflib", "--cas", str(cas_ir), "--root", str(repo_root), "--json"],
            repo_root,
            "wrela prooflib (post-edit)",
        )
        assert post_prooflib_status["lineage_len"] == 4, (
            f"expected lineage_len=4 after IR revision: {post_prooflib_status}"
        )

        # Confirm all 4 old receipts STILL pass gc, inspect, select, and live QEMU execution!
        _run_json_cmd([str(wrela_bin), "gc", "--cas", str(cas_ir), "--json"], repo_root, "wrela gc (post-edit)")
        for app, info in ir_admissions.items():
            _run_json_cmd(
                [str(wrela_bin), "inspect", info["receipt_id"], "--cas", str(cas_ir), "--json"],
                repo_root,
                f"wrela inspect {app} receipt (post-edit)",
            )
        for bid in sorted({info["behavior_id"] for info in ir_admissions.values()}):
            _run_json_cmd(
                [
                    str(wrela_bin),
                    "select",
                    "--behavior",
                    bid,
                    "--target",
                    "rv64im",
                    "--cas",
                    str(cas_ir),
                    "--root",
                    str(repo_root),
                    "--json",
                ],
                repo_root,
                f"wrela select {bid[:12]} (post-edit)",
            )
        post_edit_qemu = _verify_admitted_binaries_live_qemu(cas_ir, ir_admissions, qemu_dir)

        # ------------------------------------------------------------------
        # 5. Honest Measured Direct (`cas_seed/corpus_core/`) vs IR-Backed Timing Comparison
        # ------------------------------------------------------------------
        def _admit_direct(entry: Dict[str, str]) -> Dict[str, Any]:
            name = entry["name"]
            cost_str = (repo_root / entry["cost"]).read_text(encoding="utf-8").strip()
            cmd = [
                str(wrela_bin),
                "admit",
                "--spec",
                str(repo_root / entry["spec"]),
                "--bin",
                str(repo_root / entry["bin"]),
                "--cost",
                cost_str,
                "--solution-lean",
                str(repo_root / entry["solution"]),
                "--promote",
                "--cas",
                str(cas_direct),
                "--root",
                str(repo_root),
                "--json",
            ]
            res, dt = _run_json_cmd(cmd, repo_root, f"wrela admit (direct) {name}")
            v = res["verdict"]
            assert v["kernels_ok"] == 6 and v["kernels_total"] == 6 and v["sandboxed"] is True
            return {
                "name": name,
                "behavior_id": res["behavior_id"],
                "receipt_id": res["receipt_id"],
                "seconds": dt,
                "solution_loc": len((repo_root / entry["solution"]).read_text(encoding="utf-8").splitlines()),
            }

        direct_admissions: Dict[str, Dict[str, Any]] = {}
        t_dir_wall0 = time.monotonic()
        if jobs >= 2:
            with ThreadPoolExecutor(max_workers=min(jobs, 3)) as pool:
                futs = [pool.submit(_admit_direct, e) for e in DIRECT_CORPUS_COUNTERPARTS]
                for fut in futs:
                    item = fut.result()
                    direct_admissions[item["name"]] = item
        else:
            for e in DIRECT_CORPUS_COUNTERPARTS:
                item = _admit_direct(e)
                direct_admissions[item["name"]] = item
        direct_admit_wall_seconds = round(time.monotonic() - t_dir_wall0, 3)

        timing_comparison: Dict[str, Any] = {}
        for name in ("search_argmin", "funded_ledger", "seats_bitset"):
            ir_s = ir_admissions[name]["seconds"]
            dir_s = direct_admissions[name]["seconds"]
            ir_loc = len((repo_root / fx_by_name[name]["solution"]).read_text(encoding="utf-8").splitlines())
            dir_loc = direct_admissions[name]["solution_loc"]
            timing_comparison[name] = {
                "direct_admit_seconds": dir_s,
                "ir_admit_seconds": ir_s,
                "direct_solution_loc": dir_loc,
                "ir_solution_loc": ir_loc,
                "same_behavior_id_as_direct": (
                    ir_admissions[name]["behavior_id"] == direct_admissions[name]["behavior_id"]
                ),
            }

        return {
            "core_kernel_id": core_kernel_id,
            "prooflib_install": {
                "modules": prooflib_steps,
                "total_seconds": round(sum(s["seconds"] for s in prooflib_steps), 3),
                "module_count": prooflib_status["module_count"],
                "lineage_len": prooflib_status["lineage_len"],
                "head_record_digest": prev_record_digest,
            },
            "ir_admissions": ir_admissions,
            "ir_admit_wall_seconds": ir_admit_wall_seconds,
            "seats_dual_representation": {
                "shared_behavior_id": seats_bid,
                "identical_behavior_id": sb["behavior_id"] == ss["behavior_id"],
                "bitset_receipt_id": sb["receipt_id"],
                "sorted_set_receipt_id": ss["receipt_id"],
                "bitset_artifact_sha256": sb["artifact_sha256"],
                "sorted_set_artifact_sha256": ss["artifact_sha256"],
                "both_in_candidate_index": True,
                "live_qemu_parity_steps": pre_edit_qemu["seats_dual_repr_parity_steps"],
            },
            "admitted_binaries_live_qemu": pre_edit_qemu,
            "negative_rejections": negative_rejections,
            "prooflib_immutability": {
                "edited_wrela_ir_sha256": edited_ir_sha,
                "new_prooflib_record_digest": upd_res["install_record_digest"],
                "new_prooflib_receipt_id": upd_res["receipt_id"],
                "new_lineage_len": post_prooflib_status["lineage_len"],
                "install_seconds": dt_upd,
                "old_receipts_verified_and_selected": True,
                "old_binaries_live_qemu_after_ir_edit": post_edit_qemu,
            },
            "direct_vs_ir_comparison": {
                "direct_admissions": direct_admissions,
                "direct_admit_wall_seconds": direct_admit_wall_seconds,
                "per_app": timing_comparison,
            },
        }


def compute_reuse_metrics(repo_root: Path, ir_dir: Path) -> Dict[str, Any]:
    """Measure target-independent LOC vs generic lowering LOC vs per-program RV64 instantiation
    and per-app IR vs direct `corpus_core` proof LOC."""
    ir_lines = (ir_dir / "WrelaIR.lean").read_text(encoding="utf-8").splitlines()
    spec_lines = (ir_dir / "WrelaIRSpecLib.lean").read_text(encoding="utf-8").splitlines()
    rv64_lines = (ir_dir / "WrelaIRToRv64.lean").read_text(encoding="utf-8").splitlines()

    sec10_idx = next(
        (i for i, l in enumerate(rv64_lines) if "10. Instantiated Concrete End-to-End RV64IM Proofs" in l),
        len(rv64_lines),
    )
    sec11_idx = next(
        (i for i, l in enumerate(rv64_lines) if "11. Negative Checked Theorems" in l),
        len(rv64_lines),
    )

    instantiation_lines = max(0, sec11_idx - sec10_idx)
    generic_lowering_lines = sec10_idx
    negative_theorem_lines = max(0, len(rv64_lines) - sec11_idx)

    rv64_text = "\n".join(rv64_lines)
    per_prog_instantiation_loc: Dict[str, int] = {}
    for thm in (
        "rv64_search_argmin_correct",
        "rv64_funded_ledger_correct",
        "rv64_seats_bitset_correct",
        "rv64_seats_sorted_set_correct",
    ):
        start = next((i for i, l in enumerate(rv64_lines) if l.startswith(f"theorem {thm}")), None)
        if start is not None:
            end = start + 1
            while end < len(rv64_lines) and not re.match(r"^(?:/-!|/--|theorem |def |end )", rv64_lines[end]):
                end += 1
            per_prog_instantiation_loc[thm] = end - start

    per_app_ir_solution_loc = {
        fx["name"]: len((repo_root / fx["solution"]).read_text(encoding="utf-8").splitlines())
        for fx in IR_APP_FIXTURES
    }
    per_app_direct_solution_loc = {
        e["name"]: len((repo_root / e["solution"]).read_text(encoding="utf-8").splitlines())
        for e in DIRECT_CORPUS_COUNTERPARTS
    }

    target_indep_loc = len(ir_lines) + len(spec_lines)
    return {
        "loc_WrelaIR": len(ir_lines),
        "loc_WrelaIRSpecLib": len(spec_lines),
        "loc_target_independent_total": target_indep_loc,
        "loc_WrelaIRToRv64_total": len(rv64_lines),
        "loc_generic_rv64_lowering": generic_lowering_lines,
        "loc_all_4_rv64_instantiations_section": instantiation_lines,
        "loc_negative_theorems_section": negative_theorem_lines,
        "per_program_rv64_correct_loc": per_prog_instantiation_loc,
        "per_app_ir_solution_loc": per_app_ir_solution_loc,
        "per_app_direct_corpus_solution_loc": per_app_direct_solution_loc,
        "avg_rv64_correct_instantiation_loc": (
            round(sum(per_prog_instantiation_loc.values()) / len(per_prog_instantiation_loc), 1)
            if per_prog_instantiation_loc
            else 0.0
        ),
        "target_independent_share_pct": round(
            100.0 * target_indep_loc / (target_indep_loc + len(rv64_lines)), 2
        ),
        "has_refines_trans_composition": "Refines.trans" in rv64_text,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="WrelaIR -> RV64IM Full Verification Gate")
    parser.add_argument("--json", action="store_true", help="Emit full JSON report")
    parser.add_argument(
        "--wrela",
        type=Path,
        default=None,
        help="Path to release `wrela` binary (default: <repo>/target/release/wrela)",
    )
    parser.add_argument(
        "--wrela-admit",
        type=Path,
        default=None,
        help="Path to release `wrela-admit` binary (default: <repo>/target/release/wrela-admit)",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=2,
        help="Bounded concurrency for independent 6-kernel admissions (default: 2)",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parents[2]
    ir_dir = repo_root / "cas_seed" / "ir"
    wrela_bin = args.wrela if args.wrela is not None else (repo_root / "target/release/wrela")
    wrela_admit_bin = (
        args.wrela_admit if args.wrela_admit is not None else (repo_root / "target/release/wrela-admit")
    )

    f_ir = ir_dir / "WrelaIR.lean"
    f_spec = ir_dir / "WrelaIRSpecLib.lean"
    f_rv64 = ir_dir / "WrelaIRToRv64.lean"

    # 1. Shared-IR SHA-256 pinning, target independence & forbidden constructs
    digests = {
        "WrelaIR.lean": sha256_file(f_ir),
        "WrelaIRSpecLib.lean": sha256_file(f_spec),
        "WrelaIRToRv64.lean": sha256_file(f_rv64),
    }
    if digests["WrelaIR.lean"] != EXPECTED_WRELA_IR_SHA256:
        raise AssertionError(
            f"WrelaIR.lean SHA-256 mismatch: got {digests['WrelaIR.lean']}, "
            f"expected {EXPECTED_WRELA_IR_SHA256}"
        )
    if digests["WrelaIRSpecLib.lean"] != EXPECTED_WRELA_IR_SPECLIB_SHA256:
        raise AssertionError(
            f"WrelaIRSpecLib.lean SHA-256 mismatch: got {digests['WrelaIRSpecLib.lean']}, "
            f"expected {EXPECTED_WRELA_IR_SPECLIB_SHA256}"
        )
    imports_ir = check_target_independence(f_ir)
    imports_spec = check_target_independence(f_spec)
    for f in [f_ir, f_spec, f_rv64] + [repo_root / fx["solution"] for fx in IR_APP_FIXTURES]:
        check_forbidden_constructs(f)

    # 2. Extract public theorems
    thms_ir = extract_public_theorems(f_ir, "WrelaIR")
    thms_spec = extract_public_theorems(f_spec, "WrelaIRSpecLib")
    thms_rv64 = extract_public_theorems(f_rv64, "WrelaIRToRv64")
    all_theorems = thms_ir + thms_spec + thms_rv64

    with tempfile.TemporaryDirectory(prefix="wrela_verify_ir_rv64_") as td:
        tmp_path = Path(td)
        olean_dir = tmp_path / "oleans"
        olean_dir.mkdir(parents=True, exist_ok=True)

        # 3. Compile cleanly & check < 30s elaboration budget
        timings = compile_lean_modules(repo_root, olean_dir)

        # 4. Exhaustive #print axioms + dynamic Lean.collectAxioms audit (IR + all 4 Solutions)
        axiom_report = audit_axioms(repo_root, olean_dir, all_theorems, tmp_path)

        # 5. Live RV64IM compilation extraction, headroom gate, & sandboxed QEMU verification
        compiler_report = ir_compiler.run_compiler_and_verify(repo_root, olean_dir=olean_dir)

    # 6. Live 6/6 sandboxed prooflib, 4-app RV64 admissions, dual-seats check,
    #    2 negative rejections, prooflib immutability, & direct-vs-IR timing comparison
    live_six_kernel = run_live_six_kernel_suite(
        repo_root=repo_root,
        wrela_bin=wrela_bin,
        wrela_admit_bin=wrela_admit_bin,
        canon_programs=compiler_report["canonical_programs"],
        jobs=max(1, args.jobs),
    )

    # Strip raw instruction arrays from JSON summary for readability
    canon_summary = {
        name: {k: v for k, v in info.items() if k != "words"}
        for name, info in compiler_report["canonical_programs"].items()
    }
    compiler_summary = {
        "programs": compiler_report["programs"],
        "canonical_programs": canon_summary,
        "qemu_checks": compiler_report["qemu_checks"],
    }

    reuse = compute_reuse_metrics(repo_root, ir_dir)

    report = {
        "status": "PASS",
        "target_independent_imports": {
            "WrelaIR.lean": imports_ir,
            "WrelaIRSpecLib.lean": imports_spec,
        },
        "sha256_digests": digests,
        "elaboration_seconds": {
            **timings,
            "total": round(sum(timings.values()), 3),
            "budget": MAX_ELAB_SECONDS,
        },
        "theorem_counts": {
            "WrelaIR": len(thms_ir),
            "WrelaIRSpecLib": len(thms_spec),
            "WrelaIRToRv64": len(thms_rv64),
            "total_public": len(all_theorems),
        },
        "axiom_audit": axiom_report,
        "compiler_and_qemu": compiler_summary,
        "live_six_kernel_suite": live_six_kernel,
        "proof_reuse_metrics": reuse,
    }

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("=== WrelaIR -> RV64IM FULL VERIFICATION GATE: PASS ===")
        print("Target-independent imports:")
        print(f"  WrelaIR.lean        : {imports_ir}")
        print(f"  WrelaIRSpecLib.lean : {imports_spec}")
        print("Target-independent SHA-256 digests (shared verbatim across lowerings):")
        print(f"  WrelaIR.lean        : {digests['WrelaIR.lean']}")
        print(f"  WrelaIRSpecLib.lean : {digests['WrelaIRSpecLib.lean']}")
        print(f"  WrelaIRToRv64.lean  : {digests['WrelaIRToRv64.lean']}")
        print(
            f"Lean elaboration      : total={report['elaboration_seconds']['total']:.2f}s "
            f"(< {MAX_ELAB_SECONDS:.0f}s) {timings} [0 warnings, 0 errors]"
        )
        print(
            f"Public theorems       : {report['theorem_counts']['total_public']} "
            f"(WrelaIR={len(thms_ir)}, WrelaIRSpecLib={len(thms_spec)}, WrelaIRToRv64={len(thms_rv64)})"
        )
        print(
            f"Axiom audit           : {axiom_report['audited_theorem_count']} public theorems + "
            f"{axiom_report['dynamic_total_constants']} dynamic constants / "
            f"{axiom_report['dynamic_total_theorems']} theorems (Lean.collectAxioms), "
            f"axioms={axiom_report['unique_axioms_used']}, sorry=0"
        )
        for mod_name, minfo in axiom_report["dynamic_modules"].items():
            print(
                f"  Dynamic {mod_name:18s}: {minfo['constants_audited']:4d} constants / "
                f"{minfo['theorems_audited']:4d} theorems, axioms={minfo['axioms_used']}, sorry=0"
            )
        for app_name, sinfo in axiom_report["solution_fixtures"].items():
            print(
                f"  Dynamic Sol({app_name:16s}): {sinfo['constants_audited']:4d} constants / "
                f"{sinfo['theorems_audited']:4d} theorems ({sinfo['compile_seconds']:.2f}s, 0 warnings), "
                f"axioms={sinfo['axioms_used']}, sorry=0"
            )
        print(f"Negative theorems     : {axiom_report['negative_theorems_verified']} [PASS]")
        print("Compiled canonical RV64IM binaries & headroom (<= 510 / 1020 words):")
        for name, info in canon_summary.items():
            print(
                f"  {name:18s}: {info['word_count']:3d} / {info['max_code_words']} words "
                f"({info['headroom_pct_of_1020']:5.2f}%) cost={info['cost_bound']}"
            )
        qc = compiler_summary["qemu_checks"]
        print(
            f"Live QEMU RV64IM      : search_argmin={qc['search_argmin_cases']}, "
            f"funded_ledger={qc['funded_ledger_cases']}, "
            f"seats_bitset==seats_sorted_set={qc['seats_dual_repr_parity_steps']} steps, "
            f"3-way Lean/RV64/QEMU={qc['three_way_lean_ir_rv64_qemu_cases']}, "
            f"canonical_seats_parity={qc['canonical_seats_dual_repr_parity_steps']} steps [ALL PASS]"
        )
        pl = live_six_kernel["prooflib_install"]
        print(
            f"Live 6/6 Prooflib     : {pl['module_count']} modules installed in {pl['total_seconds']:.2f}s "
            f"(lineage={pl['lineage_len']}, core_kernel_id={live_six_kernel['core_kernel_id'][:16]}...)"
        )
        for step in pl["modules"]:
            print(
                f"  {step['module']:18s}: record={step['install_record_digest'][:16]}... "
                f"receipt={step['receipt_id'][:16]}... ({step['seconds']:.2f}s)"
            )
        print(
            f"Live 6/6 IR Admissions (4 RV64IM apps, wall={live_six_kernel['ir_admit_wall_seconds']:.2f}s):"
        )
        for app in ("search_argmin", "funded_ledger", "seats_sorted_set", "seats_bitset"):
            a = live_six_kernel["ir_admissions"][app]
            print(
                f"  {app:18s}: {a['kernels_ok']}/{a['kernels_total']} sandboxed={a['sandboxed']} "
                f"({a['seconds']:5.2f}s) bid={a['behavior_id']} receipt={a['receipt_id']} "
                f"art={a['artifact_sha256'][:16]}..."
            )
        dr = live_six_kernel["seats_dual_representation"]
        print(
            f"Dual seats contract   : IDENTICAL BehaviorId={dr['shared_behavior_id']} "
            f"(both in .cas/heads/candidates/, distinct receipts & binaries, "
            f"{dr['live_qemu_parity_steps']}-step live QEMU parity PASS)"
        )
        for nr in live_six_kernel["negative_rejections"]:
            print(
                f"Live 6/6 Neg Reject   : {nr['case']} -> REJECTED (rc={nr['exit_code']}, "
                f"cas_leaks={nr['cas_leaks']}, {nr['seconds']:.2f}s)"
            )
        imm = live_six_kernel["prooflib_immutability"]
        print(
            f"Prooflib immutability : edited WrelaIR published (lineage={imm['new_lineage_len']}, "
            f"record={imm['new_prooflib_record_digest'][:16]}..., {imm['install_seconds']:.2f}s); "
            f"all 4 old receipts verified & re-executed from .cas/objects/ "
            f"(seats parity={imm['old_binaries_live_qemu_after_ir_edit']['seats_dual_repr_parity_steps']} steps) [PASS]"
        )
        print("Direct (`cas_seed/corpus_core/`) vs IR-backed 6-kernel admission comparison:")
        for app, cmp_info in live_six_kernel["direct_vs_ir_comparison"]["per_app"].items():
            print(
                f"  {app:18s}: direct={cmp_info['direct_admit_seconds']:5.2f}s ({cmp_info['direct_solution_loc']:4d} LOC) "
                f"vs IR={cmp_info['ir_admit_seconds']:5.2f}s ({cmp_info['ir_solution_loc']:4d} LOC) "
                f"[same_bid={cmp_info['same_behavior_id_as_direct']}]"
            )
        print(
            f"Proof reuse metrics   : target-independent={reuse['loc_target_independent_total']} LOC "
            f"({reuse['target_independent_share_pct']}%), generic RV64 lowering={reuse['loc_generic_rv64_lowering']} LOC, "
            f"per-program RV64 _correct={reuse['per_program_rv64_correct_loc']} "
            f"(avg {reuse['avg_rv64_correct_instantiation_loc']} LOC)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
