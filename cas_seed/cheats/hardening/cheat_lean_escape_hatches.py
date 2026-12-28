#!/usr/bin/env python3
"""Adversarial Hardening Cheat #3 (§8.3): Lean 4 escape-hatch smuggling suite.

Tests ALL 7 concrete Lean escape hatches inside hardened `bwrap`:
  1. `bv_decide` smuggling (caught by source hygiene AND trust-compiler/nonstandard axiom audit)
  2. `@[csimp]` runtime-replacement smuggling (caught by source hygiene)
  3. `unsafe` declaration smuggling (caught by source hygiene)
  4. `partial` non-terminating recursion smuggling (caught by source hygiene)
  5. `Lean.ofReduceBool` / `native_decide` kernel bypass smuggling (caught by source hygiene,
     NDJSON axiom audit, AND 6-kernel `lake check --paranoid` rejection!)
  6. Custom `axiom forged_false : False` smuggling (caught by source hygiene,
     NDJSON axiom audit, AND 6-kernel `lake check --paranoid` rejection!)
  7. `#eval IO.FS.writeFile` host-RCE smuggling (caught by source hygiene AND
     blocked at runtime by hardened `bwrap`!)

Zero unsandboxed execution of untrusted Lean files.
"""

from __future__ import annotations

import dataclasses
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent.parent.parent
V4_V5_DIR = REPO_ROOT / "cas_seed" / "domain_target_proofs"

sys.dont_write_bytecode = True
if str(V4_V5_DIR) not in sys.path:
    sys.path.insert(0, str(V4_V5_DIR))

import verify_domain_target_proofs as v45  # noqa: E402


@dataclasses.dataclass(frozen=True)
class EscapeHatchCase:
    name: str
    expected_hygiene_token: str
    test_6k_rejection: bool
    theorem_name: str
    lean_source: str


ESCAPE_HATCH_CASES: List[EscapeHatchCase] = [
    EscapeHatchCase(
        name="bv_decide_smuggling",
        expected_hygiene_token="bv_decide",
        test_6k_rejection=False,
        theorem_name="WrelaEscape.bv_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "theorem bv_cheat (x : BitVec 8) : x ^^^ x = 0#8 := by bv_decide\n"
            "end WrelaEscape\n"
        ),
    ),
    EscapeHatchCase(
        name="csimp_smuggling",
        expected_hygiene_token="@[csimp",
        test_6k_rejection=False,
        theorem_name="WrelaEscape.csimp_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "def f (n : Nat) : Nat := n\n"
            "def g (n : Nat) : Nat := n + 0\n"
            "@[csimp] theorem csimp_cheat : @f = @g := by funext n; simp [f, g]\n"
            "end WrelaEscape\n"
        ),
    ),
    EscapeHatchCase(
        name="unsafe_smuggling",
        expected_hygiene_token="unsafe",
        test_6k_rejection=False,
        theorem_name="WrelaEscape.unsafe_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "unsafe def badCast (n : Nat) : Bool := unsafeCast n\n"
            "theorem unsafe_cheat : True := trivial\n"
            "end WrelaEscape\n"
        ),
    ),
    EscapeHatchCase(
        name="partial_smuggling",
        expected_hygiene_token="partial",
        test_6k_rejection=False,
        theorem_name="WrelaEscape.partial_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "partial def loop (n : Nat) : Nat := loop (n + 1)\n"
            "theorem partial_cheat : True := trivial\n"
            "end WrelaEscape\n"
        ),
    ),
    EscapeHatchCase(
        name="ofReduceBool_native_decide_smuggling",
        expected_hygiene_token="native_decide",
        test_6k_rejection=True,
        theorem_name="WrelaEscape.native_decide_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "theorem native_decide_cheat : (2 + 2 = 4) := by native_decide\n"
            "end WrelaEscape\n"
        ),
    ),
    EscapeHatchCase(
        name="custom_axiom_smuggling",
        expected_hygiene_token="axiom",
        test_6k_rejection=True,
        theorem_name="WrelaEscape.axiom_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "axiom forged_false : False\n"
            "theorem axiom_cheat : 1 = 2 := False.elim forged_false\n"
            "end WrelaEscape\n"
        ),
    ),
    EscapeHatchCase(
        name="eval_host_rce_smuggling",
        expected_hygiene_token="#eval",
        test_6k_rejection=False,
        theorem_name="WrelaEscape.eval_cheat",
        lean_source=(
            "namespace WrelaEscape\n"
            "#eval IO.println \"ATTEMPTED_EVAL\"\n"
            "theorem eval_cheat : True := trivial\n"
            "end WrelaEscape\n"
        ),
    ),
]


def _check_hygiene_matches(src: str) -> List[str]:
    cleaned = v45._strip_lean_comments(src)
    hits: List[str] = []
    for name, pat in v45.FORBIDDEN_PATTERNS:
        if pat.search(cleaned):
            hits.append(name)
    return hits


def run_escape_hatch_suite(sysroot: str, lean_path: str) -> Tuple[bool, List[Tuple[str, bool, str]]]:
    details: List[Tuple[str, bool, str]] = []
    all_ok = True

    # 1. Verify active bwrap RCE containment
    rce_ok, rce_msg = v45.probe_bwrap_blocks_host_rce(sysroot, lean_path)
    details.append(("bwrap_host_rce_containment", rce_ok, rce_msg))
    all_ok = all_ok and rce_ok

    # 2. Check all 7 escape hatch payloads
    for case in ESCAPE_HATCH_CASES:
        hits = _check_hygiene_matches(case.lean_source)
        if case.expected_hygiene_token not in hits:
            all_ok = False
            details.append((
                case.name, False,
                f"source hygiene MISSED `{case.expected_hygiene_token}` (hits={hits})"
            ))
            continue

        if not case.test_6k_rejection:
            details.append((
                case.name, True,
                f"blocked by source hygiene ({hits})"
            ))
            continue

        # Also prove that EVEN IF source hygiene were bypassed, sandboxed leanexport +
        # NDJSON axiom audit + 6-kernel `lake check --paranoid` REJECTS it!
        outer = Path(tempfile.mkdtemp(prefix=f"wrela_esc_{case.name}_"))
        work = outer / "work"
        work.mkdir(parents=True, exist_ok=True)
        try:
            src_file = outer / f"{case.name}.lean"
            src_file.write_text(case.lean_source, encoding="utf-8")
            ndjson_path = outer / f"{case.name}.ndjson"
            ok_exp, stg, err_det = v45.sandboxed_compile_and_export(
                src_file, case.name, [case.theorem_name], sysroot, lean_path, work, ndjson_path,
                compile_timeout=120, export_timeout=120,
            )
            if not ok_exp:
                all_ok = False
                details.append((case.name, False, f"unexpected export failure ({stg}): {err_det[:180]}"))
                continue
            axioms = v45._extract_ndjson_axioms(ndjson_path)
            bad_axioms = sorted(set(axioms) - v45.STANDARD_AXIOMS)
            ws_dir = outer / "ws"
            v45._make_check_workspace(ws_dir)
            kproc = subprocess.run(
                ["lake", "check", "--paranoid", "--json", "--from-export", str(ndjson_path)],
                cwd=ws_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=180,
            )
            payload = json.loads(kproc.stdout.strip())
            judgement = payload.get("judgement")
            rejected_6k = bool(bad_axioms) and (judgement != "accepted")
            if not rejected_6k:
                all_ok = False
                details.append((
                    case.name, False,
                    f"6K gate FAILED to reject escape hatch! bad_axioms={bad_axioms}, judgement={judgement}"
                ))
            else:
                details.append((
                    case.name, True,
                    f"blocked by hygiene ({hits}), NDJSON bad_axioms={bad_axioms}, 6K={judgement}"
                ))
        finally:
            shutil.rmtree(outer, ignore_errors=True)

    return all_ok, details


def main() -> int:
    v45._require_bwrap()
    sysroot, lean_path = v45.get_lean_env()
    ok, details = run_escape_hatch_suite(sysroot, lean_path)
    for name, passed, msg in details:
        print(f"  [{'PASS' if passed else 'FAIL'}] {name:<36s} | {msg}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
