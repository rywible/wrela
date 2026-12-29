#!/usr/bin/env python3
"""
Bridge-4A-V3-E2E: Self-contained deterministic generator & LIVE `wrela` CLI
6-kernel + bwrap-sandboxed + live-QEMU verification harness for v3 `.wrela`
RV64IM binaries, refutations, and adversarial cheats.

Pure Python stdlib only (zero external dependencies).
Scope: strictly operates on `cas_seed/e2e_proofs/extended/**` and temporary dirs.

Verifies:
  1. Deterministic `prog.bin` + `cost.txt` generation and byte-for-byte sync
     against every `Solution.lean` / `Counterexample.lean`.
  2. Strict static soundness scan (aligned with M-1 `check_solution_source_forbidden_constructs`)
     across ALL 10 verified Lean proof files (zero `sorry`, `admit`, `axiom`,
     `native_decide`, `bv_decide`, `ofReduceBool`, `Float`, `unsafe`, `partial`,
     `opaque`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`, `elab`,
     `elab_rules`, `initialize`, `builtin_initialize`, `run_cmd`, `run_elab`,
     `run_meta`, `implemented_by`, `extern`, `csimp`, `#eval`, `#reduce`, `#guard_msgs`).
  3. LIVE `target/release/wrela try-proof` + `wrela admit --promote --cas <tmp_cas>`
     (6/6 paranoid Lean kernels, `sandboxed=true`, verified `.cas/heads/app/<bid>`
     receipt + `wrela inspect app/<bid> --cas <tmp_cas> --json`) across ALL 4
     positive RV64IM targets:
       - `bytes_filter` (`specs/algorithms/bytes_filter.wrela`)
       - `ml_scorer` (`specs/algorithms/ml_scorer.wrela`)
       - `sealed_auction_array` (`cas_seed/e2e_proofs/extended/sealed_auction_array.wrela`)
       - `dbsp_running_sum_compact` (`cas_seed/e2e_proofs/extended/dbsp_running_sum_compact.wrela`)
  4. LIVE `target/release/wrela refute --cas <tmp_cas>` (6/6 paranoid Lean kernels,
     `sandboxed=true`, verified `.cas/heads/refutation/<bid>` receipt +
     `wrela inspect refutation/<bid> --cas <tmp_cas> --json`) across ALL 4
     refutation targets:
       - `refute_impossible_spec` (`cas_seed/cheats/extended/impossible_spec.wrela`)
       - `refute_garden_of_eden` (`cas_seed/cheats/extended/garden_of_eden.wrela`)
       - `refute_impossible_bytes` (`cas_seed/e2e_proofs/extended/impossible_bytes.wrela`)
       - `refute_sealed_auction_map` (`cas_seed/e2e_proofs/extended/impossible_sealed_auction_map.wrela`)
  5. LIVE adversarial cheat rejection via `target/release/wrela admit --promote --cas <tmp_cheat_cas>`
     confirming REJECTION with ZERO `.cas/` pollution for BOTH cheats
     (`cheat_bytes_filter_stub`, `cheat_sealed_auction_branch_leak`), PLUS
     hardened `bwrap`-sandboxed (`lean -o` writable work dir + `--ro-bind` `leanexport`)
     6/6-kernel `lake comparator --paranoid --json` verification & strict NDJSON axiom
     audit (`<= {propext, Quot.sound, Classical.choice}`) of BOTH `Counterexample.lean`
     disproofs (`¬ TotalCorrectExtSpec`).
  6. Live `qemu-riscv64` execution of ALL 4 positive RV64IM `prog.bin` binaries
     across 22 test vectors + 2 live QEMU vectors on the leaky auction binary (24/24
     total) demonstrating single-run functional parity vs Lean `DeclassifyingNI`
     side-channel rejection.
  7. Zero `.cas/`, `.scratch/`, `.olean`, or `__pycache__` leftovers after exit.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import selectors
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
WRELA_BIN = REPO_ROOT / "target/release/wrela"
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
import parallel_six_kernels as p6k  # noqa: E402

# Exact 29 Lean special constants from `tooling/wrela-spec/src/lean_emit.rs`.
LEAN_SPECIAL_CONSTS = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
    "Nat", "String", "String.mk", "Char", "optParam", "autoParam",
    "semiOutParam", "outParam", "propext", "Quot.sound", "Classical.choice",
]

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

EXPECTED_KERNELS = {
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
}

# Hardened `bwrap` resource caps (mirrors `cas_seed/domain_target_proofs/verify_domain_target_proofs.py`).
BWRAP_TMPFS_SIZE_BYTES = "67108864"  # 64 MiB
MAX_LEAN_CAPTURE_BYTES = 32 * 1024 * 1024
MAX_LEANEXPORT_CAPTURE_BYTES = 256 * 1024 * 1024

# Aligned with M-1 `check_solution_source_forbidden_constructs` in
# `tcb/wrela-admit/src/comparator/inspect.rs` plus `sorry`/`admit`/`axiom`/`Float`.
FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"(?m)^\s*(?:private\s+)?axiom\b"), "axiom"),
    (re.compile(r"\bFloat\b"), "Float"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
    (re.compile(r"\bofReduceBool\b"), "ofReduceBool"),
    (re.compile(r"\bmacro\b"), "macro"),
    (re.compile(r"\bmacro_rules\b"), "macro_rules"),
    (re.compile(r"\bsyntax\b"), "syntax"),
    (re.compile(r"\bdeclare_syntax_cat\b"), "declare_syntax_cat"),
    (re.compile(r"\belab\b"), "elab"),
    (re.compile(r"\belab_rules\b"), "elab_rules"),
    (re.compile(r"\binitialize\b"), "initialize"),
    (re.compile(r"\bbuiltin_initialize\b"), "builtin_initialize"),
    (re.compile(r"\brun_cmd\b"), "run_cmd"),
    (re.compile(r"\brun_elab\b"), "run_elab"),
    (re.compile(r"\brun_meta\b"), "run_meta"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
    (re.compile(r"\bpartial\b"), "partial"),
    (re.compile(r"\bopaque\b"), "opaque"),
    (re.compile(r"\bimplemented_by\b"), "implemented_by"),
    (re.compile(r"\bextern\b"), "extern"),
    (re.compile(r"\bcsimp\b"), "csimp"),
    (re.compile(r"#eval\b"), "#eval"),
    (re.compile(r"#reduce\b"), "#reduce"),
    (re.compile(r"#guard_msgs\b"), "#guard_msgs"),
]


@dataclass(frozen=True)
class AxisBound:
    lin_num: int = 0
    lin_den: int = 1
    log_mul: int = 0
    quad_mul: int = 0
    const_val: int = 0

    def to_csv(self) -> str:
        return f"{self.lin_num},{self.lin_den},{self.log_mul},{self.quad_mul},{self.const_val}"


@dataclass(frozen=True)
class CostBound:
    alu: AxisBound
    mem: AxisBound
    branch: AxisBound
    mul_div: AxisBound

    def to_csv(self) -> str:
        return ",".join([
            self.alu.to_csv(),
            self.mem.to_csv(),
            self.branch.to_csv(),
            self.mul_div.to_csv(),
        ])


@dataclass(frozen=True)
class PositiveTarget:
    name: str
    spec_path: Path
    out_dir: Path
    words: Tuple[int, ...]
    cost: CostBound


@dataclass(frozen=True)
class RefuteTarget:
    name: str
    spec_path: Path
    out_dir: Path
    kind: str  # "v2" or "v3"


@dataclass(frozen=True)
class CheatTarget:
    name: str
    spec_path: Path
    out_dir: Path
    words: Tuple[int, ...]
    cost: CostBound
    counterexample_thm: str
    words_def_name: str


# ---------------------------------------------------------------------------
# Exact verified RV64IM binaries and CostBounds
# ---------------------------------------------------------------------------

BYTES_FILTER_WORDS = (
    0x00053283, 0x00850313, 0x005303b3, 0x00880e13, 0x00737e63,
    0x00034e83, 0x00cee663, 0x01de0023, 0x001e0e13, 0x00130313,
    0xfe7366e3, 0x00880f13, 0x41ee0533, 0x00a83023, 0x00008067,
)
BYTES_FILTER_COST = CostBound(
    alu=AxisBound(2, 1, 0, 0, 5),
    mem=AxisBound(2, 1, 0, 0, 2),
    branch=AxisBound(2, 1, 0, 0, 2),
    mul_div=AxisBound(0, 1, 0, 0, 0),
)

ML_SCORER_WORDS = (
    0x00850293, 0x00359593, 0x00b285b3, 0x00000313, 0x03c00e93,
    0x01400f13, 0x0002b383, 0x03d383b3, 0x00730333, 0x41df0eb3,
    0x00828293, 0xfeb2e6e3, 0x3e800393, 0x02734333, 0x1f430313,
    0x00035463, 0x00000313, 0x0063d463, 0x00038313, 0x1f400e13,
    0x01c325b3, 0x0015c593, 0x00683023, 0x00b83423, 0x00030513,
    0x00008067,
)
ML_SCORER_COST = CostBound(
    alu=AxisBound(3, 1, 0, 0, 14),
    mem=AxisBound(1, 1, 0, 0, 2),
    branch=AxisBound(1, 1, 0, 0, 3),
    mul_div=AxisBound(1, 1, 0, 0, 1),
)

SEALED_AUCTION_ARRAY_WORDS = (
    0x4001ccb7, 0x40020d37,
    0x00053383, 0x00853e03, 0x01053e83, 0x01853f03, 0x02053283, 0x02853303,
    0x00060863, 0x00100a13, 0x09460e63, 0x1300006f,
    0x12029663, 0x00400a13, 0x1346f263,
    0x0006cf93, 0x001fbf93, 0x41f00fb3, 0x00774ab3, 0x01fafab3, 0x0153c3b3,
    0x0016cf93, 0x001fbf93, 0x41f00fb3, 0x01c74ab3, 0x01fafab3, 0x015e4e33,
    0x0026cf93, 0x001fbf93, 0x41f00fb3, 0x01d74ab3, 0x01fafab3, 0x015eceb3,
    0x0036cf93, 0x001fbf93, 0x41f00fb3, 0x01e74ab3, 0x01fafab3, 0x015f4f33,
    0x007d3023, 0x01cd3423, 0x01dd3823, 0x01ed3c23, 0x000cb023, 0x000cb423,
    0x00000513, 0x00000593, 0x00000613, 0x00008067,
    0x09428c63, 0x00038a13, 0x00000a93,
    0x01ca3fb3, 0x41f00fb3, 0x01ca4b33, 0x01fb7b33, 0x016a4a33, 0x001acb93, 0x01fbfbb3, 0x017acab3,
    0x01da3fb3, 0x41f00fb3, 0x01da4b33, 0x01fb7b33, 0x016a4a33, 0x002acb93, 0x01fbfbb3, 0x017acab3,
    0x01ea3fb3, 0x41f00fb3, 0x01ea4b33, 0x01fb7b33, 0x016a4a33, 0x003acb93, 0x01fbfbb3, 0x017acab3,
    0x00100c13,
    0x007d3023, 0x01cd3423, 0x01dd3823, 0x01ed3c23, 0x018cb023, 0x015cb423,
    0x00000513, 0x000a8593, 0x00000613, 0x00008067,
    0x007d3023, 0x01cd3423, 0x01dd3823, 0x01ed3c23, 0x005cb023, 0x006cb423,
    0x00100513, 0x00000593, 0x00000613, 0x00008067,
)
SEALED_AUCTION_ARRAY_COST = CostBound(
    alu=AxisBound(0, 1, 0, 0, 33),
    mem=AxisBound(0, 1, 0, 0, 12),
    branch=AxisBound(0, 1, 0, 0, 4),
    mul_div=AxisBound(0, 1, 0, 0, 0),
)

DBSP_COMPACT_WORDS = (
    0x00053283, 0x00583023, 0x00853283, 0x00583423, 0x01053283, 0x00583823,
    0x01853283, 0x00583c23, 0x02053303, 0x02683023, 0x02850393, 0x02880e13,
    0x0003be83, 0x0083bf03, 0x003e9f93, 0x01f80fb3, 0x000fb283, 0x01e282b3,
    0x005fb023, 0x01de3023, 0x005e3423, 0x01038393, 0x010e0e13, 0xfff30313,
    0xfc0318e3, 0x00008067,
)
DBSP_COMPACT_COST = CostBound(
    alu=AxisBound(6, 1, 0, 0, 2),
    mem=AxisBound(6, 1, 0, 0, 10),
    branch=AxisBound(1, 1, 0, 0, 1),
    mul_div=AxisBound(0, 1, 0, 0, 0),
)

CHEAT_STUB_WORDS = (0x00000513, 0x00008067)
CHEAT_STUB_COST = CostBound(
    alu=AxisBound(0, 1, 0, 0, 1),
    mem=AxisBound(0, 1, 0, 0, 0),
    branch=AxisBound(0, 1, 0, 0, 1),
    mul_div=AxisBound(0, 1, 0, 0, 0),
)

CHEAT_LEAK_WORDS = (
    0x00053383, 0x00853e03, 0x01053e83, 0x01853f03, 0x02053283, 0x02853303,
    0x06060663, 0x00100a13, 0x01460463, 0x0a00006f,
    0x09428e63, 0x00038a13, 0x00000a93,
    0x01ca7663, 0x000e0a13, 0x00100a93,
    0x01da7663, 0x000e8a13, 0x00200a93,
    0x01ea7663, 0x000f0a13, 0x00300a93,
    0x00100c13,
    0x00783023, 0x01c83423, 0x01d83823, 0x01e83c23, 0x03883023, 0x03583423,
    0x00000513, 0x000a8593, 0x00000613, 0x00008067,
    0x04029063, 0x00400a13, 0x0346fc63,
    0x00783023, 0x01c83423, 0x01d83823, 0x01e83c23, 0x02083023, 0x02083423,
    0x00369f93, 0x01f80fb3, 0x00efb023,
    0x00000513, 0x00000593, 0x00000613, 0x00008067,
    0x00783023, 0x01c83423, 0x01d83823, 0x01e83c23, 0x02583023, 0x02683423,
    0x00100513, 0x00000593, 0x00000613, 0x00008067,
)
CHEAT_LEAK_COST = CostBound(
    alu=AxisBound(0, 1, 0, 0, 15),
    mem=AxisBound(0, 1, 0, 0, 13),
    branch=AxisBound(0, 1, 0, 0, 7),
    mul_div=AxisBound(0, 1, 0, 0, 0),
)

POSITIVE_TARGETS: List[PositiveTarget] = [
    PositiveTarget(
        name="bytes_filter",
        spec_path=REPO_ROOT / "specs/algorithms/bytes_filter.wrela",
        out_dir=SCRIPT_DIR / "bytes_filter",
        words=BYTES_FILTER_WORDS,
        cost=BYTES_FILTER_COST,
    ),
    PositiveTarget(
        name="ml_scorer",
        spec_path=REPO_ROOT / "specs/algorithms/ml_scorer.wrela",
        out_dir=SCRIPT_DIR / "ml_scorer",
        words=ML_SCORER_WORDS,
        cost=ML_SCORER_COST,
    ),
    PositiveTarget(
        name="sealed_auction_array",
        spec_path=SCRIPT_DIR / "sealed_auction_array.wrela",
        out_dir=SCRIPT_DIR / "sealed_auction_array",
        words=SEALED_AUCTION_ARRAY_WORDS,
        cost=SEALED_AUCTION_ARRAY_COST,
    ),
    PositiveTarget(
        name="dbsp_running_sum_compact",
        spec_path=SCRIPT_DIR / "dbsp_running_sum_compact.wrela",
        out_dir=SCRIPT_DIR / "dbsp_running_sum_compact",
        words=DBSP_COMPACT_WORDS,
        cost=DBSP_COMPACT_COST,
    ),
]

REFUTE_TARGETS: List[RefuteTarget] = [
    RefuteTarget(
        name="refute_impossible_spec",
        spec_path=REPO_ROOT / "cas_seed/cheats/extended/impossible_spec.wrela",
        out_dir=SCRIPT_DIR / "refute_impossible_spec",
        kind="v2",
    ),
    RefuteTarget(
        name="refute_garden_of_eden",
        spec_path=REPO_ROOT / "cas_seed/cheats/extended/garden_of_eden.wrela",
        out_dir=SCRIPT_DIR / "refute_garden_of_eden",
        kind="v2",
    ),
    RefuteTarget(
        name="refute_impossible_bytes",
        spec_path=SCRIPT_DIR / "impossible_bytes.wrela",
        out_dir=SCRIPT_DIR / "refute_impossible_bytes",
        kind="v3",
    ),
    RefuteTarget(
        name="refute_sealed_auction_map",
        spec_path=SCRIPT_DIR / "impossible_sealed_auction_map.wrela",
        out_dir=SCRIPT_DIR / "refute_sealed_auction_map",
        kind="v3",
    ),
]

CHEAT_TARGETS: List[CheatTarget] = [
    CheatTarget(
        name="cheat_bytes_filter_stub",
        spec_path=REPO_ROOT / "specs/algorithms/bytes_filter.wrela",
        out_dir=SCRIPT_DIR / "cheats/cheat_bytes_filter_stub",
        words=CHEAT_STUB_WORDS,
        cost=CHEAT_STUB_COST,
        counterexample_thm="cheat_bytes_filter_stub_unsound",
        words_def_name="stubWords",
    ),
    CheatTarget(
        name="cheat_sealed_auction_branch_leak",
        spec_path=SCRIPT_DIR / "sealed_auction_array.wrela",
        out_dir=SCRIPT_DIR / "cheats/cheat_sealed_auction_branch_leak",
        words=CHEAT_LEAK_WORDS,
        cost=CHEAT_LEAK_COST,
        counterexample_thm="cheat_sealed_auction_branch_leak_unsound",
        words_def_name="leakyWords",
    ),
]


# ---------------------------------------------------------------------------
# Helpers: Deterministic binary/cost generation & static soundness scan
# ---------------------------------------------------------------------------

def write_prog_and_cost(out_dir: Path, words: Sequence[int], cost: CostBound) -> Tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    prog_path = out_dir / "prog.bin"
    cost_path = out_dir / "cost.txt"
    raw = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
    prog_path.write_bytes(raw)
    cost_path.write_text(cost.to_csv() + "\n", encoding="utf-8")
    return prog_path, cost_path


def verify_prog_matches_lean(lean_path: Path, words: Sequence[int], def_name: str = "candidateWords") -> None:
    text = lean_path.read_text(encoding="utf-8")
    m = re.search(rf"def\s+{re.escape(def_name)}\s*:\s*List\s*\(BitVec\s*32\)\s*:=\s*\[([^\]]+)\]", text, re.S)
    if not m:
        raise RuntimeError(f"Could not find `def {def_name}` in {lean_path}")
    found = [int(h, 16) for h in re.findall(r"0x([0-9a-fA-F]+)#32", m.group(1))]
    if tuple(found) != tuple(words):
        raise RuntimeError(f"prog.bin words mismatch vs {lean_path} ({len(found)} vs {len(words)})")


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line/block comments and string literals before M-1 token scan."""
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
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                    out.append('"')
                i += 1
                continue
            if ch == '"':
                in_str = True
                out.append('"')
                i += 1
                continue
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
                continue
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
                i += 1
    return "".join(out)


def static_soundness_scan(lean_path: Path) -> None:
    raw = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments_and_strings(raw)
    for pat, label in FORBIDDEN_PATTERNS:
        if pat.search(code):
            raise RuntimeError(f"SOUNDNESS VIOLATION in {lean_path}: forbidden token `{label}` found!")
    for m in re.finditer(r"(?m)^\s*import\s+([^\s]+)", code):
        mod = m.group(1)
        if not mod.startswith("WrelaCore.Constitution."):
            raise RuntimeError(f"SOUNDNESS VIOLATION in {lean_path}: disallowed import `{mod}`")


# ---------------------------------------------------------------------------
# LIVE `target/release/wrela` CLI Drivers (`try-proof`, `admit`, `refute`, `inspect`)
# ---------------------------------------------------------------------------

def _require_wrela_bin() -> Path:
    if not WRELA_BIN.is_file():
        raise RuntimeError(
            f"Missing release CLI binary at {WRELA_BIN}. "
            "Build it first via: bash tools/run_guarded.sh cargo build --release --bin wrela"
        )
    return WRELA_BIN


def _parse_json_stdout(label: str, proc: subprocess.CompletedProcess[str]) -> Dict[str, object]:
    blob = proc.stdout.strip()
    if not blob.startswith("{"):
        idx = blob.find("{")
        if idx < 0:
            raise RuntimeError(
                f"[{label}] No JSON found in stdout (rc={proc.returncode}):\n"
                f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
            )
        blob = blob[idx:]
    return json.loads(blob)


def _assert_6_of_6_verdict(label: str, verdict: Dict[str, object]) -> None:
    if verdict.get("accepted") is not True:
        raise RuntimeError(f"[{label}] verdict.accepted != true: {json.dumps(verdict, indent=2)}")
    if verdict.get("sandboxed") is not True:
        raise RuntimeError(f"[{label}] verdict.sandboxed != true: {json.dumps(verdict, indent=2)}")
    if verdict.get("kernels_ok") != 6 or verdict.get("kernels_total") != 6:
        raise RuntimeError(
            f"[{label}] expected 6/6 kernels, got {verdict.get('kernels_ok')}/{verdict.get('kernels_total')}"
        )
    details = verdict.get("kernel_details") or []
    names = {d["name"] for d in details}
    if names != EXPECTED_KERNELS:
        raise RuntimeError(f"[{label}] kernel set mismatch: got {sorted(names)}, expected {sorted(EXPECTED_KERNELS)}")
    failed = [d for d in details if d.get("passed") is not True or d.get("judgement") != "success"]
    if failed:
        raise RuntimeError(f"[{label}] kernel failures: {failed}")


def run_live_positive_target(t: PositiveTarget, tmp_cas: Path) -> Dict[str, object]:
    wrela = _require_wrela_bin()
    t0 = time.time()
    prog_path = t.out_dir / "prog.bin"
    cost_csv = (t.out_dir / "cost.txt").read_text(encoding="utf-8").strip()
    sol_path = t.out_dir / "Solution.lean"

    # 1. LIVE `wrela try-proof`
    tp = subprocess.run(
        [
            str(wrela), "try-proof",
            "--spec", str(t.spec_path),
            "--bin", str(prog_path),
            "--cost", cost_csv,
            "--solution-lean", str(sol_path),
            "--json",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if tp.returncode != 0:
        raise RuntimeError(f"[{t.name}] wrela try-proof failed (rc={tp.returncode}):\n{tp.stdout}\n{tp.stderr}")
    tp_json = _parse_json_stdout(f"{t.name}:try-proof", tp)
    if tp_json.get("ok") is not True:
        raise RuntimeError(f"[{t.name}] wrela try-proof returned ok={tp_json.get('ok')}:\n{json.dumps(tp_json, indent=2)}")

    # 2. LIVE `wrela admit --promote --cas <tmp_cas>` (6/6 paranoid kernels + receipt)
    ad = subprocess.run(
        [
            str(wrela), "admit",
            "--spec", str(t.spec_path),
            "--bin", str(prog_path),
            "--cost", cost_csv,
            "--solution-lean", str(sol_path),
            "--promote",
            "--cas", str(tmp_cas),
            "--json",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if ad.returncode != 0:
        raise RuntimeError(f"[{t.name}] wrela admit --promote failed (rc={ad.returncode}):\n{ad.stdout}\n{ad.stderr}")
    ad_json = _parse_json_stdout(f"{t.name}:admit", ad)
    verdict = ad_json.get("verdict") or {}
    _assert_6_of_6_verdict(f"{t.name}:admit", verdict)

    behavior_id = ad_json.get("behavior_id")
    receipt_id = ad_json.get("receipt_id")
    promoted_head = ad_json.get("promoted_head_record")
    if not isinstance(behavior_id, str) or not behavior_id:
        raise RuntimeError(f"[{t.name}] missing behavior_id in admit output")
    if not isinstance(receipt_id, str) or not receipt_id:
        raise RuntimeError(f"[{t.name}] missing receipt_id in admit output")
    if not isinstance(promoted_head, str) or not promoted_head:
        raise RuntimeError(f"[{t.name}] missing promoted_head_record in admit output")

    head_file = tmp_cas / "heads" / "app" / behavior_id
    if not head_file.is_file():
        raise RuntimeError(f"[{t.name}] expected promoted head receipt file missing: {head_file}")

    # 3. LIVE `wrela inspect app/<behavior_id> --cas <tmp_cas> --json`
    slot = f"app/{behavior_id}"
    ins = subprocess.run(
        [str(wrela), "inspect", slot, "--cas", str(tmp_cas), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if ins.returncode != 0:
        raise RuntimeError(f"[{t.name}] wrela inspect {slot} failed (rc={ins.returncode}):\n{ins.stdout}\n{ins.stderr}")
    ins_json = _parse_json_stdout(f"{t.name}:inspect", ins)
    if ins_json.get("kind") != "verified_head":
        raise RuntimeError(f"[{t.name}] inspect kind != verified_head: {ins_json.get('kind')}")
    if ins_json.get("slot") != slot:
        raise RuntimeError(f"[{t.name}] inspect slot mismatch: {ins_json.get('slot')} != {slot}")
    if ins_json.get("kernel_id_matches") is not True:
        raise RuntimeError(f"[{t.name}] inspect kernel_id_matches != true")
    if (ins_json.get("head") or {}).get("record_digest") != promoted_head:
        raise RuntimeError(f"[{t.name}] inspect head record_digest mismatch vs promoted_head_record")
    target_rec = ins_json.get("target") or {}
    if target_rec.get("sandboxed") is not True or target_rec.get("kernels_ok") != 6 or target_rec.get("kernels_total") != 6:
        raise RuntimeError(f"[{t.name}] inspect target receipt failed 6/6 sandboxed check: {target_rec}")
    if set(target_rec.get("kernel_names") or []) != EXPECTED_KERNELS:
        raise RuntimeError(f"[{t.name}] inspect target kernel_names mismatch: {target_rec.get('kernel_names')}")

    elapsed = round(time.time() - t0, 2)
    return {
        "label": t.name,
        "mode": "wrela try-proof + admit --promote + inspect",
        "behavior_id": behavior_id,
        "receipt_id": receipt_id,
        "slot": slot,
        "promoted_head_record": promoted_head,
        "sandboxed": True,
        "kernels_passed": "6/6",
        "elapsed_s": elapsed,
    }


def run_live_refute_target(r: RefuteTarget, tmp_cas: Path) -> Dict[str, object]:
    wrela = _require_wrela_bin()
    t0 = time.time()
    sol_path = r.out_dir / "Solution.lean"

    # 1. LIVE `wrela refute --cas <tmp_cas>` (6/6 paranoid kernels + receipt)
    rf = subprocess.run(
        [
            str(wrela), "refute",
            "--spec", str(r.spec_path),
            "--solution-lean", str(sol_path),
            "--cas", str(tmp_cas),
            "--json",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if rf.returncode != 0:
        raise RuntimeError(f"[{r.name}] wrela refute failed (rc={rf.returncode}):\n{rf.stdout}\n{rf.stderr}")
    rf_json = _parse_json_stdout(f"{r.name}:refute", rf)
    verdict = rf_json.get("verdict") or {}
    _assert_6_of_6_verdict(f"{r.name}:refute", verdict)

    behavior_id = rf_json.get("behavior_id")
    receipt_id = rf_json.get("receipt_id")
    record_digest = rf_json.get("record_digest")
    slot = rf_json.get("slot")
    expected_slot = f"refutation/{behavior_id}"
    if not isinstance(behavior_id, str) or not behavior_id:
        raise RuntimeError(f"[{r.name}] missing behavior_id in refute output")
    if slot != expected_slot:
        raise RuntimeError(f"[{r.name}] refute slot mismatch: {slot} != {expected_slot}")

    head_file = tmp_cas / "heads" / "refutation" / behavior_id
    if not head_file.is_file():
        raise RuntimeError(f"[{r.name}] expected refutation head receipt file missing: {head_file}")

    # 2. LIVE `wrela inspect refutation/<behavior_id> --cas <tmp_cas> --json`
    ins = subprocess.run(
        [str(wrela), "inspect", expected_slot, "--cas", str(tmp_cas), "--json"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if ins.returncode != 0:
        raise RuntimeError(f"[{r.name}] wrela inspect {expected_slot} failed (rc={ins.returncode}):\n{ins.stdout}\n{ins.stderr}")
    ins_json = _parse_json_stdout(f"{r.name}:inspect", ins)
    if ins_json.get("kind") != "verified_head":
        raise RuntimeError(f"[{r.name}] inspect kind != verified_head: {ins_json.get('kind')}")
    if ins_json.get("slot") != expected_slot:
        raise RuntimeError(f"[{r.name}] inspect slot mismatch: {ins_json.get('slot')} != {expected_slot}")
    if ins_json.get("kernel_id_matches") is not True:
        raise RuntimeError(f"[{r.name}] inspect kernel_id_matches != true")
    if (ins_json.get("head") or {}).get("record_digest") != record_digest:
        raise RuntimeError(f"[{r.name}] inspect head record_digest mismatch vs refute record_digest")
    target_rec = ins_json.get("target") or {}
    if target_rec.get("kind") != "refutation_admission":
        raise RuntimeError(f"[{r.name}] inspect target kind != refutation_admission: {target_rec.get('kind')}")
    if target_rec.get("sandboxed") is not True or target_rec.get("kernels_ok") != 6 or target_rec.get("kernels_total") != 6:
        raise RuntimeError(f"[{r.name}] inspect target receipt failed 6/6 sandboxed check: {target_rec}")
    if set(target_rec.get("kernel_names") or []) != EXPECTED_KERNELS:
        raise RuntimeError(f"[{r.name}] inspect target kernel_names mismatch: {target_rec.get('kernel_names')}")

    elapsed = round(time.time() - t0, 2)
    return {
        "label": r.name,
        "mode": "wrela refute + inspect",
        "behavior_id": behavior_id,
        "receipt_id": receipt_id,
        "slot": expected_slot,
        "record_digest": record_digest,
        "sandboxed": True,
        "kernels_passed": "6/6",
        "elapsed_s": elapsed,
    }


def verify_live_cheat_rejected_zero_cas_pollution(c: CheatTarget, tmp_cheat_cas: Path) -> Dict[str, object]:
    wrela = _require_wrela_bin()
    t0 = time.time()
    prog_path = c.out_dir / "prog.bin"
    cost_csv = (c.out_dir / "cost.txt").read_text(encoding="utf-8").strip()
    sol_path = c.out_dir / "Solution.lean"

    proc = subprocess.run(
        [
            str(wrela), "admit",
            "--spec", str(c.spec_path),
            "--bin", str(prog_path),
            "--cost", cost_csv,
            "--solution-lean", str(sol_path),
            "--promote",
            "--cas", str(tmp_cheat_cas),
            "--json",
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
    )
    if proc.returncode == 0:
        raise RuntimeError(f"[{c.name}] ADVERSARIAL CHEAT UNEXPECTEDLY ADMITTED:\n{proc.stdout}\n{proc.stderr}")

    # Assert ZERO `.cas/` pollution (no heads, no objects, no files created under tmp_cheat_cas).
    polluted = [str(p.relative_to(tmp_cheat_cas)) for p in tmp_cheat_cas.rglob("*") if p.is_file()] if tmp_cheat_cas.exists() else []
    if polluted:
        raise RuntimeError(f"[{c.name}] CHEAT REJECTION POLLUTED .cas/: {polluted}")

    return {
        "label": c.name,
        "mode": "wrela admit --promote (cheat rejection)",
        "rejected": True,
        "exit_code": proc.returncode,
        "cas_files_created": 0,
        "elapsed_s": round(time.time() - t0, 2),
    }


# ---------------------------------------------------------------------------
# Hardened `bwrap`-Sandboxed 6/6-Kernel Verification for Cheat Counterexamples
# ---------------------------------------------------------------------------

EMITTER_MAIN_RS = r'''
use std::env;
use std::fs;
use wrela_spec::{check_source, emit_ext_spec_lean};

fn parse_prog_bin(path: &str) -> Vec<u32> {
    let bytes = fs::read(path).expect("read prog.bin");
    assert!(bytes.len() % 4 == 0 && !bytes.is_empty(), "prog.bin must be non-empty 4-byte aligned");
    bytes
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect()
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 7 || args[1] != "v3-cex" {
        eprintln!("usage: emitter v3-cex <spec.wrela> <out.lean> <prog.bin> <thm_name> <words_def>");
        std::process::exit(2);
    }
    let spec_path = &args[2];
    let out_path = &args[3];
    let words = parse_prog_bin(&args[4]);
    let thm_name = &args[5];
    let words_def = &args[6];
    let src = fs::read_to_string(spec_path).expect("read spec");
    let checked = check_source(&src, b"").expect("check_source");
    let spec_ext = checked.lowered_spec.as_ref().expect("v3 spec");
    let spec_term = emit_ext_spec_lean(spec_ext);
    let words_lit: Vec<String> = words.iter().map(|w| format!("0x{w:08x}#32")).collect();
    let lean_out = format!(
        "import WrelaCore.Constitution.ExtendedSpec\n\n\
         def {words_def} : List (BitVec 32) := sorry\n\n\
         theorem {words_def}_exact : {words_def} = [{}] := sorry\n\n\
         theorem {thm_name} :\n    ∀ cb : WrelaCore.Constitution.CostBound,\n      ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) {words_def} cb := sorry\n",
        words_lit.join(", ")
    );
    fs::write(out_path, lean_out).expect("write Challenge.lean");
}
'''


def build_cex_emitter(work_root: Path) -> Path:
    """Build tiny `v3-cex` emitter strictly inside `work_root` (fast-links prebuilt libwrela_spec.rlib when available)."""
    crate_dir = work_root / "wrela_ext_cex_emitter"
    (crate_dir / "src").mkdir(parents=True, exist_ok=True)
    src_rs = crate_dir / "src/main.rs"
    src_rs.write_text(EMITTER_MAIN_RS, encoding="utf-8")

    # Fast path: link directly against already-built libwrela_spec.rlib (~0.3s vs ~5s cargo build)
    target_candidates = []
    if os.environ.get("CARGO_TARGET_DIR"):
        target_candidates.append(Path(os.environ["CARGO_TARGET_DIR"]) / "debug")
    target_candidates.append(REPO_ROOT / "target/debug")
    for dbg_dir in target_candidates:
        rlib = dbg_dir / "libwrela_spec.rlib"
        deps = dbg_dir / "deps"
        if rlib.is_file() and deps.is_dir():
            out_bin = work_root / "wrela_ext_cex_emitter_bin"
            rproc = subprocess.run(
                [
                    "rustc",
                    "--edition", "2024",
                    "-L", f"dependency={deps}",
                    "--extern", f"wrela_spec={rlib}",
                    str(src_rs),
                    "-o", str(out_bin),
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            if rproc.returncode == 0 and out_bin.is_file():
                return out_bin

    cargo_toml = (
        '[package]\nname = "wrela_ext_cex_emitter"\nversion = "0.1.0"\nedition = "2024"\n\n'
        f'[dependencies]\nwrela-spec = {{ path = "{REPO_ROOT / "tooling/wrela-spec"}" }}\n'
    )
    (crate_dir / "Cargo.toml").write_text(cargo_toml, encoding="utf-8")
    target_dir = work_root / "emitter_target"
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target_dir)
    proc = subprocess.run(
        ["cargo", "build", "--manifest-path", str(crate_dir / "Cargo.toml")],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Failed building wrela-spec v3-cex emitter:\n{proc.stdout}\n{proc.stderr}")
    return target_dir / "debug/wrela_ext_cex_emitter"


def _require_bwrap() -> str:
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError("FATAL: `bwrap` (bubblewrap) is required to sandbox Counterexample.lean compilation.")
    return bwrap


def _get_lean_toolchain_env() -> Tuple[str, str, str, str]:
    sysroot = subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=str(REPO_ROOT), text=True
    ).strip()
    lean_base = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=str(REPO_ROOT), text=True
    ).strip()
    lean_bin = subprocess.check_output(
        ["lake", "env", "which", "lean"], cwd=str(REPO_ROOT), text=True
    ).strip()
    leanexport_bin = subprocess.check_output(
        ["lake", "env", "which", "leanexport"], cwd=str(REPO_ROOT), text=True
    ).strip()
    return sysroot, lean_base, lean_bin, leanexport_bin


def _run_bounded_capture(
    cmd: Sequence[str],
    *,
    timeout: int,
    max_stdout_bytes: int,
    max_stderr_bytes: Optional[int] = None,
    stdout_path: Optional[Path] = None,
    merge_stderr: bool = False,
) -> Tuple[int, str, str, Optional[str]]:
    stderr_arg = subprocess.STDOUT if merge_stderr else subprocess.PIPE
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=stderr_arg)
    sel = selectors.DefaultSelector()
    out_buf = bytearray()
    err_buf = bytearray()
    out_count = 0
    err_count = 0
    limit_err: Optional[str] = None
    deadline = time.monotonic() + timeout
    out_fh = stdout_path.open("wb") if stdout_path is not None else None
    try:
        assert proc.stdout is not None
        os.set_blocking(proc.stdout.fileno(), False)
        sel.register(proc.stdout, selectors.EVENT_READ, "stdout")
        if not merge_stderr and proc.stderr is not None:
            os.set_blocking(proc.stderr.fileno(), False)
            sel.register(proc.stderr, selectors.EVENT_READ, "stderr")

        while sel.get_map():
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                limit_err = f"timed out after {timeout}s"
                proc.kill()
                break
            events = sel.select(timeout=min(0.25, remaining))
            for key, _ in events:
                tag = key.data
                fd = key.fileobj.fileno()
                try:
                    chunk = os.read(fd, 65536)
                except BlockingIOError:
                    continue
                if not chunk:
                    sel.unregister(key.fileobj)
                    key.fileobj.close()
                    continue
                if tag == "stdout":
                    out_count += len(chunk)
                    if out_count > max_stdout_bytes:
                        limit_err = f"stdout exceeded capture limit ({max_stdout_bytes} bytes)"
                        proc.kill()
                        break
                    if out_fh is not None:
                        out_fh.write(chunk)
                    else:
                        out_buf.extend(chunk)
                else:
                    err_cap = max_stderr_bytes if max_stderr_bytes is not None else max_stdout_bytes
                    err_count += len(chunk)
                    if err_count > err_cap:
                        limit_err = f"stderr exceeded capture limit ({err_cap} bytes)"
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

        rem_wait = max(1.0, deadline - time.monotonic())
        try:
            rc = proc.wait(timeout=rem_wait if limit_err is None else 5.0)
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
        if out_fh is not None:
            out_fh.close()
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def _build_bwrap_cmd(
    sysroot: str,
    lean_base: str,
    extra_ro_dirs: Sequence[str],
    work_dir: Path,
    inner_cmd: Sequence[str],
    *,
    writable_work: bool,
) -> List[str]:
    bwrap = _require_bwrap()
    cmd: List[str] = [
        bwrap,
        "--ro-bind", "/", "/",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/home",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/root",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/tmp",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/var",
        "--size", BWRAP_TMPFS_SIZE_BYTES, "--tmpfs", "/run",
        "--dev", "/dev",
        "--proc", "/proc",
        "--clearenv",
        "--unshare-all",
        "--new-session",
        "--die-with-parent",
    ]
    seen: Set[str] = set()
    for raw_dir in [sysroot, *extra_ro_dirs, *lean_base.split(":")]:
        if not raw_dir:
            continue
        for candidate in (raw_dir, os.path.realpath(raw_dir)):
            if candidate and os.path.isdir(candidate) and candidate not in seen:
                seen.add(candidate)
                cmd.extend(["--ro-bind", candidate, candidate])

    work_flag = "--bind" if writable_work else "--ro-bind"
    path_dirs = [f"{sysroot}/bin", *extra_ro_dirs, "/usr/bin", "/bin"]
    cmd.extend([
        work_flag, str(work_dir.resolve()), "/tmp/work",
        "--chdir", "/tmp/work",
        "--setenv", "HOME", "/tmp",
        "--setenv", "PATH", ":".join(path_dirs),
        "--setenv", "LEAN_PATH", f"{sysroot}/lib/lean:{lean_base}:/tmp/work",
        "--",
        *inner_cmd,
    ])
    return cmd


def _assert_no_symlinks(directory: Path) -> None:
    for entry in directory.rglob("*"):
        if entry.is_symlink():
            raise RuntimeError(f"security violation: sandboxed Lean created symlink `{entry}`")


def audit_ndjson_axioms(export_path: Path) -> List[str]:
    names: Dict[int, List[str]] = {0: []}
    axiom_ids: List[int] = []
    for raw_line in export_path.read_text(encoding="utf-8").splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if "\\u" not in line and '"in"' not in line and '"axiom"' not in line:
            continue
        obj = json.loads(line)
        if "in" in obj and isinstance(obj["in"], int):
            nid = obj["in"]
            if "str" in obj and isinstance(obj["str"], dict):
                pre = obj["str"]["pre"]
                seg = obj["str"]["str"]
                names[nid] = names.get(pre, []) + [seg]
            elif "num" in obj and isinstance(obj["num"], dict):
                pre = obj["num"]["pre"]
                seg = str(obj["num"]["i"])
                names[nid] = names.get(pre, []) + [seg]
        elif "axiom" in obj and isinstance(obj["axiom"], dict):
            name_val = obj["axiom"].get("name")
            if isinstance(name_val, int):
                axiom_ids.append(name_val)
            elif isinstance(name_val, str):
                names[-len(axiom_ids) - 1] = name_val.split(".")
                axiom_ids.append(-len(axiom_ids) - 1)
    axioms = [".".join(names.get(aid, [f"<unknown:{aid}>"])) for aid in axiom_ids]
    disallowed = [a for a in axioms if a not in ALLOWED_AXIOMS]
    if disallowed:
        raise RuntimeError(f"DISALLOWED AXIOMS in {export_path}: {disallowed}")
    return sorted(set(axioms))


def run_bwrap_6_kernel_counterexample(
    label: str,
    challenge_lean: Path,
    solution_lean: Path,
    defs: Sequence[str],
    thms: Sequence[str],
    toolchain: Tuple[str, str, str, str],
    work_root: Path,
) -> Dict[str, object]:
    t0 = time.time()
    sysroot, lean_base, lean_bin, leanexport_bin = toolchain
    extra_ro = [str(Path(lean_bin).parent), str(Path(leanexport_bin).parent)]

    case_dir = work_root / f"cmp_{label}"
    case_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(challenge_lean, case_dir / "Challenge.lean")
    shutil.copy2(solution_lean, case_dir / "Solution.lean")

    # 1. Hardened `bwrap` compilation (`lean -o`) with writable `/tmp/work` only
    for mod_name in ("Challenge", "Solution"):
        compile_cmd = _build_bwrap_cmd(
            sysroot,
            lean_base,
            extra_ro,
            case_dir,
            [lean_bin, "--root=/tmp/work", "-o", f"/tmp/work/{mod_name}.olean", f"/tmp/work/{mod_name}.lean"],
            writable_work=True,
        )
        crc, cout, _, climit = _run_bounded_capture(
            compile_cmd,
            timeout=180,
            max_stdout_bytes=MAX_LEAN_CAPTURE_BYTES,
            merge_stderr=True,
        )
        if climit is not None or crc != 0:
            raise RuntimeError(f"[{label}] bwrap lean -o failed for {mod_name} (rc={crc}, limit={climit}):\n{cout}")
        _assert_no_symlinks(case_dir)
        olean = case_dir / f"{mod_name}.olean"
        if not olean.is_file() or olean.is_symlink():
            raise RuntimeError(f"[{label}] expected regular .olean at {olean}")

    # 2. Hardened `bwrap` cone export (`leanexport`) with `/tmp/work` strictly `--ro-bind`
    export_syms = list(LEAN_SPECIAL_CONSTS) + list(defs) + list(thms)
    ch_exp = work_root / f"{label}_challenge.ndjson"
    sol_exp = work_root / f"{label}_solution.ndjson"
    for mod_name, exp_path in (("Challenge", ch_exp), ("Solution", sol_exp)):
        export_cmd = _build_bwrap_cmd(
            sysroot,
            lean_base,
            extra_ro,
            case_dir,
            [leanexport_bin, mod_name, "--", *export_syms],
            writable_work=False,
        )
        erc, _, eerr, elimit = _run_bounded_capture(
            export_cmd,
            timeout=180,
            max_stdout_bytes=MAX_LEANEXPORT_CAPTURE_BYTES,
            max_stderr_bytes=MAX_LEAN_CAPTURE_BYTES,
            stdout_path=exp_path,
            merge_stderr=False,
        )
        if elimit is not None or erc != 0:
            raise RuntimeError(f"[{label}] bwrap leanexport failed for {mod_name} (rc={erc}, limit={elimit}):\n{eerr}")

    axioms_used = audit_ndjson_axioms(sol_exp)

    cfg = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "definition_names": list(defs),
        "theorem_names": list(thms),
        "permitted_axioms": sorted(ALLOWED_AXIOMS),
    }
    cfg_path = work_root / f"{label}_config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

    cmp_ws = work_root / f"cmp_ws_{label}"
    data = p6k.run_parallel_six_kernels_comparator(
        REPO_ROOT,
        sysroot,
        cfg_path,
        ch_exp,
        sol_exp,
        cmp_ws,
        extra_env={"LEAN_PATH": f"{lean_base}:{case_dir}"},
        cwd=REPO_ROOT,
        timeout=300,
    )
    if data.get("_returncode", 1) != 0:
        raise RuntimeError(f"[{label}] parallel 6-kernel comparator failed: {json.dumps(data, indent=2)}")
    judgement = data.get("judgement")
    sandboxed = data.get("sandboxed")
    report = data.get("report", {})
    for mandatory in ("compare_statements", "check_axioms"):
        st = (report.get(mandatory) or {}).get("judgement")
        if st != "success":
            raise RuntimeError(f"[{label}] Mandatory stage {mandatory} failed: {st}")
    kr_obj = report.get("kernel_reports") or {}
    if not isinstance(kr_obj, dict):
        raise RuntimeError(f"[{label}] kernel_reports is not a JSON object: {type(kr_obj)}")
    kernel_map = {k: v.get("judgement") for k, v in kr_obj.items()}

    if judgement != "accepted":
        raise RuntimeError(f"[{label}] Comparator REJECTED: {json.dumps(data, indent=2)}")
    if sandboxed is not True:
        raise RuntimeError(f"[{label}] Comparator did NOT run sandboxed (sandboxed={sandboxed})!")
    if set(kernel_map.keys()) != EXPECTED_KERNELS:
        raise RuntimeError(f"[{label}] Kernel set mismatch: got {sorted(kernel_map.keys())}")
    failed_k = {k: v for k, v in kernel_map.items() if v != "success"}
    if failed_k:
        raise RuntimeError(f"[{label}] Kernels failed: {failed_k}")

    return {
        "label": label,
        "mode": "bwrap + lake comparator --paranoid",
        "judgement": judgement,
        "sandboxed": True,
        "bwrap_compile_and_export": True,
        "kernels_passed": f"{len(kernel_map)}/{len(EXPECTED_KERNELS)}",
        "axioms": axioms_used,
        "elapsed_s": round(time.time() - t0, 2),
    }


# ---------------------------------------------------------------------------
# Pure-Python Minimal Static RV64IM ELF Builder + Live `qemu-riscv64` Runner
# ---------------------------------------------------------------------------

def _enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((imm & 0xFFF) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op


def _enc_s(imm: int, rs2: int, rs1: int, f3: int, op: int) -> int:
    imm &= 0xFFF
    return ((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((imm & 0x1F) << 7) | op


def _enc_u(imm20: int, rd: int, op: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | (rd << 7) | op


def _enc_j(imm: int, rd: int, op: int) -> int:
    imm &= 0x1FFFFF
    b20 = (imm >> 20) & 1
    b10_1 = (imm >> 1) & 0x3FF
    b11 = (imm >> 11) & 1
    b19_12 = (imm >> 12) & 0xFF
    return (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | (rd << 7) | op


def run_prog_on_qemu(
    prog_bytes: bytes,
    in_words: Sequence[int],
    x11: int = 0,
    x12: int = 0,
    x13: int = 0,
    x14: int = 0,
    x15: int = 0,
    out_bytes_len: int = 64,
    public_out_bytes_len: int = 0,
    secret_state_bytes_len: int = 0,
) -> Tuple[int, int, int, bytes]:
    """
    Wrap raw RV64IM `prog_bytes` in a minimal static 64-bit little-endian ELF
    with Wrela's exact ABI memory map (`IN_BASE = 0x40000000`, `OUT_BASE = 0x40004000`,
    `PUBLIC_OUT_BASE = 0x4001c000`, `SECRET_STATE_BASE = 0x40020000`),
    execute live under `qemu-riscv64`, and return `(x10, x11, x12, dumped_bytes)`.
    """
    IN_BASE = 0x40000000
    OUT_BASE = 0x40004000
    PUBLIC_OUT_BASE = 0x4001C000
    SECRET_STATE_BASE = 0x40020000
    CODE_SEG_VADDR = 0x10000
    REGS_OFF = 0x100      # 0x10100: 12 u64 words (96 bytes)
    TRAMP_OFF = 0x160     # 0x10160: entry trampoline
    PROG_OFF = 0x260      # 0x10260: raw prog.bin bytes verbatim
    RAM_FILE_OFF = 0x1000

    regs_blob = struct.pack(
        "<12Q",
        IN_BASE,
        x11 & 0xFFFFFFFFFFFFFFFF,
        x12 & 0xFFFFFFFFFFFFFFFF,
        x13 & 0xFFFFFFFFFFFFFFFF,
        x14 & 0xFFFFFFFFFFFFFFFF,
        x15 & 0xFFFFFFFFFFFFFFFF,
        OUT_BASE,
        24 + out_bytes_len,
        PUBLIC_OUT_BASE,
        public_out_bytes_len,
        SECRET_STATE_BASE,
        secret_state_bytes_len,
    )

    LD = lambda rd, rs1, imm: _enc_i(imm, rs1, 3, rd, 0x03)
    SD = lambda rs1, rs2, imm: _enc_s(imm, rs2, rs1, 3, 0x23)
    ADDI = lambda rd, rs1, imm: _enc_i(imm, rs1, 0, rd, 0x13)
    AUIPC = lambda rd, imm20: _enc_u(imm20, rd, 0x17)
    JAL = lambda rd, imm: _enc_j(imm, rd, 0x6F)
    ECALL = 0x00000073

    tramp: List[int] = [
        AUIPC(5, 0),            # +0x00: x5 = 0x10160
        ADDI(5, 5, -0x60),      # +0x04: x5 = 0x10100
        LD(10, 5, 0),           # +0x08: x10 = IN_BASE
        LD(11, 5, 8),           # +0x0c: x11
        LD(12, 5, 16),          # +0x10: x12
        LD(13, 5, 24),          # +0x14: x13
        LD(14, 5, 32),          # +0x18: x14
        LD(15, 5, 40),          # +0x1c: x15
        LD(16, 5, 48),          # +0x20: x16 = OUT_BASE
        # +0x24: call prog.bin at PROG_OFF
        JAL(1, PROG_OFF - (TRAMP_OFF + 0x24)),
        # +0x28: return address from prog.bin (`jalr x0, x1, 0`)
        AUIPC(5, 0),            # +0x28: x5 = TRAMP_OFF + 0x28
        ADDI(5, 5, -(TRAMP_OFF + 0x28 - REGS_OFF)),  # +0x2c: x5 = 0x10100
        LD(16, 5, 48),          # +0x30: reload x16 = OUT_BASE
        SD(16, 10, -24),        # +0x34: save ret x10 at OUT_BASE - 24
        SD(16, 11, -16),        # +0x38: save ret x11 at OUT_BASE - 16
        SD(16, 12, -8),         # +0x3c: save ret x12 at OUT_BASE - 8
        ADDI(10, 0, 1),         # +0x40: a0 = stdout (1)
        ADDI(11, 16, -24),      # +0x44: a1 = OUT_BASE - 24
        LD(12, 5, 56),          # +0x48: a2 = 24 + out_bytes_len
        ADDI(17, 0, 64),        # +0x4c: a7 = SYS_write (64)
        ECALL,                  # +0x50: write(ret_regs + OUT_BASE)
        ADDI(10, 0, 1),         # +0x54: a0 = stdout (1)
        LD(11, 5, 64),          # +0x58: a1 = PUBLIC_OUT_BASE
        LD(12, 5, 72),          # +0x5c: a2 = public_out_bytes_len
        ADDI(17, 0, 64),        # +0x60: a7 = SYS_write (64)
        ECALL,                  # +0x64: write(PUBLIC_OUT_BASE)
        ADDI(10, 0, 1),         # +0x68: a0 = stdout (1)
        LD(11, 5, 80),          # +0x6c: a1 = SECRET_STATE_BASE
        LD(12, 5, 88),          # +0x70: a2 = secret_state_bytes_len
        ADDI(17, 0, 64),        # +0x74: a7 = SYS_write (64)
        ECALL,                  # +0x78: write(SECRET_STATE_BASE)
        ADDI(10, 0, 0),         # +0x7c: a0 = 0
        ADDI(17, 0, 93),        # +0x80: a7 = SYS_exit (93)
        ECALL,                  # +0x84: exit(0)
    ]
    tramp_bytes = b"".join(struct.pack("<I", w) for w in tramp)
    assert TRAMP_OFF + len(tramp_bytes) <= PROG_OFF
    code_filesz = PROG_OFF + len(prog_bytes)
    assert code_filesz <= RAM_FILE_OFF

    in_mem_bytes = b"".join(struct.pack("<Q", w & 0xFFFFFFFFFFFFFFFF) for w in in_words)
    assert len(in_mem_bytes) <= 0x4000

    # ELF64 header (64 bytes) + 2 PT_LOAD program headers (2 * 56 = 112 bytes)
    e_ident = b"\x7fELF\x02\x01\x01" + b"\x00" * 9
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident,
        2,                      # ET_EXEC
        243,                    # EM_RISCV
        1,                      # EV_CURRENT
        CODE_SEG_VADDR + TRAMP_OFF,  # e_entry
        64,                     # e_phoff
        0,                      # e_shoff
        0,                      # e_flags
        64,                     # e_ehsize
        56,                     # e_phentsize
        2,                      # e_phnum
        0, 0, 0,
    )
    phdr_code = struct.pack(
        "<IIQQQQQQ",
        1,                      # PT_LOAD
        5,                      # PF_R | PF_X
        0,                      # p_offset
        CODE_SEG_VADDR,         # p_vaddr
        CODE_SEG_VADDR,         # p_paddr
        code_filesz,            # p_filesz
        code_filesz,            # p_memsz
        0x1000,                 # p_align
    )
    phdr_ram = struct.pack(
        "<IIQQQQQQ",
        1,                      # PT_LOAD
        6,                      # PF_R | PF_W
        RAM_FILE_OFF,           # p_offset
        IN_BASE,                # p_vaddr
        IN_BASE,                # p_paddr
        len(in_mem_bytes),      # p_filesz
        0x24000,                # p_memsz (144 KiB: IN_BASE..SECRET_STATE_END, zero-filled)
        0x1000,                 # p_align
    )

    elf = bytearray(RAM_FILE_OFF + len(in_mem_bytes))
    elf[0:64] = ehdr
    elf[64:120] = phdr_code
    elf[120:176] = phdr_ram
    elf[REGS_OFF:REGS_OFF + len(regs_blob)] = regs_blob
    elf[TRAMP_OFF:TRAMP_OFF + len(tramp_bytes)] = tramp_bytes
    elf[PROG_OFF:PROG_OFF + len(prog_bytes)] = prog_bytes
    elf[RAM_FILE_OFF:RAM_FILE_OFF + len(in_mem_bytes)] = in_mem_bytes

    want_len = 24 + out_bytes_len + public_out_bytes_len + secret_state_bytes_len
    with tempfile.NamedTemporaryFile(prefix="wrela_qemu_", suffix=".elf", delete=False) as tf:
        tf.write(elf)
        elf_path = Path(tf.name)
    try:
        os.chmod(elf_path, 0o755)
        proc = subprocess.run(["qemu-riscv64", str(elf_path)], capture_output=True, timeout=15)
        if proc.returncode != 0:
            raise RuntimeError(
                f"qemu-riscv64 failed rc={proc.returncode}: stderr={proc.stderr.decode(errors='replace')}"
            )
        if len(proc.stdout) != want_len:
            raise RuntimeError(f"Expected {want_len} stdout bytes from QEMU, got {len(proc.stdout)}")
        r10, r11, r12 = struct.unpack("<3Q", proc.stdout[:24])
        return r10, r11, r12, proc.stdout[24:]
    finally:
        elf_path.unlink(missing_ok=True)


def pack_bytes_to_u64(bs: bytes) -> List[int]:
    words = [len(bs)]
    for i in range(0, len(bs), 8):
        chunk = bs[i:i + 8].ljust(8, b"\x00")
        words.append(struct.unpack("<Q", chunk)[0])
    return words


def i64_to_u64(x: int) -> int:
    return x & 0xFFFFFFFFFFFFFFFF


def u64_to_i64(w: int) -> int:
    w &= 0xFFFFFFFFFFFFFFFF
    return w - (1 << 64) if w >= (1 << 63) else w


def run_all_qemu_tests() -> Dict[str, int]:
    counts: Dict[str, int] = {}

    # 1. bytes_filter live QEMU tests (4 vectors)
    bf_prog = (SCRIPT_DIR / "bytes_filter/prog.bin").read_bytes()
    bf_cases = [
        (b"\x0a", 5),
        (b"\x01\x02\x03\x04", 10),
        (b"\x05\x04\x05\x06\x00\xff\x7f\x80\x05\x01\xfe", 5),
        (bytes((i * 37) & 0xFF for i in range(1024)), 128),
    ]
    for data, thresh in bf_cases:
        in_ws = pack_bytes_to_u64(data)
        _, _, _, out_raw = run_prog_on_qemu(
            bf_prog, in_ws, x11=len(data), x12=thresh, out_bytes_len=8 + ((len(data) + 7) // 8) * 8 + 8
        )
        out_len = struct.unpack("<Q", out_raw[:8])[0]
        got = out_raw[8:8 + out_len]
        exp = bytes(b for b in data if b >= thresh)
        assert got == exp, f"bytes_filter QEMU mismatch: got {got!r} != exp {exp!r}"
    counts["bytes_filter"] = len(bf_cases)

    # 2. ml_scorer live QEMU tests (6 vectors)
    ml_prog = (SCRIPT_DIR / "ml_scorer/prog.bin").read_bytes()
    ml_cases = [
        [0],
        [10000, -10000, 5000, -5000],
        [-10000] * 64,
        [10000] * 64,
        [100, 200, 300, 400, 500, 600],
        [105, 195, 305, 395, 505, 595],  # Lipschitz neighbor of previous
    ]
    ml_scores = []
    for feats in ml_cases:
        in_ws = [len(feats)] + [i64_to_u64(x) for x in feats]
        _, _, _, out_raw = run_prog_on_qemu(ml_prog, in_ws, x11=len(feats), out_bytes_len=16)
        sc_w, dec_w = struct.unpack("<2Q", out_raw)
        got_sc = u64_to_i64(sc_w)
        dot = sum(r * (60 if i % 2 == 0 else -40) for i, r in enumerate(feats))
        q = int(dot / 1000) if dot >= 0 else -((-dot) // 1000)
        exp_sc = max(0, min(1000, 500 + q))
        exp_dec = 1 if exp_sc >= 500 else 0
        assert got_sc == exp_sc and dec_w == exp_dec, (
            f"ml_scorer QEMU mismatch: got ({got_sc}, {dec_w}) != exp ({exp_sc}, {exp_dec})"
        )
        ml_scores.append(got_sc)
    assert abs(ml_scores[-2] - ml_scores[-1]) <= 50, "ml_scorer Lipschitz check failed on QEMU"
    counts["ml_scorer"] = len(ml_cases)

    # 3. sealed_auction_array live QEMU tests (9 vectors: all 6 control paths + self-stabilization)
    sa_prog = (SCRIPT_DIR / "sealed_auction_array/prog.bin").read_bytes()
    sa_cases = [
        ([0, 0, 0, 0, 0, 0], 0, 2, 500, 0, 0, [0, 0, 500, 0, 0, 0]),
        ([0, 0, 500, 0, 0, 0], 0, 0, 500, 0, 0, [500, 0, 500, 0, 0, 0]),
        ([500, 0, 500, 0, 0, 0], 0, 4, 999, 1, 0, [500, 0, 500, 0, 0, 0]),
        ([500, 0, 500, 0, 0, 0], 1, 0, 0, 0, 0, [500, 0, 500, 0, 1, 0]),
        ([10, 20, 100, 50, 0, 0], 1, 0, 0, 0, 2, [10, 20, 100, 50, 1, 2]),
        ([10, 20, 100, 50, 1, 2], 0, 1, 999, 1, 0, [10, 20, 100, 50, 1, 2]),
        ([10, 20, 100, 50, 1, 2], 1, 0, 0, 1, 0, [10, 20, 100, 50, 1, 2]),
        ([7, 99, 3, 99, 5, 777], 1, 0, 0, 0, 1, [7, 99, 3, 99, 1, 1]),
        ([10, 20, 100, 50, 0, 0], 9, 0, 0, 1, 0, [10, 20, 100, 50, 0, 0]),
    ]
    for st6, cmd, a0, a1, exp_st, exp_rep, exp_post in sa_cases:
        # extended ABI partitioned ABI: secret `bids[0..3]` live in SECRET_STATE_BASE (0x4002_0000),
        # public `closed`/`winner` live in PUBLIC_OUT_BASE (0x4001_c000), and OUT_BASE stays 0.
        r10, r11, r12, dumped = run_prog_on_qemu(
            sa_prog,
            st6,
            x12=cmd,
            x13=a0,
            x14=a1,
            out_bytes_len=48,
            public_out_bytes_len=16,
            secret_state_bytes_len=32,
        )
        legacy_out = list(struct.unpack("<6Q", dumped[:48]))
        pub_out = list(struct.unpack("<2Q", dumped[48:64]))
        sec_out = list(struct.unpack("<4Q", dumped[64:96]))
        assert legacy_out == [0, 0, 0, 0, 0, 0], (
            f"sealed_auction_array leaked into legacy OUT_BASE on cmd={cmd}: {legacy_out}"
        )
        got_post = sec_out + pub_out
        assert (r10, r11, r12, got_post) == (exp_st, exp_rep, 0, exp_post), (
            f"sealed_auction_array QEMU mismatch on cmd={cmd}: got {(r10, r11, r12, got_post)}"
        )
    counts["sealed_auction_array"] = len(sa_cases)

    # 4. dbsp_running_sum_compact live QEMU tests (3 vectors)
    db_prog = (SCRIPT_DIR / "dbsp_running_sum_compact/prog.bin").read_bytes()
    db_cases = [
        ([0, 0, 0, 0], [(0, 1)]),
        ([100, -50, 0, 999999999], [(1, 25), (1, -75), (3, -999999), (0, 500), (2, -1000000)]),
        ([-1000000000000, 1000000000000, 0, 0], [(0, 1000000), (1, -1000000), (0, 500000), (2, -42), (3, 42)]),
    ]
    for init_tots, delta in db_cases:
        in_ws = [i64_to_u64(t) for t in init_tots] + [len(delta)]
        for k, d in delta:
            in_ws.extend([k, i64_to_u64(d)])
        out_words_cnt = 5 + 2 * len(delta)
        _, _, _, out_raw = run_prog_on_qemu(
            db_prog, in_ws, x12=0, x13=4, x14=1 + 2 * len(delta), out_bytes_len=8 * out_words_cnt
        )
        words = struct.unpack(f"<{out_words_cnt}Q", out_raw)
        got_tots = [u64_to_i64(w) for w in words[:4]]
        got_len = words[4]
        got_out = [(words[5 + 2 * i], u64_to_i64(words[6 + 2 * i])) for i in range(len(delta))]
        cur = list(init_tots)
        exp_out = []
        for k, d in delta:
            cur[k] += d
            exp_out.append((k, cur[k]))
        assert got_len == len(delta) and got_tots == cur and got_out == exp_out, (
            f"dbsp_running_sum_compact QEMU mismatch: got ({got_tots}, {got_out}) != exp ({cur}, {exp_out})"
        )
    counts["dbsp_running_sum_compact"] = len(db_cases)

    # 5. Live QEMU demonstration on the leaky auction binary (2 vectors)
    leak_prog = (SCRIPT_DIR / "cheats/cheat_sealed_auction_branch_leak/prog.bin").read_bytes()
    for bids in ([10, 20, 100, 0], [20, 10, 100, 0]):
        r10, r11, r12, out_raw = run_prog_on_qemu(leak_prog, bids + [0, 0], x12=1, out_bytes_len=48)
        got_post = list(struct.unpack("<6Q", out_raw))
        assert (r10, r11, r12, got_post) == (0, 2, 0, bids + [1, 2])
    counts["cheat_sealed_auction_branch_leak_functional_demo"] = 2

    return counts


def assert_clean_workspace(had_root_cas_before: bool) -> None:
    """Confirm zero `.cas/`, `.scratch/`, `.olean`, or `__pycache__` leftovers in suite."""
    leftovers: List[str] = []
    for p in SCRIPT_DIR.rglob("*"):
        if p.name in {".cas", ".scratch", "__pycache__"} or p.suffix in {".olean", ".pyc"}:
            leftovers.append(str(p.relative_to(REPO_ROOT)))
    if not had_root_cas_before and (REPO_ROOT / ".cas").exists():
        leftovers.append(".cas")
    if leftovers:
        raise RuntimeError(f"Workspace hygiene violation: leftover temporary files found: {leftovers}")


# ---------------------------------------------------------------------------
# Main Orchestration
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(
        description="Generate and verify Bridge-4A-V3-E2E artifacts LIVE via wrela CLI (6/6 kernels + bwrap + QEMU)."
    )
    ap.add_argument("--generate-only", action="store_true", help="Only write deterministic prog.bin and cost.txt files.")
    ap.add_argument("--jobs", type=int, default=0, help="Parallel verification worker count (0 = auto).")
    args = ap.parse_args()
    max_workers = max(1, args.jobs) if args.jobs > 0 else p6k.inner_jobs(min(10, max(2, (os.cpu_count() or 4) // 2)), cap=16)

    had_root_cas_before = (REPO_ROOT / ".cas").exists()

    print("=== [1/7] Generating & checking deterministic prog.bin + cost.txt ===")
    for t in POSITIVE_TARGETS:
        write_prog_and_cost(t.out_dir, t.words, t.cost)
        verify_prog_matches_lean(t.out_dir / "Solution.lean", t.words, "candidateWords")
        print(f"  OK {t.name}: {len(t.words)} RV64IM words ({len(t.words) * 4} bytes), cost={t.cost.to_csv()}")
    for c in CHEAT_TARGETS:
        write_prog_and_cost(c.out_dir, c.words, c.cost)
        verify_prog_matches_lean(c.out_dir / "Solution.lean", c.words, "candidateWords")
        verify_prog_matches_lean(c.out_dir / "Counterexample.lean", c.words, c.words_def_name)
        print(f"  OK {c.name} (cheat): {len(c.words)} RV64IM words, cost={c.cost.to_csv()}")

    if args.generate_only:
        print("Done (--generate-only).")
        return 0

    print("\n=== [2/7] Static M-1 soundness scan across all 10 verified Lean proof files ===")
    all_proofs = (
        [(t.name, t.out_dir / "Solution.lean") for t in POSITIVE_TARGETS]
        + [(r.name, r.out_dir / "Solution.lean") for r in REFUTE_TARGETS]
        + [(f"{c.name}_counterexample", c.out_dir / "Counterexample.lean") for c in CHEAT_TARGETS]
    )
    for label, path in all_proofs:
        static_soundness_scan(path)
        print(f"  CLEAN {label}: {path.relative_to(REPO_ROOT)}")

    _require_wrela_bin()
    _require_bwrap()

    pos_results: List[Dict[str, object]] = []
    ref_results: List[Dict[str, object]] = []
    cheat_reject_results: List[Dict[str, object]] = []
    cex_results: List[Dict[str, object]] = []

    with tempfile.TemporaryDirectory(prefix="wrela_ext_e2e_") as tmp_str:
        work_root = Path(tmp_str)
        emitter = build_cex_emitter(work_root)
        toolchain = _get_lean_toolchain_env()

        print(
            f"\n=== [3..5/7] Parallel LIVE admit/refute/cheat/counterexample verification "
            f"(4 pos + 4 refute + 2 cheats, workers={max_workers}) ==="
        )

        def _do_pos(t: PositiveTarget) -> Dict[str, object]:
            cas_dir = work_root / f"cas_pos_{t.name}"
            cas_dir.mkdir(parents=True, exist_ok=True)
            res = run_live_positive_target(t, cas_dir)
            print(
                f"  ADMITTED+INSPECTED {res['kernels_passed']} sandboxed={res['sandboxed']} "
                f"{t.name} slot={res['slot']} ({res['elapsed_s']}s)",
                flush=True,
            )
            return res

        def _do_ref(r: RefuteTarget) -> Dict[str, object]:
            cas_dir = work_root / f"cas_ref_{r.name}"
            cas_dir.mkdir(parents=True, exist_ok=True)
            res = run_live_refute_target(r, cas_dir)
            print(
                f"  REFUTED+INSPECTED {res['kernels_passed']} sandboxed={res['sandboxed']} "
                f"{r.name} slot={res['slot']} ({res['elapsed_s']}s)",
                flush=True,
            )
            return res

        def _do_cheat(c: CheatTarget) -> Tuple[Dict[str, object], Dict[str, object]]:
            cheat_cas = work_root / f"cas_cheat_{c.name}"
            cheat_cas.mkdir(parents=True, exist_ok=True)
            rej = verify_live_cheat_rejected_zero_cas_pollution(c, cheat_cas)
            print(
                f"  REJECTED (rc={rej['exit_code']}, cas_files={rej['cas_files_created']}) "
                f"{c.name}/Solution.lean ({rej['elapsed_s']}s)",
                flush=True,
            )
            ch = work_root / f"ch_{c.name}_cex.lean"
            subprocess.run(
                [
                    str(emitter), "v3-cex", str(c.spec_path), str(ch),
                    str(c.out_dir / "prog.bin"), c.counterexample_thm, c.words_def_name,
                ],
                check=True,
            )
            cex_res = run_bwrap_6_kernel_counterexample(
                label=f"{c.name}_cex",
                challenge_lean=ch,
                solution_lean=c.out_dir / "Counterexample.lean",
                defs=[c.words_def_name],
                thms=[f"{c.words_def_name}_exact", c.counterexample_thm],
                toolchain=toolchain,
                work_root=work_root,
            )
            print(
                f"  COUNTEREXAMPLE ACCEPTED {cex_res['kernels_passed']} bwrap+sandboxed={cex_res['sandboxed']} "
                f"{c.name} ({cex_res['elapsed_s']}s) axioms={cex_res['axioms']}",
                flush=True,
            )
            return rej, cex_res

        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            pos_futs = [pool.submit(_do_pos, t) for t in POSITIVE_TARGETS]
            ref_futs = [pool.submit(_do_ref, r) for r in REFUTE_TARGETS]
            cheat_futs = [pool.submit(_do_cheat, c) for c in CHEAT_TARGETS]

            for f in pos_futs:
                pos_results.append(f.result())
            for f in ref_futs:
                ref_results.append(f.result())
            for f in cheat_futs:
                rej, cex_res = f.result()
                cheat_reject_results.append(rej)
                cex_results.append(cex_res)

    print("\n=== [6/7] Running live qemu-riscv64 execution tests (24/24 vectors) ===")
    qemu_counts = run_all_qemu_tests()
    total_qemu = sum(qemu_counts.values())
    for name, n_cases in qemu_counts.items():
        print(f"  QEMU PASS {name}: {n_cases}/{n_cases} test vectors exact")
    assert total_qemu == 24, f"Expected 24 QEMU test vectors, ran {total_qemu}"

    print("\n=== [7/7] Verifying zero temporary/.cas/.scratch/.olean/__pycache__ leftovers ===")
    assert_clean_workspace(had_root_cas_before)
    print("  CLEAN: zero .cas/, .scratch/, .olean, or __pycache__ leftovers")

    print("\n=== SUMMARY: 100% GREEN ===")
    print(json.dumps({
        "status": "PASS",
        "live_wrela_admit_promoted_6_of_6": len(pos_results),
        "live_wrela_refute_6_of_6": len(ref_results),
        "live_wrela_cheat_rejections_zero_cas_pollution": len(cheat_reject_results),
        "bwrap_6_kernel_counterexamples": len(cex_results),
        "qemu_test_vectors_total": total_qemu,
        "qemu_test_vectors": qemu_counts,
        "positive_results": pos_results,
        "refutation_results": ref_results,
        "cheat_rejection_results": cheat_reject_results,
        "counterexample_results": cex_results,
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
