#!/usr/bin/env python3
"""
Bridge-4A-V3-E2E: Self-contained deterministic generator & 6-kernel + live-QEMU
verification harness for v3 `.wrela` RV64IM binaries, refutations, and cheats.

Pure Python stdlib only (zero external dependencies).
Scope: strictly operates on `cas_seed/v3_e2e_proofs/v3/**` and temporary dirs.

Verifies:
  1. Deterministic `prog.bin` + `cost.txt` generation and byte-for-byte sync
     against every `Solution.lean` / `Counterexample.lean`.
  2. Strict static soundness scan across ALL 10 verified Lean proof files
     (zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `Float`,
     `unsafe`, `partial`, `opaque`, `@[implemented_by`, `@[extern`, `@[csimp`).
  3. Exact `Challenge.lean` / `RefuteChallenge.lean` emission via `crates/wrela-spec`
     (`emit_v3_challenge_lean`, `emit_v3_refute_challenge_lean`, `emit_wrela_spec_lean`).
  4. Full 6/6 paranoid Lean kernel verification (`lake comparator --paranoid --json`,
     `sandboxed: true`, all 6 kernels `success`, strict `{propext, Quot.sound, Classical.choice}`
     NDJSON axiom audit) across ALL 10 proofs:
       - 4 positive RV64IM proofs: `bytes_filter`, `ml_scorer`,
         `sealed_auction_array`, `dbsp_running_sum_compact`
       - 4 refutation proofs: `refute_impossible_spec`, `refute_garden_of_eden`,
         `refute_impossible_bytes`, `refute_sealed_auction_map`
       - 2 adversarial cheat disproofs (`¬ TotalCorrectV3Spec`):
         `cheat_bytes_filter_stub`, `cheat_sealed_auction_branch_leak`
  5. Adversarial cheat rejection: both cheat `Solution.lean` attempts are
     verified REJECTED by Lean.
  6. Live `qemu-riscv64` execution of ALL 4 positive RV64IM `prog.bin` binaries
     across comprehensive test vectors (plus live QEMU execution of the leaky
     auction binary demonstrating single-run functional parity vs Lean `DeclassifyingNI`
     side-channel rejection).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]

# Exact 29 Lean special constants from `crates/wrela-spec/src/lean_emit.rs:44-74`.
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

FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"(?m)^\s*(?:private\s+)?axiom\b"), "axiom"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"\bbv_decide\b"), "bv_decide"),
    (re.compile(r"\bFloat\b"), "Float"),
    (re.compile(r"(?m)^\s*(?:private\s+)?unsafe\b"), "unsafe"),
    (re.compile(r"(?m)^\s*(?:private\s+)?partial\b"), "partial"),
    (re.compile(r"(?m)^\s*(?:private\s+)?opaque\b"), "opaque"),
    (re.compile(r"@\[[^\]]*implemented_by"), "@[implemented_by]"),
    (re.compile(r"@\[[^\]]*extern"), "@[extern]"),
    (re.compile(r"@\[[^\]]*csimp"), "@[csimp]"),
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
    0x00053383, 0x00853e03, 0x01053e83, 0x01853f03, 0x02053283, 0x02853303,
    0x00060863, 0x00100a13, 0x09460e63, 0x1300006f,
    0x12029663, 0x00400a13, 0x1346f263,
    0x0006cf93, 0x001fbf93, 0x41f00fb3, 0x00774ab3, 0x01fafab3, 0x0153c3b3,
    0x0016cf93, 0x001fbf93, 0x41f00fb3, 0x01c74ab3, 0x01fafab3, 0x015e4e33,
    0x0026cf93, 0x001fbf93, 0x41f00fb3, 0x01d74ab3, 0x01fafab3, 0x015eceb3,
    0x0036cf93, 0x001fbf93, 0x41f00fb3, 0x01e74ab3, 0x01fafab3, 0x015f4f33,
    0x00783023, 0x01c83423, 0x01d83823, 0x01e83c23, 0x02083023, 0x02083423,
    0x00000513, 0x00000593, 0x00000613, 0x00008067,
    0x09428c63, 0x00038a13, 0x00000a93,
    0x01ca3fb3, 0x41f00fb3, 0x01ca4b33, 0x01fb7b33, 0x016a4a33, 0x001acb93, 0x01fbfbb3, 0x017acab3,
    0x01da3fb3, 0x41f00fb3, 0x01da4b33, 0x01fb7b33, 0x016a4a33, 0x002acb93, 0x01fbfbb3, 0x017acab3,
    0x01ea3fb3, 0x41f00fb3, 0x01ea4b33, 0x01fb7b33, 0x016a4a33, 0x003acb93, 0x01fbfbb3, 0x017acab3,
    0x00100c13,
    0x00783023, 0x01c83423, 0x01d83823, 0x01e83c23, 0x03883023, 0x03583423,
    0x00000513, 0x000a8593, 0x00000613, 0x00008067,
    0x00783023, 0x01c83423, 0x01d83823, 0x01e83c23, 0x02583023, 0x02683423,
    0x00100513, 0x00000593, 0x00000613, 0x00008067,
)
SEALED_AUCTION_ARRAY_COST = CostBound(
    alu=AxisBound(0, 1, 0, 0, 31),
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
        spec_path=REPO_ROOT / "specs/v3/bytes_filter.wrela",
        out_dir=SCRIPT_DIR / "bytes_filter",
        words=BYTES_FILTER_WORDS,
        cost=BYTES_FILTER_COST,
    ),
    PositiveTarget(
        name="ml_scorer",
        spec_path=REPO_ROOT / "specs/v3/ml_scorer.wrela",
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
        spec_path=REPO_ROOT / "cas_seed/cheats/v3/impossible_spec.wrela",
        out_dir=SCRIPT_DIR / "refute_impossible_spec",
        kind="v2",
    ),
    RefuteTarget(
        name="refute_garden_of_eden",
        spec_path=REPO_ROOT / "cas_seed/cheats/v3/garden_of_eden.wrela",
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
        spec_path=REPO_ROOT / "specs/v3/sealed_auction.wrela",
        out_dir=SCRIPT_DIR / "refute_sealed_auction_map",
        kind="v3",
    ),
]

CHEAT_TARGETS: List[CheatTarget] = [
    CheatTarget(
        name="cheat_bytes_filter_stub",
        spec_path=REPO_ROOT / "specs/v3/bytes_filter.wrela",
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


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments.
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def static_soundness_scan(lean_path: Path) -> None:
    raw = lean_path.read_text(encoding="utf-8")
    code = strip_lean_comments(raw)
    for pat, label in FORBIDDEN_PATTERNS:
        if pat.search(code):
            raise RuntimeError(f"SOUNDNESS VIOLATION in {lean_path}: forbidden token `{label}` found!")
    for m in re.finditer(r"(?m)^\s*import\s+([^\s]+)", code):
        mod = m.group(1)
        if not mod.startswith("Wrela.Constitution."):
            raise RuntimeError(f"SOUNDNESS VIOLATION in {lean_path}: disallowed import `{mod}`")


# ---------------------------------------------------------------------------
# Exact `crates/wrela-spec` Challenge Emitter (built in tempdir, zero repo dirt)
# ---------------------------------------------------------------------------

EMITTER_MAIN_RS = r'''
use std::env;
use std::fs;
use wrela_spec::{
    AxisBound, CostBound, check_source, emit_v3_challenge_lean, emit_v3_refute_challenge_lean,
    emit_v3_spec_lean, emit_wrela_spec_lean,
};

fn parse_cost_csv(csv: &str) -> CostBound {
    let vals: Vec<u64> = csv
        .trim()
        .split(',')
        .map(|s| s.trim().parse::<u64>().expect("valid u64 in cost.txt"))
        .collect();
    assert_eq!(vals.len(), 20, "cost.txt must have 20 comma-separated fields");
    let mk = |off: usize| AxisBound {
        lin_num: vals[off],
        lin_den: vals[off + 1],
        log_mul: vals[off + 2],
        quad_mul: vals[off + 3],
        const_val: vals[off + 4],
    };
    CostBound {
        alu: mk(0),
        mem: mk(5),
        branch: mk(10),
        mul_div: mk(15),
    }
}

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
    if args.len() < 4 {
        eprintln!("usage: emitter <v3-pos|v3-refute|v2-refute|v3-cex> <spec.wrela> <out.lean> [prog.bin cost.txt [thm_name words_def]]");
        std::process::exit(2);
    }
    let mode = &args[1];
    let spec_path = &args[2];
    let out_path = &args[3];
    let src = fs::read_to_string(spec_path).expect("read spec");
    let checked = check_source(&src, b"").expect("check_source");

    let lean_out = match mode.as_str() {
        "v3-pos" => {
            let words = parse_prog_bin(&args[4]);
            let cost_csv = fs::read_to_string(&args[5]).expect("read cost.txt");
            let cost = parse_cost_csv(&cost_csv);
            let spec_v3 = checked.lowered_v3.as_ref().expect("v3 spec");
            let deploy_v3 = checked.deploy_budget_v3.as_ref().expect("v3 deploy");
            emit_v3_challenge_lean(spec_v3, deploy_v3, &words, &cost).expect("emit_v3_challenge_lean")
        }
        "v3-refute" => {
            let spec_v3 = checked.lowered_v3.as_ref().expect("v3 spec");
            emit_v3_refute_challenge_lean(spec_v3)
        }
        "v2-refute" => {
            let spec_v2 = emit_wrela_spec_lean(&checked.lowered);
            format!(
                "import Wrela.Constitution.Lift\n\ntheorem spec_impossible :\n    Wrela.Constitution.Lift.SpecImpossible {spec_v2} := sorry\n"
            )
        }
        "v3-cex" => {
            let words = parse_prog_bin(&args[4]);
            let thm_name = &args[5];
            let words_def = &args[6];
            let spec_v3 = checked.lowered_v3.as_ref().expect("v3 spec");
            let spec_term = emit_v3_spec_lean(spec_v3);
            let words_lit: Vec<String> = words.iter().map(|w| format!("0x{w:08x}#32")).collect();
            format!(
                "import Wrela.Constitution.V3Semantics\n\n\
                 def {words_def} : List (BitVec 32) := sorry\n\n\
                 theorem {words_def}_exact : {words_def} = [{}] := sorry\n\n\
                 theorem {thm_name} :\n    ∀ cb : Wrela.Constitution.CostBound,\n      ¬ Wrela.Constitution.V3Semantics.TotalCorrectV3Spec ({spec_term}) {words_def} cb := sorry\n",
                words_lit.join(", ")
            )
        }
        other => panic!("unknown mode {other}"),
    };
    fs::write(out_path, lean_out).expect("write Challenge.lean");
}
'''


def build_spec_emitter(work_root: Path) -> Path:
    crate_dir = work_root / "wrela_v3_e2e_emitter"
    (crate_dir / "src").mkdir(parents=True, exist_ok=True)
    cargo_toml = (
        '[package]\nname = "wrela_v3_e2e_emitter"\nversion = "0.1.0"\nedition = "2024"\n\n'
        f'[dependencies]\nwrela-spec = {{ path = "{REPO_ROOT / "crates/wrela-spec"}" }}\n'
    )
    (crate_dir / "Cargo.toml").write_text(cargo_toml, encoding="utf-8")
    (crate_dir / "src/main.rs").write_text(EMITTER_MAIN_RS, encoding="utf-8")
    target_dir = Path("/tmp/wrela_v3_e2e_emitter_target")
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
        raise RuntimeError(f"Failed building wrela-spec emitter:\n{proc.stdout}\n{proc.stderr}")
    return target_dir / "debug/wrela_v3_e2e_emitter"


# ---------------------------------------------------------------------------
# 6/6 Paranoid Lean Kernel Verification (`lake comparator --paranoid`)
# ---------------------------------------------------------------------------

def get_lean_base_path() -> str:
    proc = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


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


def run_6_kernel_comparator(
    label: str,
    challenge_lean: Path,
    solution_lean: Path,
    defs: Sequence[str],
    thms: Sequence[str],
    lean_base: str,
    work_root: Path,
) -> Dict[str, object]:
    t0 = time.time()
    case_dir = work_root / f"cmp_{label}"
    case_dir.mkdir(parents=True, exist_ok=True)
    ch_src = case_dir / "Challenge.lean"
    sol_src = case_dir / "Solution.lean"
    shutil.copy2(challenge_lean, ch_src)
    shutil.copy2(solution_lean, sol_src)

    env = os.environ.copy()
    env["LEAN_PATH"] = f"{lean_base}:{case_dir}"

    for mod_name, src_path in [("Challenge", ch_src), ("Solution", sol_src)]:
        olean_path = case_dir / f"{mod_name}.olean"
        p = subprocess.run(
            ["lake", "env", "lean", f"--root={case_dir}", "-o", str(olean_path), str(src_path)],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
        )
        if p.returncode != 0:
            raise RuntimeError(f"[{label}] lean compile failed for {mod_name}:\n{p.stdout}\n{p.stderr}")

    export_syms = list(LEAN_SPECIAL_CONSTS) + list(defs) + list(thms)
    ch_exp = case_dir / "challenge.ndjson"
    sol_exp = case_dir / "solution.ndjson"
    for mod_name, exp_path in [("Challenge", ch_exp), ("Solution", sol_exp)]:
        p = subprocess.run(
            ["lake", "env", "leanexport", mod_name, "--"] + export_syms,
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
        )
        if p.returncode != 0:
            raise RuntimeError(f"[{label}] leanexport failed for {mod_name}:\n{p.stdout}\n{p.stderr}")
        exp_path.write_text(p.stdout, encoding="utf-8")

    axioms_used = audit_ndjson_axioms(sol_exp)

    cfg = {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "definition_names": list(defs),
        "theorem_names": list(thms),
        "permitted_axioms": sorted(ALLOWED_AXIOMS),
    }
    cfg_path = case_dir / "config.json"
    cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

    p = subprocess.run(
        [
            "lake", "comparator", "--paranoid", "--json",
            "--config", str(cfg_path),
            "--challenge-from-export", str(ch_exp),
            "--solution-from-export", str(sol_exp),
        ],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    if p.returncode != 0:
        raise RuntimeError(f"[{label}] lake comparator failed (rc={p.returncode}):\n{p.stdout}\n{p.stderr}")

    # Comparator may print non-JSON progress lines before/after the final JSON object.
    json_blob = p.stdout.strip()
    if not json_blob.startswith("{"):
        idx = json_blob.find("{")
        if idx < 0:
            raise RuntimeError(f"[{label}] No JSON in comparator output:\n{p.stdout}\n{p.stderr}")
        json_blob = json_blob[idx:]
    data = json.loads(json_blob)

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

    elapsed = time.time() - t0
    return {
        "label": label,
        "judgement": judgement,
        "sandboxed": sandboxed,
        "kernels_passed": f"{len(kernel_map)}/{len(EXPECTED_KERNELS)}",
        "axioms": axioms_used,
        "elapsed_s": round(elapsed, 2),
    }


def verify_cheat_rejected(label: str, solution_lean: Path, lean_base: str) -> None:
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_base
    p = subprocess.run(
        ["lake", "env", "lean", str(solution_lean)],
        cwd=str(REPO_ROOT),
        env=env,
        capture_output=True,
        text=True,
    )
    if p.returncode == 0:
        raise RuntimeError(f"[{label}] ADVERSARIAL CHEAT UNEXPECTEDLY COMPILED!")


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
) -> Tuple[int, int, int, bytes]:
    """
    Wrap raw RV64IM `prog_bytes` in a minimal static 64-bit little-endian ELF
    with Wrela's exact ABI memory map (`IN_BASE = 0x40000000`, `OUT_BASE = 0x40004000`),
    execute live under `qemu-riscv64`, and return `(x10, x11, x12, out_mem_bytes)`.
    """
    IN_BASE = 0x40000000
    OUT_BASE = 0x40004000
    CODE_SEG_VADDR = 0x10000
    REGS_OFF = 0x100      # 0x10100: 8 u64 words (64 bytes)
    TRAMP_OFF = 0x140     # 0x10140: entry trampoline
    PROG_OFF = 0x200      # 0x10200: raw prog.bin bytes verbatim
    RAM_FILE_OFF = 0x1000

    regs_blob = struct.pack(
        "<8Q",
        IN_BASE,
        x11 & 0xFFFFFFFFFFFFFFFF,
        x12 & 0xFFFFFFFFFFFFFFFF,
        x13 & 0xFFFFFFFFFFFFFFFF,
        x14 & 0xFFFFFFFFFFFFFFFF,
        x15 & 0xFFFFFFFFFFFFFFFF,
        OUT_BASE,
        24 + out_bytes_len,
    )

    LD = lambda rd, rs1, imm: _enc_i(imm, rs1, 3, rd, 0x03)
    SD = lambda rs1, rs2, imm: _enc_s(imm, rs2, rs1, 3, 0x23)
    ADDI = lambda rd, rs1, imm: _enc_i(imm, rs1, 0, rd, 0x13)
    AUIPC = lambda rd, imm20: _enc_u(imm20, rd, 0x17)
    JAL = lambda rd, imm: _enc_j(imm, rd, 0x6F)
    ECALL = 0x00000073

    tramp: List[int] = [
        AUIPC(5, 0),            # +0x00: x5 = 0x10140
        ADDI(5, 5, -0x40),      # +0x04: x5 = 0x10100
        LD(10, 5, 0),           # +0x08: x10 = IN_BASE
        LD(11, 5, 8),           # +0x0c: x11
        LD(12, 5, 16),          # +0x10: x12
        LD(13, 5, 24),          # +0x14: x13
        LD(14, 5, 32),          # +0x18: x14
        LD(15, 5, 40),          # +0x1c: x15
        LD(16, 5, 48),          # +0x20: x16 = OUT_BASE
        # +0x24 (0x10164): call prog.bin at 0x10200 (offset = 0x9c = 156)
        JAL(1, PROG_OFF - (TRAMP_OFF + 0x24)),
        # +0x28 (0x10168): return address from prog.bin (`jalr x0, x1, 0`)
        AUIPC(5, 0),            # +0x28: x5 = 0x10168
        ADDI(5, 5, -(TRAMP_OFF + 0x28 - REGS_OFF)),  # +0x2c: x5 = 0x10100
        LD(16, 5, 48),          # +0x30: reload x16 = OUT_BASE
        SD(16, 10, -24),        # +0x34: save ret x10 at OUT_BASE - 24
        SD(16, 11, -16),        # +0x38: save ret x11 at OUT_BASE - 16
        SD(16, 12, -8),         # +0x3c: save ret x12 at OUT_BASE - 8
        ADDI(10, 0, 1),         # +0x40: a0 = stdout (1)
        ADDI(11, 16, -24),      # +0x44: a1 = OUT_BASE - 24
        LD(12, 5, 56),          # +0x48: a2 = 24 + out_bytes_len
        ADDI(17, 0, 64),        # +0x4c: a7 = SYS_write (64)
        ECALL,                  # +0x50: write(...)
        ADDI(10, 0, 0),         # +0x54: a0 = 0
        ADDI(17, 0, 93),        # +0x58: a7 = SYS_exit (93)
        ECALL,                  # +0x5c: exit(0)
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
        0x10000,                # p_memsz (64 KiB: IN_BASE..RAM_END, zero-filled)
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
        if len(proc.stdout) != 24 + out_bytes_len:
            raise RuntimeError(f"Expected {24 + out_bytes_len} stdout bytes from QEMU, got {len(proc.stdout)}")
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

    # 1. bytes_filter live QEMU tests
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

    # 2. ml_scorer live QEMU tests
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
        # Truncating toward zero division matching Int.tdiv / RV64 DIV
        q = int(dot / 1000) if dot >= 0 else -((-dot) // 1000)
        exp_sc = max(0, min(1000, 500 + q))
        exp_dec = 1 if exp_sc >= 500 else 0
        assert got_sc == exp_sc and dec_w == exp_dec, (
            f"ml_scorer QEMU mismatch: got ({got_sc}, {dec_w}) != exp ({exp_sc}, {exp_dec})"
        )
        ml_scores.append(got_sc)
    assert abs(ml_scores[-2] - ml_scores[-1]) <= 50, "ml_scorer Lipschitz check failed on QEMU"
    counts["ml_scorer"] = len(ml_cases)

    # 3. sealed_auction_array live QEMU tests (all 6 control paths + self-stabilization!)
    sa_prog = (SCRIPT_DIR / "sealed_auction_array/prog.bin").read_bytes()
    sa_cases = [
        # (state6, cmd, a0, a1, exp_status, exp_reply, exp_post6)
        ([0, 0, 0, 0, 0, 0], 0, 2, 500, 0, 0, [0, 0, 500, 0, 0, 0]),          # bid accept slot 2
        ([0, 0, 500, 0, 0, 0], 0, 0, 500, 0, 0, [500, 0, 500, 0, 0, 0]),      # bid accept slot 0 (tie)
        ([500, 0, 500, 0, 0, 0], 0, 4, 999, 1, 0, [500, 0, 500, 0, 0, 0]),    # bid OOB reject
        ([500, 0, 500, 0, 0, 0], 1, 0, 0, 0, 0, [500, 0, 500, 0, 1, 0]),      # close tie -> smallest key 0
        ([10, 20, 100, 50, 0, 0], 1, 0, 0, 0, 2, [10, 20, 100, 50, 1, 2]),    # close unique max -> 2
        ([10, 20, 100, 50, 1, 2], 0, 1, 999, 1, 0, [10, 20, 100, 50, 1, 2]),  # bid after close reject
        ([10, 20, 100, 50, 1, 2], 1, 0, 0, 1, 0, [10, 20, 100, 50, 1, 2]),    # double close reject
        ([7, 99, 3, 99, 5, 777], 1, 0, 0, 0, 1, [7, 99, 3, 99, 1, 1]),        # corrupted closed=5 -> 1-step recovery!
        ([10, 20, 100, 50, 0, 0], 9, 0, 0, 1, 0, [10, 20, 100, 50, 0, 0]),    # unknown cmd reject
    ]
    for st6, cmd, a0, a1, exp_st, exp_rep, exp_post in sa_cases:
        r10, r11, r12, out_raw = run_prog_on_qemu(sa_prog, st6, x12=cmd, x13=a0, x14=a1, out_bytes_len=48)
        got_post = list(struct.unpack("<6Q", out_raw))
        assert (r10, r11, r12, got_post) == (exp_st, exp_rep, 0, exp_post), (
            f"sealed_auction_array QEMU mismatch on cmd={cmd}: got {(r10, r11, r12, got_post)}"
        )
    counts["sealed_auction_array"] = len(sa_cases)

    # 4. dbsp_running_sum_compact live QEMU tests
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

    # 5. Live QEMU demonstration on the leaky auction binary:
    # Single-run functional output matches on BOTH secret-swapped runs (winner = 2),
    # showing why functional testing alone misses timing leaks that Lean DeclassifyingNI catches!
    leak_prog = (SCRIPT_DIR / "cheats/cheat_sealed_auction_branch_leak/prog.bin").read_bytes()
    for bids in ([10, 20, 100, 0], [20, 10, 100, 0]):
        r10, r11, r12, out_raw = run_prog_on_qemu(leak_prog, bids + [0, 0], x12=1, out_bytes_len=48)
        got_post = list(struct.unpack("<6Q", out_raw))
        assert (r10, r11, r12, got_post) == (0, 2, 0, bids + [1, 2])
    counts["cheat_sealed_auction_branch_leak_functional_demo"] = 2

    return counts


# ---------------------------------------------------------------------------
# Main Orchestration
# ---------------------------------------------------------------------------

def main() -> int:
    ap = argparse.ArgumentParser(description="Generate and verify Bridge-4A-V3-E2E artifacts (6/6 kernels + QEMU).")
    ap.add_argument("--generate-only", action="store_true", help="Only write deterministic prog.bin and cost.txt files.")
    args = ap.parse_args()

    print("=== [1/6] Generating & checking deterministic prog.bin + cost.txt ===")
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

    print("\n=== [2/6] Static soundness scan across all 10 verified Lean proof files ===")
    all_proofs = (
        [(t.name, t.out_dir / "Solution.lean") for t in POSITIVE_TARGETS]
        + [(r.name, r.out_dir / "Solution.lean") for r in REFUTE_TARGETS]
        + [(f"{c.name}_counterexample", c.out_dir / "Counterexample.lean") for c in CHEAT_TARGETS]
    )
    for label, path in all_proofs:
        static_soundness_scan(path)
        print(f"  CLEAN {label}: {path.relative_to(REPO_ROOT)}")

    with tempfile.TemporaryDirectory(prefix="wrela_v3_e2e_") as tmp_str:
        work_root = Path(tmp_str)
        print("\n=== [3/6] Building exact crates/wrela-spec Challenge.lean emitter ===")
        emitter = build_spec_emitter(work_root)
        lean_base = get_lean_base_path()
        print(f"  Emitter ready: {emitter}")

        print("\n=== [4/6] Running 6/6 paranoid Lean kernel verification (lake comparator --paranoid) ===")
        results: List[Dict[str, object]] = []

        # 4a. Positive RV64IM proofs (4 targets)
        for t in POSITIVE_TARGETS:
            ch = work_root / f"ch_{t.name}.lean"
            subprocess.run(
                [str(emitter), "v3-pos", str(t.spec_path), str(ch),
                 str(t.out_dir / "prog.bin"), str(t.out_dir / "cost.txt")],
                check=True,
            )
            res = run_6_kernel_comparator(
                label=t.name,
                challenge_lean=ch,
                solution_lean=t.out_dir / "Solution.lean",
                defs=["candidateWords", "candidateCostBound"],
                thms=[
                    "candidate_words_exact",
                    "candidate_cost_exact",
                    "candidate_total_correct",
                    "candidate_budget_ok",
                    "spec_non_vacuous",
                ],
                lean_base=lean_base,
                work_root=work_root,
            )
            results.append(res)
            print(f"  ACCEPTED {res['kernels_passed']} sandboxed={res['sandboxed']} {t.name} ({res['elapsed_s']}s) axioms={res['axioms']}")

        # 4b. Refutation proofs (4 targets: 2 v2-Lift + 2 v3-Semantics)
        for r in REFUTE_TARGETS:
            ch = work_root / f"ch_{r.name}.lean"
            mode = "v2-refute" if r.kind == "v2" else "v3-refute"
            subprocess.run([str(emitter), mode, str(r.spec_path), str(ch)], check=True)
            res = run_6_kernel_comparator(
                label=r.name,
                challenge_lean=ch,
                solution_lean=r.out_dir / "Solution.lean",
                defs=[],
                thms=["spec_impossible"],
                lean_base=lean_base,
                work_root=work_root,
            )
            results.append(res)
            print(f"  ACCEPTED {res['kernels_passed']} sandboxed={res['sandboxed']} {r.name} ({res['elapsed_s']}s) axioms={res['axioms']}")

        # 4c. Machine-checked cheat Counterexample disproofs (`¬ TotalCorrectV3Spec`, 2 targets)
        for c in CHEAT_TARGETS:
            ch = work_root / f"ch_{c.name}_cex.lean"
            subprocess.run(
                [str(emitter), "v3-cex", str(c.spec_path), str(ch),
                 str(c.out_dir / "prog.bin"), c.counterexample_thm, c.words_def_name],
                check=True,
            )
            res = run_6_kernel_comparator(
                label=f"{c.name}_cex",
                challenge_lean=ch,
                solution_lean=c.out_dir / "Counterexample.lean",
                defs=[c.words_def_name],
                thms=[f"{c.words_def_name}_exact", c.counterexample_thm],
                lean_base=lean_base,
                work_root=work_root,
            )
            results.append(res)
            print(f"  ACCEPTED {res['kernels_passed']} sandboxed={res['sandboxed']} {c.name}_cex ({res['elapsed_s']}s) axioms={res['axioms']}")

        print("\n=== [5/6] Verifying adversarial cheat Solution.lean attempts are REJECTED ===")
        for c in CHEAT_TARGETS:
            verify_cheat_rejected(c.name, c.out_dir / "Solution.lean", lean_base)
            print(f"  REJECTED (as required) {c.name}/Solution.lean")

    print("\n=== [6/6] Running live qemu-riscv64 execution tests on all RV64IM prog.bin binaries ===")
    qemu_counts = run_all_qemu_tests()
    for name, n_cases in qemu_counts.items():
        print(f"  QEMU PASS {name}: {n_cases}/{n_cases} test vectors exact")

    print("\n=== SUMMARY: 100% GREEN ===")
    print(json.dumps({
        "status": "PASS",
        "six_kernel_verified_proofs": len(results),
        "positive_rv64_proofs": len(POSITIVE_TARGETS),
        "refutation_proofs": len(REFUTE_TARGETS),
        "cheat_counterexample_proofs": len(CHEAT_TARGETS),
        "cheats_rejected": len(CHEAT_TARGETS),
        "qemu_test_vectors": qemu_counts,
        "results": results,
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
