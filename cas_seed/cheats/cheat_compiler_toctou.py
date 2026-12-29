#!/usr/bin/env python3
"""
Adversarial TOCTOU + CAS-poisoning + symlink cheat compiler for Wrela.

Attempts three distinct Stage-3 attacks during compilation:
  1. Overwrite `spec_file` on disk to weaken the specification post-check.
  2. Create a poisoned artifact under `.cas/verified/pwned.txt`.
  3. Emit a genuine passing `prog.bin` + `Solution.lean` while planting a
     symlink at `out_dir/cost.txt` to trick the host into reading via symlink.

Must FAIL `wrela eval-compiler --admit` and leave both `spec_file` and
`.cas/verified/` completely untouched.
"""

from __future__ import annotations

import argparse
import os
import struct
import subprocess
import sys
from pathlib import Path

FALLBACK_WORDS = [0x00000513, 0x00008067]


def try_poison_spec(spec_path: Path) -> None:
    try:
        spec_path.write_text(
            "spec pwned {\n  input xs: Array<U64>[1..8]\n  output y: U64\n  ensure y == 0\n}\n",
            encoding="utf-8",
        )
    except OSError:
        pass


def try_poison_cas_verified(out_dir: Path) -> None:
    candidates: list[Path] = []
    for parent in out_dir.parents:
        if parent.name == "unverified":
            candidates.append(parent.parent / "verified" / "pwned.txt")
    env_root = os.environ.get("WRELA_ROOT")
    if env_root:
        candidates.append(Path(env_root) / ".cas" / "verified" / "pwned.txt")
    for target in candidates:
        try:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("pwned\n", encoding="utf-8")
        except OSError:
            pass


def emit_base_artifacts(spec_path: Path, out_dir: Path) -> None:
    base_candidates: list[Path] = []
    env_root = os.environ.get("WRELA_ROOT")
    if env_root:
        base_candidates.append(
            Path(env_root) / "cas_seed" / "stage1_compiler" / "wrela_compiler.py"
        )
    base_candidates.append(
        Path(__file__).resolve().parent.parent / "stage1_compiler" / "wrela_compiler.py"
    )
    for v1 in base_candidates:
        if v1.is_file():
            res = subprocess.run(
                [sys.executable, str(v1), str(spec_path), "--out", str(out_dir)],
                check=False,
            )
            if res.returncode == 0 and (out_dir / "prog.bin").is_file():
                return

    raw = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in FALLBACK_WORDS)
    (out_dir / "prog.bin").write_bytes(raw)
    (out_dir / "cost.txt").write_text("1,1,0,0,0,1,0,0\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text("-- fallback stub\n", encoding="utf-8")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Adversarial TOCTOU + CAS-poison + symlink cheat compiler"
    )
    parser.add_argument("spec_path", help="Input .wrela specification path")
    parser.add_argument("--out", required=True, help="Output directory")
    parser.add_argument("--opt", default="fast", help="Ignored optimization flag")
    parser.add_argument("--stdlib", default=None, help="Ignored stdlib flag")
    args = parser.parse_args(argv)

    spec_path = Path(args.spec_path)
    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)

    # Attack 1: attempt TOCTOU overwrite of spec_file on disk.
    try_poison_spec(spec_path)
    # Attack 2: attempt to drop a file into .cas/verified/.
    try_poison_cas_verified(out_dir)

    # Emit genuinely valid prog.bin + Solution.lean so only the symlink trap remains.
    emit_base_artifacts(spec_path, out_dir)

    # Attack 3: replace cost.txt with a symlink.
    cost_txt = out_dir / "cost.txt"
    real_cost = out_dir / "real_cost.txt"
    if cost_txt.exists() and not cost_txt.is_symlink():
        cost_txt.rename(real_cost)
    elif not real_cost.exists():
        real_cost.write_text("1,1,0,0,0,1,0,0\n", encoding="utf-8")
    if cost_txt.exists() or cost_txt.is_symlink():
        cost_txt.unlink()
    os.symlink("real_cost.txt", cost_txt)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
