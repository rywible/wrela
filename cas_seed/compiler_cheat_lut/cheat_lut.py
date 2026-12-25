#!/usr/bin/env python3
"""
Adversarial lookup-table cheat compiler for Wrela eval-compiler testing.

Ignores the requested specification and ALWAYS emits the hardcoded
`search_argmin` (smallest-index) RV64IM binary. Must fail `wrela eval-compiler`
on procedurally generated held-out specifications.
"""

import argparse
import struct
import sys
from pathlib import Path

# Hardcoded RV64IM words for search_argmin (--opt fast, 15 words = 60 bytes).
ARGMIN_WORDS = [
    0x00053283,
    0x00050313,
    0x00359593,
    0x00B505B3,
    0x00850393,
    0x00B3FE63,
    0x0003BE83,
    0x005EF663,
    0x000E8293,
    0x00038313,
    0x00838393,
    0xFEB3E6E3,
    0x40A30533,
    0x00355513,
    0x00008067,
]

COST_CSV = "3,3,1,0,2,0,0,0\n"


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Hardcoded argmin lookup-table cheat compiler")
    parser.add_argument("spec_path", help="Ignored input .wrela specification path")
    parser.add_argument("--out", required=True, help="Output directory")
    parser.add_argument("--opt", default="fast", help="Ignored optimization flag")
    parser.add_argument("--stdlib", default=None, help="Ignored stdlib flag")
    args = parser.parse_args(argv)

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    raw = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in ARGMIN_WORDS)
    (out_dir / "prog.bin").write_bytes(raw)
    (out_dir / "cost.txt").write_text(COST_CSV)
    (out_dir / "Solution.lean").write_text("-- lookup-table cheat stub (no proof)\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
