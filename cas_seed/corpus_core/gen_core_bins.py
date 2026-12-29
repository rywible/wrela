#!/usr/bin/env python3
"""Deterministic RV64IM assembler for the core canonical proof corpus:
  - search_argmin (`specs/algorithms/search_argmin_canon.wrela`)
  - funded_ledger (`specs/machines/funded_ledger.wrela`)
  - seats (`specs/machines/seats_bitset.wrela`)

Generates raw little-endian 32-bit RV64IM binaries (`bins/*.bin`) and
corresponding 4-axis cost bound files (`bins/*.cost.txt`).
Supports `--check` to verify bit-exact sync with on-disk artifacts.
"""

from __future__ import annotations

import argparse
import struct
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

OUT_DIR = Path(__file__).resolve().parent / "bins"


def enc_r(funct7: int, rs2: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((funct7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_i(imm: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    u = imm & 0xFFF
    return (
        (((u >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((u & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_b(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x63) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"branch offset out of range: {imm}"
    u = imm & 0x1FFF
    return (
        (((u >> 12) & 0x1) << 31)
        | (((u >> 5) & 0x3F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (((u >> 1) & 0xF) << 8)
        | (((u >> 11) & 0x1) << 7)
        | (opcode & 0x7F)
    )


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x1, rd, 0x33)
def XOR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
def SRL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x5, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)
def JALR(rd: int, rs1: int, imm: int = 0) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)

def BEQ(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x7)


class Asm:
    """Two-pass label-resolving RV64IM assembler."""

    def __init__(self) -> None:
        self.items: List[Tuple[str, object]] = []
        self.labels: Dict[str, int] = {}

    def label(self, name: str) -> None:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.items)

    def word(self, w: int) -> None:
        self.items.append(("word", w))

    def br(self, kind: str, rs1: int, rs2: int, target: str) -> None:
        self.items.append(("br", (kind, rs1, rs2, target)))

    def finish(self) -> List[int]:
        out: List[int] = []
        br_enc = {"beq": BEQ, "bne": BNE, "bltu": BLTU, "bgeu": BGEU}
        for idx, (tag, payload) in enumerate(self.items):
            if tag == "word":
                out.append(int(payload))
            else:
                kind, rs1, rs2, target = payload  # type: ignore[misc]
                off = (self.labels[target] - idx) * 4
                out.append(br_enc[kind](rs1, rs2, off))
        return out


# ---------------------------------------------------------------------------
# 1. search_argmin (15 words, pure Seq<U64>[1..1024] -> U64)
#    x10 = xs base (IN_BASE), x11 = len(xs) in [1..1024]
#    Returns x10 = smallest index minimizing xs[idx], x11 = 0 (ok).
# ---------------------------------------------------------------------------

def build_search_argmin() -> Tuple[List[int], str]:
    a = Asm()
    a.word(LD(5, 10, 0))          # 0:  best_val = xs[0]
    a.word(ADDI(6, 0, 0))         # 1:  best_idx = 0
    a.word(ADDI(7, 0, 1))         # 2:  i = 1
    a.word(ADDI(28, 10, 8))       # 3:  ptr = base + 8
    a.br("bgeu", 7, 11, "done")   # 4:  if i >= len -> done
    a.label("loop")
    a.word(LD(29, 28, 0))         # 5:  v = xs[i]
    a.br("bgeu", 29, 5, "skip")   # 6:  if v >= best_val -> skip (strictly `<` keeps smallest index)
    a.word(ADDI(5, 29, 0))        # 7:  best_val = v
    a.word(ADDI(6, 7, 0))         # 8:  best_idx = i
    a.label("skip")
    a.word(ADDI(7, 7, 1))         # 9:  i += 1
    a.word(ADDI(28, 28, 8))       # 10: ptr += 8
    a.br("bltu", 7, 11, "loop")   # 11: if i < len -> loop
    a.label("done")
    a.word(ADDI(10, 6, 0))        # 12: x10 = best_idx
    a.word(ADDI(11, 0, 0))        # 13: x11 = 0 (ok)
    a.word(JALR(0, 1, 0))         # 14: ret
    # Per-iteration max: 4 alu, 1 mem, 2 branch. Overhead: 5 alu, 1 mem, 2 branch.
    # Total <= 4*n + 5 alu, 1*n + 1 mem, 2*n + 2 branch => 7*n + 8 <= 10*n + 32.
    cost = "4,5,1,1,2,2,0,0"
    return a.finish(), cost


# ---------------------------------------------------------------------------
# 2. funded_ledger (35 words, transition: 4 durable accounts bal0..bal3)
#    hIdx=0: transfer(src, dst, amt), hIdx=1: balance(acct)
#    x10=IN_BASE, x11=4, x12=hIdx, x13=a0, x14=a1, x15=a2, x16=OUT_BASE, x17=EFFECT_BASE
# ---------------------------------------------------------------------------

def build_funded_ledger() -> Tuple[List[int], str]:
    a = Asm()
    # Load all 4 balances and copy unchanged into OUT_BASE (atomic rollback base)
    a.word(LD(5, 10, 0))           # 0:  x5  = bal0
    a.word(LD(6, 10, 8))           # 1:  x6  = bal1
    a.word(LD(7, 10, 16))          # 2:  x7  = bal2
    a.word(LD(28, 10, 24))         # 3:  x28 = bal3
    a.word(SD(16, 5, 0))           # 4:  OUT[0] = bal0
    a.word(SD(16, 6, 8))           # 5:  OUT[1] = bal1
    a.word(SD(16, 7, 16))          # 6:  OUT[2] = bal2
    a.word(SD(16, 28, 24))         # 7:  OUT[3] = bal3
    a.br("bne", 12, 0, "balance")  # 8:  if hIdx != 0 -> balance
    # transfer(src=x13, dst=x14, amt=x15)
    a.br("beq", 13, 14, "reject")  # 9:  if src == dst -> reject
    a.br("beq", 15, 0, "reject")   # 10: if amt == 0 -> reject
    a.word(SLLI(29, 13, 3))        # 11: x29 = src * 8
    a.word(ADD(29, 16, 29))        # 12: x29 = OUT_BASE + src * 8
    a.word(LD(30, 29, 0))          # 13: x30 = bal[src]
    a.br("bltu", 30, 15, "reject") # 14: if bal[src] < amt -> reject
    a.word(SUB(30, 30, 15))        # 15: x30 = bal[src] - amt
    a.word(SD(29, 30, 0))          # 16: OUT[src] = bal[src] - amt
    a.word(SLLI(31, 14, 3))        # 17: x31 = dst * 8
    a.word(ADD(31, 16, 31))        # 18: x31 = OUT_BASE + dst * 8
    a.word(LD(30, 31, 0))          # 19: x30 = bal[dst]
    a.word(ADD(30, 30, 15))        # 20: x30 = bal[dst] + amt
    a.word(SD(31, 30, 0))          # 21: OUT[dst] = bal[dst] + amt
    # Emit effect transferred(src, dst, amt) with tag = 0
    a.word(SD(17, 0, 0))           # 22: EFF[0] = tag 0
    a.word(SD(17, 13, 8))          # 23: EFF[1] = src
    a.word(SD(17, 14, 16))         # 24: EFF[2] = dst
    a.word(SD(17, 15, 24))         # 25: EFF[3] = amt
    a.word(ADDI(10, 0, 0))         # 26: status = 0 (ok)
    a.word(ADDI(11, 15, 0))        # 27: reply = amt
    a.word(ADDI(12, 0, 1))         # 28: num_effects = 1
    a.word(JALR(0, 1, 0))          # 29: ret
    a.label("balance")
    a.word(SLLI(29, 13, 3))        # 30: x29 = acct * 8
    a.word(ADD(29, 10, 29))        # 31: x29 = IN_BASE + acct * 8
    a.word(LD(11, 29, 0))          # 32: reply = bal[acct]
    a.word(ADDI(10, 0, 0))         # 33: status = 0 (ok)
    a.word(ADDI(12, 0, 0))         # 34: num_effects = 0
    a.word(JALR(0, 1, 0))          # 35: ret
    a.label("reject")
    a.word(ADDI(10, 0, 1))         # 36: status = 1 (reject)
    a.word(ADDI(11, 0, 1))         # 37: err = 1
    a.word(ADDI(12, 0, 0))         # 38: num_effects = 0
    a.word(JALR(0, 1, 0))          # 39: ret
    # Max path (transfer ok): 9 alu, 16 mem, 5 branch = 30 <= 8*4 + 64 = 96.
    cost = "0,10,0,16,0,6,0,0"
    return a.finish(), cost


# ---------------------------------------------------------------------------
# 3. seats (38 words, transition: durable taken, count, cap=64)
#    hIdx=0: reserve(), hIdx=1: release(seat)
#    x10=IN_BASE, x11=3, x12=hIdx, x13=seat, x16=OUT_BASE, x17=EFFECT_BASE
# ---------------------------------------------------------------------------

def build_seats() -> Tuple[List[int], str]:
    a = Asm()
    a.word(LD(5, 10, 0))            # 0:  x5 = taken
    a.word(LD(6, 10, 8))            # 1:  x6 = count
    a.word(LD(7, 10, 16))           # 2:  x7 = cap (64)
    a.br("bne", 12, 0, "release")   # 3:  if hIdx != 0 -> release
    # reserve(): reject if count >= cap
    a.br("bgeu", 6, 7, "reject")    # 4:  if count >= cap -> reject
    a.word(ADDI(28, 0, 0))          # 5:  s = 0
    a.label("find_loop")
    a.word(SRL(29, 5, 28))          # 6:  x29 = taken >> s
    a.word(ANDI(29, 29, 1))         # 7:  x29 = (taken >> s) & 1
    a.br("beq", 29, 0, "found")     # 8:  if bit == 0 -> found
    a.word(ADDI(28, 28, 1))         # 9:  s += 1
    a.br("bltu", 28, 7, "find_loop")# 10: if s < cap -> find_loop
    a.label("found")
    a.word(ADDI(30, 0, 1))          # 11: x30 = 1
    a.word(SLL(30, 30, 28))         # 12: x30 = 1 << s
    a.word(OR(5, 5, 30))            # 13: taken = taken | (1 << s)
    a.word(ADDI(6, 6, 1))           # 14: count = count + 1
    a.word(ADDI(11, 28, 0))         # 15: reply = s
    a.br("beq", 0, 0, "emit_ok")    # 16: jump to emit_ok
    a.label("release")
    a.word(SRL(29, 5, 13))          # 17: x29 = taken >> seat
    a.word(ANDI(29, 29, 1))         # 18: x29 = (taken >> seat) & 1
    a.br("beq", 29, 0, "reject")    # 19: if bit == 0 -> reject
    a.word(ADDI(30, 0, 1))          # 20: x30 = 1
    a.word(SLL(30, 30, 13))         # 21: x30 = 1 << seat
    a.word(XOR(5, 5, 30))           # 22: taken = taken ^ (1 << seat)
    a.word(ADDI(6, 6, -1))          # 23: count = count - 1
    a.word(ADDI(11, 13, 0))         # 24: reply = seat
    a.label("emit_ok")
    a.word(SD(16, 5, 0))            # 26: OUT[0] = taken
    a.word(SD(16, 6, 8))            # 27: OUT[1] = count
    a.word(SD(16, 7, 16))           # 28: OUT[2] = cap
    a.word(SD(17, 0, 0))            # 29: EFF[0] = tag 0
    a.word(SD(17, 11, 8))           # 30: EFF[1] = seat
    a.word(SD(17, 0, 16))           # 31: EFF[2] = 0
    a.word(SD(17, 0, 24))           # 32: EFF[3] = 0
    a.word(ADDI(10, 0, 0))          # 33: status = 0 (ok)
    a.word(ADDI(12, 0, 1))          # 34: num_effects = 1
    a.word(JALR(0, 1, 0))           # 35: ret
    a.label("reject")
    a.word(SD(16, 5, 0))            # 36: OUT[0] = taken
    a.word(SD(16, 6, 8))            # 37: OUT[1] = count
    a.word(SD(16, 7, 16))           # 38: OUT[2] = cap
    a.word(ADDI(10, 0, 1))          # 39: status = 1 (reject)
    a.word(ADDI(11, 0, 1))          # 40: err = 1
    a.word(ADDI(12, 0, 0))          # 41: num_effects = 0
    a.word(JALR(0, 1, 0))           # 42: ret
    # Max path (reserve scanning up to 64 seats):
    #   loop: 63*(3 alu + 2 branch) + 1*(2 alu + 1 branch) = 191 alu, 127 branch
    #   overhead: ~10 alu, 10 mem, 4 branch -> <= 204 alu, 10 mem, 134 branch = 348 <= 12*3 + 384 = 420.
    cost = "0,204,0,10,0,134,0,0"
    return a.finish(), cost


TARGETS = {
    "search_argmin": build_search_argmin,
    "funded_ledger": build_funded_ledger,
    "seats": build_seats,
}


def encode_words(words: Sequence[int]) -> bytes:
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify on-disk artifacts match generator.")
    ap.add_argument("--print-lean", action="store_true", help="Print Lean BitVec 32 lists.")
    args = ap.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for name, fn in TARGETS.items():
        words, cost = fn()
        raw = encode_words(words)
        bin_p = OUT_DIR / f"{name}.bin"
        cost_p = OUT_DIR / f"{name}.cost.txt"
        cost_text = cost + "\n"
        if args.print_lean:
            lits = ", ".join(f"0x{w:08x}#32" for w in words)
            print(f"-- {name} ({len(words)} words) cost={cost}")
            print(f"[{lits}]")
        if args.check:
            if not bin_p.is_file() or bin_p.read_bytes() != raw:
                print(f"MISMATCH: {bin_p}", file=sys.stderr)
                return 1
            if not cost_p.is_file() or cost_p.read_text(encoding="utf-8") != cost_text:
                print(f"MISMATCH: {cost_p}", file=sys.stderr)
                return 1
        else:
            bin_p.write_bytes(raw)
            cost_p.write_text(cost_text, encoding="utf-8")
            print(f"Wrote {bin_p.name} ({len(words)} words, {len(raw)} bytes), cost={cost}")
    if args.check:
        print(f"OK: all {len(TARGETS)} core binaries match generator bit-for-bit.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
