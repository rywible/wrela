#!/usr/bin/env python3
"""Deterministic RV64IM assembler for the stream, finite-distribution,
sequential-counter, and secret-auction proof corpus.

Generates raw little-endian 32-bit RV64IM machine-word binaries (`bins/*.bin`)
and corresponding 4-axis cost bound files (`bins/*.cost.txt`).
Supports `--check` mode to verify bit-exact sync between generated binaries
and on-disk artifacts.
"""

from __future__ import annotations

import argparse
import struct
import sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

OUT_DIR = Path(__file__).resolve().parent / "bins"


# ---------------------------------------------------------------------------
# Minimal RV64IM instruction encoders (exact match to WrelaCore.Isa.Rv64)
# ---------------------------------------------------------------------------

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


def enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLTU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x3, rd, 0x33)
def XOR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def SLTIU(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)
def JALR(rd: int, rs1: int, imm: int = 0) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)
def LUI(rd: int, imm20: int) -> int: return enc_u(imm20, rd, 0x37)

def BEQ(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, off: int) -> int: return enc_b(off, rs2, rs1, 0x7)


class Asm:
    """Tiny two-pass label-resolving RV64IM assembler."""

    def __init__(self) -> None:
        self.items: List[Tuple[str, object]] = []
        self.labels: Dict[str, int] = {}

    def label(self, name: str) -> None:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.items)

    def emit(self, word: int) -> None:
        self.items.append(("word", word))

    def branch(self, fn, rs1: int, rs2: int, target: str) -> None:
        self.items.append(("branch", (fn, rs1, rs2, target)))

    def assemble(self) -> List[int]:
        out: List[int] = []
        for idx, (kind, payload) in enumerate(self.items):
            if kind == "word":
                out.append(int(payload))
            else:
                fn, rs1, rs2, target = payload  # type: ignore[misc]
                assert target in self.labels, f"unknown label {target}"
                off = (self.labels[target] - idx) * 4
                out.append(fn(rs1, rs2, off))
        return out


# ---------------------------------------------------------------------------
# 1. keyed_running_sum (pure RV64IM ABI)
# ---------------------------------------------------------------------------

def build_keyed_running_sum() -> Tuple[List[int], str]:
    """Branchless-body keyed running sum over (keys[0..n-1], deltas[0..n-1]).

    Inputs: x10=IN_BASE, x11=len(keys), x12=len(deltas), x13=query_key,
            x14=init_total, x16=OUT_BASE.
    Outputs: x10=final total for query_key, x11=0 (ok),
             OUT_BASE[0..n-1]=ordered per-entry prefix running sums.
    """
    a = Asm()
    a.emit(ADDI(5, 14, 0))      # 0:  x5 = init_total
    a.emit(SLLI(7, 11, 3))      # 1:  x7 = 8 * n
    a.emit(ADD(7, 10, 7))       # 2:  x7 = IN_BASE + 8 * n (end of keys / start of deltas)
    a.emit(ADDI(6, 10, 0))      # 3:  x6 = IN_BASE (ptr_k)
    a.emit(ADDI(28, 7, 0))      # 4:  x28 = IN_BASE + 8 * n (ptr_d)
    a.emit(ADDI(29, 16, 0))     # 5:  x29 = OUT_BASE (ptr_out)
    a.branch(BGEU, 6, 7, "done")  # 6: if n == 0 skip loop
    a.label("loop")
    a.emit(LD(30, 6, 0))        # 7:  x30 = keys[i]
    a.emit(LD(31, 28, 0))       # 8:  x31 = deltas[i]
    a.emit(XOR(30, 30, 13))     # 9:  x30 = keys[i] ^ query_key
    a.emit(SLTIU(30, 30, 1))    # 10: x30 = 1 iff match else 0
    a.emit(SUB(30, 0, 30))      # 11: x30 = all-1s iff match else 0
    a.emit(AND(31, 31, 30))     # 12: x31 = deltas[i] if match else 0
    a.emit(ADD(5, 5, 31))       # 13: acc += matched delta
    a.emit(SD(29, 5, 0))        # 14: OUT_BASE[i] = acc
    a.emit(ADDI(6, 6, 8))       # 15: ptr_k += 8
    a.emit(ADDI(28, 28, 8))     # 16: ptr_d += 8
    a.emit(ADDI(29, 29, 8))     # 17: ptr_out += 8
    a.branch(BLTU, 6, 7, "loop")  # 18: continue while ptr_k < end_k
    a.label("done")
    a.emit(ADDI(10, 5, 0))      # 19: x10 = acc
    a.emit(ADDI(11, 0, 0))      # 20: x11 = 0 (ok)
    a.emit(JALR(0, 1, 0))       # 21: ret
    # Cost bound: alu=8n+8, mem=3n+0, branch=1n+2, mulDiv=0 => total=12n+10 <= 16n+64
    cost = "8,1,0,0,8,3,1,0,0,0,1,1,0,0,2,0,1,0,0,0"
    return a.assemble(), cost


# ---------------------------------------------------------------------------
# 2. finite_dist_fair_bits (pure RV64IM ABI, branchless, zero seed CSR)
# ---------------------------------------------------------------------------

def build_finite_dist_fair_bits() -> Tuple[List[int], str]:
    """Branchless 2-fair-bit sampler realizing {0: 1/4, 1: 1/4, 2: 1/2}.

    Inputs: x11=b0 in {0,1}, x12=b1 in {0,1}.
    Outputs: x10=(b0==1 ? 2 : b1), x11=0 (ok).
    """
    a = Asm()
    a.emit(SUB(5, 0, 11))       # 0: x5 = -b0 (0 or all-1s)
    a.emit(ADDI(6, 0, 2))       # 1: x6 = 2
    a.emit(XOR(7, 12, 6))       # 2: x7 = b1 ^ 2
    a.emit(AND(7, 7, 5))        # 3: x7 = (b1 ^ 2) & mask
    a.emit(XOR(10, 12, 7))      # 4: x10 = b1 ^ ((b1 ^ 2) & mask)
    a.emit(ADDI(11, 0, 0))      # 5: x11 = 0 (ok)
    a.emit(JALR(0, 1, 0))       # 6: ret
    cost = "0,1,0,0,6,0,1,0,0,0,0,1,0,0,1,0,1,0,0,0"
    return a.assemble(), cost


# ---------------------------------------------------------------------------
# 3. seq_counter (transition RV64IM ABI, 3 state words, 2 handlers)
# ---------------------------------------------------------------------------

def build_seq_counter() -> Tuple[List[int], str]:
    """Sequential bounded counter: state = [value, max_value, step_count].

    Handler 0: increment(delta = x13) -> Result<U64, U64>
    Handler 1: read() -> Result<U64, U64>
    Shares a 4-instruction store-and-return epilogue (29 words total).
    """
    a = Asm()
    a.emit(LD(5, 10, 0))        # 0: value
    a.emit(LD(6, 10, 8))        # 1: max_value
    a.emit(LD(7, 10, 16))       # 2: step_count
    a.branch(BNE, 12, 0, "do_read")  # 3: hIdx != 0 -> read()
    # Handler 0: increment(delta)
    a.emit(ADD(28, 5, 13))      # 4: new_val = value + delta
    a.branch(BLTU, 6, 28, "reject")  # 5: max_value < new_val -> reject
    a.emit(LUI(29, 0xF4))       # 6: 0xF4000
    a.emit(ADDI(29, 29, 0x240)) # 7: x29 = 1_000_000
    a.branch(BGEU, 7, 29, "reject")  # 8: step_count >= 1_000_000 -> reject
    a.emit(ADDI(5, 28, 0))      # 9: value = new_val
    a.emit(ADDI(7, 7, 1))       # 10: step_count = step_count + 1
    a.emit(SD(17, 0, 0))        # 11: EFF[0].tag = 0 (incremented)
    a.emit(SD(17, 5, 8))        # 12: EFF[0].arg0 = new_val
    a.emit(SD(17, 7, 16))       # 13: EFF[0].arg1 = new_step
    a.emit(ADDI(10, 0, 0))      # 14: status = 0 (ok)
    a.emit(ADDI(11, 5, 0))      # 15: reply = new_val
    a.emit(ADDI(12, 0, 1))      # 16: num_effects = 1
    a.branch(BEQ, 0, 0, "store_ret")  # 17: jump to shared store_ret
    # Reject path
    a.label("reject")
    a.emit(ADDI(10, 0, 1))      # 18: status = 1 (reject)
    a.emit(ADDI(11, 0, 1))      # 19: reply = 1
    a.emit(ADDI(12, 0, 0))      # 20: num_effects = 0
    a.branch(BEQ, 0, 0, "store_ret")  # 21: jump to shared store_ret
    # Handler 1: read()
    a.label("do_read")
    a.emit(ADDI(10, 0, 0))      # 22: status = 0 (ok)
    a.emit(ADDI(11, 5, 0))      # 23: reply = value
    a.emit(ADDI(12, 0, 0))      # 24: num_effects = 0
    # Shared store-and-return epilogue
    a.label("store_ret")
    a.emit(SD(16, 5, 0))        # 25: OUT[0] = value
    a.emit(SD(16, 6, 8))        # 26: OUT[1] = max_value
    a.emit(SD(16, 7, 16))       # 27: OUT[2] = step_count
    a.emit(JALR(0, 1, 0))       # 28: ret
    cost = "0,1,0,0,8,0,1,0,0,9,0,1,0,0,5,0,1,0,0,0"
    return a.assemble(), cost


# ---------------------------------------------------------------------------
# 4. secret_auction (transition RV64IM ABI, 8 state words, 4 handlers,
#    100% branchless on secret bids and bidder indices!)
# ---------------------------------------------------------------------------

def _emit_store8_ret(a: Asm, status_imm: int, reply_reg: int, eff_imm: int) -> None:
    """Emit fixed 8-word state store to OUT_BASE[0..7], set return regs, and ret."""
    a.emit(SD(16, 5, 0))
    a.emit(SD(16, 6, 8))
    a.emit(SD(16, 7, 16))
    a.emit(SD(16, 8, 24))
    a.emit(SD(16, 18, 32))
    a.emit(SD(16, 19, 40))
    a.emit(SD(16, 20, 48))
    a.emit(SD(16, 21, 56))
    a.emit(ADDI(10, 0, status_imm))
    if reply_reg == 0:
        a.emit(ADDI(11, 0, 1))
    else:
        a.emit(ADDI(11, reply_reg, 0))
    a.emit(ADDI(12, 0, eff_imm))
    a.emit(JALR(0, 1, 0))


def build_secret_auction() -> Tuple[List[int], str]:
    """Branchless constant-observation sealed-bid secret auction RV64IM binary.

    State words (IN_BASE[0..7] / OUT_BASE[0..7]):
      x5  = status (0=idle, 1=open, 2=closed)
      x6  = winner_id
      x7  = clearing_price
      x8  = bid_count
      x18 = bid0 (secret)
      x19 = bid1 (secret)
      x20 = bid2 (secret)
      x21 = bid3 (secret)

    Handlers:
      0 = open()
      1 = submit_bid(bidder = x13, secret_bid = x14)
      2 = close()
      3 = reveal_winner()
    """
    a = Asm()
    # Fixed 8-word load prologue (idx 0..7)
    a.emit(LD(5, 10, 0))        # 0: status
    a.emit(LD(6, 10, 8))        # 1: winner_id
    a.emit(LD(7, 10, 16))       # 2: clearing_price
    a.emit(LD(8, 10, 24))       # 3: bid_count
    a.emit(LD(18, 10, 32))      # 4: bid0
    a.emit(LD(19, 10, 40))      # 5: bid1
    a.emit(LD(20, 10, 48))      # 6: bid2
    a.emit(LD(21, 10, 56))      # 7: bid3

    # Public handler dispatch on x12 (idx 8..13)
    a.branch(BEQ, 12, 0, "h_open")
    a.emit(ADDI(28, 0, 1))
    a.branch(BEQ, 12, 28, "h_submit")
    a.emit(ADDI(28, 0, 2))
    a.branch(BEQ, 12, 28, "h_close")
    # Remaining valid handler is hIdx == 3 (reveal_winner)
    a.emit(ADDI(28, 0, 2))
    a.branch(BNE, 5, 28, "h_reject")
    # reveal_winner accept: emit winner_revealed(winner_id, clearing_price)
    a.emit(SD(17, 0, 0))
    a.emit(SD(17, 6, 8))
    a.emit(SD(17, 7, 16))
    _emit_store8_ret(a, 0, 6, 1)

    # Handler 0: open()
    a.label("h_open")
    a.branch(BNE, 5, 0, "h_reject")
    a.emit(ADDI(5, 0, 1))
    a.emit(SD(17, 0, 0))
    a.emit(SD(17, 5, 8))
    _emit_store8_ret(a, 0, 5, 1)

    # Handler 1: submit_bid(bidder = x13, secret_bid = x14)
    a.label("h_submit")
    a.emit(ADDI(28, 0, 1))
    a.branch(BNE, 5, 28, "h_reject")
    a.emit(LUI(29, 0xF4))
    a.emit(ADDI(29, 29, 0x240))  # 1_000_000
    a.branch(BGEU, 8, 29, "h_reject")
    a.emit(ADDI(8, 8, 1))        # bid_count += 1
    # Branchless constant-observation update of ALL 4 secret bid slots
    for k, r_slot in ((0, 18), (1, 19), (2, 20), (3, 21)):
        a.emit(XORI(31, 13, k))
        a.emit(SLTIU(31, 31, 1))
        a.emit(SUB(31, 0, 31))
        a.emit(XOR(30, r_slot, 14))
        a.emit(AND(30, 30, 31))
        a.emit(XOR(r_slot, r_slot, 30))
    # Public-only effect: bid_recorded(bidder, bid_count')
    a.emit(SD(17, 0, 0))
    a.emit(SD(17, 13, 8))
    a.emit(SD(17, 8, 16))
    _emit_store8_ret(a, 0, 8, 1)

    # Handler 2: close()
    a.label("h_close")
    a.emit(ADDI(28, 0, 1))
    a.branch(BNE, 5, 28, "h_reject")
    a.emit(ADDI(5, 0, 2))        # status = 2 (closed)
    a.emit(ADDI(6, 0, 0))        # best_id = 0
    a.emit(ADDI(7, 18, 0))       # best_val = bid0
    # Branchless argmax & max over bid1..bid3 (strictly > beats current best -> smallest ID tie-break)
    for k, r_bid in ((1, 19), (2, 20), (3, 21)):
        a.emit(SLTU(31, 7, r_bid))   # 1 iff best_val < bid_k
        a.emit(SUB(31, 0, 31))       # mask
        a.emit(XOR(30, 7, r_bid))
        a.emit(AND(30, 30, 31))
        a.emit(XOR(7, 7, 30))        # best_val'
        a.emit(ADDI(29, 0, k))
        a.emit(XOR(30, 6, 29))
        a.emit(AND(30, 30, 31))
        a.emit(XOR(6, 6, 30))        # best_id'
    # Release effect: auction_closed(winner_id', clearing_price')
    a.emit(SD(17, 0, 0))
    a.emit(SD(17, 6, 8))
    a.emit(SD(17, 7, 16))
    _emit_store8_ret(a, 0, 6, 1)

    # Common reject epilogue (preserves all 8 state words intact, emits 0 effects)
    a.label("h_reject")
    _emit_store8_ret(a, 1, 0, 0)

    # Cost bound: max across all 4 handlers is close (alu<=38, mem<=19, branch<=5, mulDiv=0)
    cost = "0,1,0,0,40,0,1,0,0,20,0,1,0,0,6,0,1,0,0,0"
    return a.assemble(), cost


PROGRAMS = {
    "keyed_running_sum": build_keyed_running_sum,
    "finite_dist_fair_bits": build_finite_dist_fair_bits,
    "seq_counter": build_seq_counter,
    "secret_auction": build_secret_auction,
}


def encode_words(words: Sequence[int]) -> bytes:
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="Verify on-disk bins match generator")
    ap.add_argument("--print-lean", action="store_true", help="Print Lean word lists")
    args = ap.parse_args()

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    for name, builder in PROGRAMS.items():
        words, cost = builder()
        raw = encode_words(words)
        bin_path = OUT_DIR / f"{name}.bin"
        cost_path = OUT_DIR / f"{name}.cost.txt"
        if args.check:
            if not bin_path.is_file() or bin_path.read_bytes() != raw:
                raise SystemExit(f"MISMATCH: {bin_path} differs from generator")
            if not cost_path.is_file() or cost_path.read_text(encoding="utf-8").strip() != cost:
                raise SystemExit(f"MISMATCH: {cost_path} differs from generator")
        else:
            bin_path.write_bytes(raw)
            cost_path.write_text(cost + "\n", encoding="utf-8")
        if args.print_lean:
            hex_list = ", ".join(f"0x{w:08x}#32" for w in words)
            print(f"-- {name} ({len(words)} words, cost={cost})")
            print(f"[{hex_list}]\n")
    print(f"OK: {len(PROGRAMS)} RV64IM corpus binaries ({'checked' if args.check else 'generated'}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
