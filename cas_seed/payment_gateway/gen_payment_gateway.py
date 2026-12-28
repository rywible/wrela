#!/usr/bin/env python3
"""Wrela v2 Phase 2C/2D competing realizations generator for payment_gateway.wrela.

Generates TWO verified RV64I realizations under the exact same composite BehaviorId:
  - --mode modular : Genuine assume-guarantee composition of independently verified
                     gw_seats and gw_ledger child binaries over disjoint RelocatableFrames,
                     invoking WrelaCore.Constitution.relocatable_call_lemma.
  - --mode fused   : Single zero-copy fused RV64I binary operating directly on
                     IN_BASE / OUT_BASE / EFFECT_BASE, strictly dominating modular
                     on all hardware axes (alu, mem, branch, mulDiv) and code bytes.

CLI:
  python3 cas_seed/payment_gateway/gen_payment_gateway.py --mode <modular|fused> --out <dir>
"""

from __future__ import annotations

import argparse
import os
import struct
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Tuple


# ---------------------------------------------------------------------------
# RV64I bit-exact instruction encoder (matches WrelaCore.Isa.Rv64.encode)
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
    assert -2048 <= imm <= 2047 or 0 <= imm <= 4095, f"invalid I-type imm: {imm}"
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    assert -2048 <= imm <= 2047, f"invalid S-type imm: {imm}"
    u = imm & 0xFFF
    hi7 = (u >> 5) & 0x7F
    lo5 = u & 0x1F
    return (
        (hi7 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (lo5 << 7)
        | (opcode & 0x7F)
    )


def enc_b(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x63) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"invalid B-type imm: {imm}"
    u = imm & 0x1FFF
    b12 = (u >> 12) & 0x1
    b10_5 = (u >> 5) & 0x3F
    b4_1 = (u >> 1) & 0xF
    b11 = (u >> 11) & 0x1
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | (opcode & 0x7F)
    )


def enc_u(imm20: int, rd: int, opcode: int = 0x37) -> int:
    assert 0 <= imm20 < (1 << 20), f"invalid U-type imm: {imm20}"
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"invalid J-type imm: {imm}"
    u = imm & 0x1FFFFF
    b20 = (u >> 20) & 0x1
    b10_1 = (u >> 1) & 0x3FF
    b11 = (u >> 11) & 0x1
    b19_12 = (u >> 12) & 0xFF
    return (
        (b20 << 31)
        | (b10_1 << 21)
        | (b11 << 20)
        | (b19_12 << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x1, rd, 0x33)
def SRL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x5, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13)
def LUI(rd: int, imm20: int) -> int: return enc_u(imm20, rd, 0x37)

def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)

def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x7)

def JAL(rd: int, imm: int) -> int: return enc_j(imm, rd)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)


# ---------------------------------------------------------------------------
# CostBound helper (matches WrelaCore.Constitution.CostBound)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ConstCostBound:
    alu: int
    mem: int
    branch: int
    mul_div: int = 0

    def to_csv8(self) -> str:
        return f"0,{self.alu},0,{self.mem},0,{self.branch},0,{self.mul_div}"

    def to_lean_literal(self) -> str:
        def ax(c: int) -> str:
            return f"{{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {c} }}"
        return (
            f"{{ alu := {ax(self.alu)}, mem := {ax(self.mem)}, "
            f"branch := {ax(self.branch)}, mulDiv := {ax(self.mul_div)} }}"
        )


def fmt_words_lean(words: List[int]) -> str:
    return "[" + ", ".join(f"0x{w:08x}#32" for w in words) + "]"


def _decode_rv64i_word_to_allbase_proof(w: int) -> str:
    """Decode an emitted base RV64I 32-bit word into an O(1) Lean proof term of
    `(decode w).isSome = true` via `isBaseWord_encode` (avoiding kernel WHNF `decode`)."""
    w &= 0xFFFFFFFF
    op = w & 0x7F
    rd = (w >> 7) & 0x1F
    f3 = (w >> 12) & 0x7
    rs1 = (w >> 15) & 0x1F
    rs2 = (w >> 20) & 0x1F
    f7 = (w >> 25) & 0x7F
    imm12 = (w >> 20) & 0xFFF

    if op == 0x33:
        r_map = {
            (0x00, 0): "ADD", (0x20, 0): "SUB", (0x00, 1): "SLL",
            (0x00, 5): "SRL", (0x00, 6): "OR", (0x00, 7): "AND",
        }
        nm = r_map.get((f7, f3))
        if nm:
            return f"isBaseWord_encode (.{nm} .x{rd} .x{rs1} .x{rs2}) trivial"
    elif op == 0x13:
        if f3 == 1 and ((w >> 26) & 0x3F) == 0:
            sh = (w >> 20) & 0x3F
            return f"isBaseWord_encode (.SLLI .x{rd} .x{rs1} {sh}#6) trivial"
        if f3 == 5 and ((w >> 26) & 0x3F) == 0:
            sh = (w >> 20) & 0x3F
            return f"isBaseWord_encode (.SRLI .x{rd} .x{rs1} {sh}#6) trivial"
        i_map = {0: "ADDI", 4: "XORI", 7: "ANDI"}
        nm = i_map.get(f3)
        if nm:
            return f"isBaseWord_encode (.{nm} .x{rd} .x{rs1} {imm12}#12) trivial"
    elif op == 0x37:
        return f"isBaseWord_encode (.LUI .x{rd} {(w >> 12) & 0xFFFFF}#20) trivial"
    elif op == 0x03 and f3 == 3:
        return f"isBaseWord_encode (.LD .x{rd} .x{rs1} {imm12}#12) trivial"
    elif op == 0x23 and f3 == 3:
        simm = (((w >> 25) & 0x7F) << 5) | ((w >> 7) & 0x1F)
        return f"isBaseWord_encode (.SD .x{rs1} .x{rs2} {simm}#12) trivial"
    elif op == 0x63:
        b_map = {0: "BEQ", 1: "BNE", 6: "BLTU", 7: "BGEU"}
        nm = b_map.get(f3)
        bimm = (
            (((w >> 31) & 1) << 12)
            | (((w >> 7) & 1) << 11)
            | (((w >> 25) & 0x3F) << 5)
            | (((w >> 8) & 0xF) << 1)
        )
        if nm:
            return f"isBaseWord_encode (.{nm} .x{rs1} .x{rs2} {bimm}#13) rfl"
    elif op == 0x6F:
        jimm = (
            (((w >> 31) & 1) << 20)
            | (((w >> 12) & 0xFF) << 12)
            | (((w >> 20) & 1) << 11)
            | (((w >> 21) & 0x3FF) << 1)
        )
        return f"isBaseWord_encode (.JAL .x{rd} {jimm}#21) rfl"
    elif op == 0x67 and f3 == 0:
        return f"isBaseWord_encode (.JALR .x{rd} .x{rs1} {imm12}#12) trivial"
    raise RuntimeError(f"cannot emit fast allBase proof for instruction word 0x{w:08x}")


def _emit_allbase_and_noseed_block(def_name: str, words: List[int]) -> str:
    """Emit O(n) kernel-light `<def_name>_allBase` and `<def_name>_noSeed` proofs."""
    lines = [
        f"private theorem {def_name}_allBase : ∀ w ∈ {def_name}, (decode w).isSome = true := by",
        f"  unfold {def_name}",
    ]
    for w in words:
        lines.append(f"  refine forall_mem_cons ({_decode_rv64i_word_to_allbase_proof(w)}) ?_")
    lines.extend([
        "  exact forall_mem_nil",
        "",
        f"private theorem {def_name}_noSeed : ∀ w ∈ {def_name}, isSeedWord w = false :=",
        f"  fun w hw => isSeedWord_of_isBaseWord ({def_name}_allBase w hw)",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Tiny label-resolving assembler (returns words + label word indices)
# ---------------------------------------------------------------------------

class Asm:
    def __init__(self) -> None:
        self.items: List[Tuple[str, tuple]] = []
        self.labels: Dict[str, int] = {}

    def label(self, name: str) -> None:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.items)

    def raw(self, word: int) -> None:
        self.items.append(("raw", (word,)))

    def br(self, kind: str, rs1: int, rs2: int, target: str) -> None:
        self.items.append(("br", (kind, rs1, rs2, target)))

    def jal(self, rd: int, target: str) -> None:
        self.items.append(("jal", (rd, target)))

    def assemble(self) -> Tuple[List[int], Dict[str, int]]:
        out: List[int] = []
        br_fn = {"BEQ": BEQ, "BNE": BNE, "BLTU": BLTU, "BGEU": BGEU}
        for idx, (tag, payload) in enumerate(self.items):
            if tag == "raw":
                out.append(payload[0])
            elif tag == "br":
                kind, rs1, rs2, target = payload
                off = (self.labels[target] - idx) * 4
                out.append(br_fn[kind](rs1, rs2, off))
            elif tag == "jal":
                rd, target = payload
                off = (self.labels[target] - idx) * 4
                out.append(JAL(rd, off))
            else:
                raise ValueError(tag)
        # Constitutional check: zero ECALL/SYSTEM (opcode 0x73) instructions
        for w in out:
            assert (w & 0x7F) != 0x73, f"forbidden SYSTEM/ECALL opcode in 0x{w:08x}"
        assert len(out) <= 1020, f"binary exceeds 1020 words: {len(out)}"
        return out, dict(self.labels)


# ---------------------------------------------------------------------------
# Child 0: gw_seats relocatable RV64I binary (68 words, 272 bytes)
# ---------------------------------------------------------------------------

def build_gw_seats() -> Tuple[List[int], ConstCostBound]:
    a = Asm()
    # 0: taken = *inBase
    a.raw(LD(5, 10, 0))
    # 1: if cmd != 0 goto chk_rel
    a.br("BNE", 12, 0, "chk_rel")
    # === reserve (cmd == 0) ===
    a.raw(XORI(6, 5, -1))        # 2: inv = ~~~taken
    a.br("BEQ", 6, 0, "reject")  # 3: if inv == 0 goto reject
    a.raw(ADDI(11, 0, 0))        # 4: s = 0
    # 6-stage binary-search ctz(inv) -> x11
    for stage_k, sh_hi in [(32, 32), (16, 48), (8, 56), (4, 60), (2, 62), (1, 63)]:
        a.raw(SLLI(28, 6, sh_hi))
        a.raw(BNE(28, 0, 12))
        a.raw(SRLI(6, 6, stage_k))
        a.raw(ADDI(11, 11, stage_k))
    # Commit reserve (words 29..40)
    a.raw(ADDI(28, 0, 1))        # 29
    a.raw(SLL(28, 28, 11))       # 30
    a.raw(OR(5, 5, 28))          # 31
    a.raw(SD(16, 5, 0))          # 32: outBase[0] = taken'
    a.raw(SD(17, 0, 0))          # 33: eff.tag = 0 (charge)
    a.raw(SD(17, 13, 8))         # 34: eff.arg0 = buyer (a0)
    a.raw(ADDI(7, 0, 10))        # 35
    a.raw(SD(17, 7, 16))         # 36: eff.arg1 = 10
    a.raw(SD(17, 0, 24))         # 37: eff.arg2 = 0
    a.raw(ADDI(10, 0, 0))        # 38: status = 0
    a.raw(ADDI(12, 0, 1))        # 39: effect_count = 1
    a.raw(JALR(0, 1, 0))         # 40: return to haltAddr

    # === release (cmd == 1) ===
    a.label("chk_rel")           # 41
    a.raw(ADDI(7, 0, 1))         # 41
    a.br("BNE", 12, 7, "reject") # 42: if cmd != 1 goto reject
    a.raw(ADDI(7, 0, 64))        # 43
    a.br("BGEU", 13, 7, "reject")# 44: if s >= 64 goto reject
    a.raw(SRL(28, 5, 13))        # 45
    a.raw(ANDI(28, 28, 1))       # 46
    a.br("BEQ", 28, 0, "reject") # 47: if bit(taken, s) == 0 goto reject
    a.raw(ADDI(28, 0, 1))        # 48
    a.raw(SLL(28, 28, 13))       # 49
    a.raw(XORI(28, 28, -1))      # 50
    a.raw(AND(5, 5, 28))         # 51
    a.raw(SD(16, 5, 0))          # 52: outBase[0] = taken'
    a.raw(ADDI(7, 0, 1))         # 53: tag = 1 (refund)
    a.raw(SD(17, 7, 0))          # 54: eff.tag = 1
    a.raw(SD(17, 14, 8))         # 55: eff.arg0 = buyer (a1)
    a.raw(ADDI(7, 0, 10))        # 56
    a.raw(SD(17, 7, 16))         # 57: eff.arg1 = 10
    a.raw(SD(17, 0, 24))         # 58: eff.arg2 = 0
    a.raw(ADDI(10, 0, 0))        # 59: status = 0
    a.raw(ADDI(11, 0, 0))        # 60: reply = 0
    a.raw(ADDI(12, 0, 1))        # 61: effect_count = 1
    a.raw(JALR(0, 1, 0))         # 62: return

    # === reject ===
    a.label("reject")            # 63
    a.raw(SD(16, 5, 0))          # 63: outBase[0] = taken
    a.raw(ADDI(10, 0, 1))        # 64: status = 1
    a.raw(ADDI(11, 0, 0))        # 65: reply = 0
    a.raw(ADDI(12, 0, 0))        # 66: effect_count = 0
    a.raw(JALR(0, 1, 0))         # 67: return

    words, labels = a.assemble()
    assert len(words) == 68 and labels["chk_rel"] == 41 and labels["reject"] == 63
    return words, ConstCostBound(alu=26, mem=6, branch=9, mul_div=0)


# ---------------------------------------------------------------------------
# Child 1: gw_ledger relocatable RV64I binary (48 words, 192 bytes)
# ---------------------------------------------------------------------------

def build_gw_ledger() -> Tuple[List[int], ConstCostBound]:
    a = Asm()
    # 0..7: copy inBase[0..3] -> outBase[0..3], keeping bal[1] in x6
    a.raw(LD(5, 10, 0))          # 0
    a.raw(LD(6, 10, 8))          # 1: bal1
    a.raw(LD(7, 10, 16))         # 2
    a.raw(LD(28, 10, 24))        # 3
    a.raw(SD(16, 5, 0))          # 4
    a.raw(SD(16, 6, 8))          # 5
    a.raw(SD(16, 7, 16))         # 6
    a.raw(SD(16, 28, 24))        # 7

    # 8..11: check buyer < 4 && buyer != 1
    a.raw(ADDI(29, 0, 4))        # 8
    a.br("BGEU", 13, 29, "reject") # 9
    a.raw(ADDI(29, 0, 1))        # 10 (keep x29 = 1!)
    a.br("BEQ", 13, 29, "reject")  # 11

    # 12..15: load bal[buyer] into x5, compute outBase + 8*buyer in x31
    a.raw(SLLI(28, 13, 3))       # 12
    a.raw(ADD(30, 10, 28))       # 13
    a.raw(LD(5, 30, 0))          # 14: bal_buyer
    a.raw(ADD(31, 16, 28))       # 15: outBase + 8*buyer

    # 16: dispatch cmd
    a.br("BNE", 12, 0, "chk_ref")# 16

    # === debit_to_treasury (cmd == 0) ===
    a.br("BLTU", 5, 14, "reject")# 17: if bal_buyer < amt goto reject
    a.raw(ADD(7, 6, 14))         # 18: new_bal1 = bal1 + amt
    a.br("BLTU", 7, 6, "reject") # 19: if new_bal1 < bal1 goto reject
    a.raw(SUB(11, 5, 14))        # 20: new_bal_buyer = bal_buyer - amt (reply)
    a.raw(SD(31, 11, 0))         # 21: out[buyer] = new_bal_buyer
    a.raw(SD(16, 7, 8))          # 22: out[1] = new_bal1
    a.raw(SD(17, 0, 0))          # 23: eff.tag = 0 (receipt)
    a.raw(SD(17, 13, 8))         # 24: eff.arg0 = buyer
    a.raw(SD(17, 11, 16))        # 25: eff.arg1 = new_bal_buyer
    a.raw(SD(17, 0, 24))         # 26: eff.arg2 = 0
    a.raw(ADDI(10, 0, 0))        # 27: status = 0
    a.raw(ADDI(12, 0, 1))        # 28: effect_count = 1
    a.raw(JALR(0, 1, 0))         # 29: return

    # === refund_from_treasury (cmd == 1) ===
    a.label("chk_ref")           # 30
    a.br("BNE", 12, 29, "reject")# 30: if cmd != 1 goto reject (x29 == 1)
    a.br("BLTU", 6, 14, "reject")# 31: if bal1 < amt goto reject
    a.raw(ADD(11, 5, 14))        # 32: new_bal_buyer = bal_buyer + amt (reply)
    a.br("BLTU", 11, 5, "reject")# 33: if new_bal_buyer < bal_buyer goto reject
    a.raw(SUB(7, 6, 14))         # 34: new_bal1 = bal1 - amt
    a.raw(SD(16, 7, 8))          # 35: out[1] = new_bal1
    a.raw(SD(31, 11, 0))         # 36: out[buyer] = new_bal_buyer
    a.raw(SD(17, 0, 0))          # 37: eff.tag = 0 (receipt)
    a.raw(SD(17, 13, 8))         # 38: eff.arg0 = buyer
    a.raw(SD(17, 11, 16))        # 39: eff.arg1 = new_bal_buyer
    a.raw(SD(17, 0, 24))         # 40: eff.arg2 = 0
    a.raw(ADDI(10, 0, 0))        # 41: status = 0
    a.raw(ADDI(12, 0, 1))        # 42: effect_count = 1
    a.raw(JALR(0, 1, 0))         # 43: return

    # === reject ===
    a.label("reject")            # 44
    a.raw(ADDI(10, 0, 1))        # 44: status = 1
    a.raw(ADDI(11, 0, 0))        # 45: reply = 0
    a.raw(ADDI(12, 0, 0))        # 46: effect_count = 0
    a.raw(JALR(0, 1, 0))         # 47: return

    words, labels = a.assemble()
    assert len(words) == 48 and labels["chk_ref"] == 30 and labels["reject"] == 44
    return words, ConstCostBound(alu=9, mem=15, branch=7, mul_div=0)


# ---------------------------------------------------------------------------
# Mode A (modular): Router shim + embedded gw_seats + embedded gw_ledger
# ---------------------------------------------------------------------------

def build_modular() -> Tuple[List[int], ConstCostBound, Dict[str, int]]:
    seats_words, seats_bound = build_gw_seats()
    ledger_words, ledger_bound = build_gw_ledger()

    a = Asm()
    # === Prologue (0..13): save host ra, copy taken -> seatsFrame.inBase, set ABI regs, call gw_seats ===
    a.raw(LUI(5, 0x4000A))          # 0:  x5 = 0x4000a000 (ROUTER_SAVE)
    a.raw(SD(5, 1, 0))              # 1:  [0x4000a000] = host ra
    a.raw(LD(6, 10, 0))             # 2:  x6 = IN_BASE[0] = taken
    a.raw(LUI(10, 0x40008))         # 3:  x10 = 0x40008000 (seatsFrame.inBase)
    a.raw(SD(10, 6, 0))             # 4:  seatsFrame.inBase[0] = taken
    a.raw(LUI(2, 0x40009))          # 5:  x2 = 0x40009000
    a.raw(ADDI(2, 2, -16))          # 6:  x2 = 0x40008ff0 (seatsFrame.spInit)
    a.raw(ADDI(11, 0, 1))           # 7:  x11 = 1
    a.raw(ADDI(15, 0, 0))           # 8:  x15 = 0
    a.raw(ADDI(16, 10, 256))        # 9:  x16 = 0x40008100 (seatsFrame.outBase)
    a.raw(ADDI(17, 10, 512))        # 10: x17 = 0x40008200 (seatsFrame.effectBase)
    a.raw(ADDI(5, 0, 0))            # 11: clear x5
    a.raw(ADDI(6, 0, 0))            # 12: clear x6
    a.jal(1, "gw_seats_entry")      # 13: call gw_seats (x1 := seats_ret)

    # === seats_ret (14..58): check status, route effect -> gw_ledger ===
    a.label("seats_ret")            # 14
    a.br("BNE", 10, 0, "rollback")  # 14: if seats rejected goto rollback
    a.raw(LUI(5, 0x4000A))          # 15: ROUTER_SAVE
    a.raw(SD(5, 11, 8))             # 16: [0x4000a008] = seats_reply
    a.raw(LUI(5, 0x40000))          # 17: IN_BASE
    a.raw(LUI(10, 0x40009))         # 18: ledgerFrame.inBase
    a.raw(LD(6, 5, 8))              # 19: bal0
    a.raw(SD(10, 6, 0))             # 20: ledger.in[0]
    a.raw(LD(6, 5, 16))             # 21: bal1
    a.raw(SD(10, 6, 8))             # 22: ledger.in[1]
    a.raw(LD(6, 5, 24))             # 23: bal2
    a.raw(SD(10, 6, 16))            # 24: ledger.in[2]
    a.raw(LD(6, 5, 32))             # 25: bal3
    a.raw(SD(10, 6, 24))            # 26: ledger.in[3]
    a.raw(LUI(5, 0x40008))          # 27: 0x40008000
    a.raw(LD(12, 5, 512))           # 28: eff.tag -> ledger cmd
    a.raw(LD(13, 5, 520))           # 29: eff.arg0 -> buyer
    a.raw(LD(14, 5, 528))           # 30: eff.arg1 -> amt (10)
    a.raw(LUI(2, 0x4000A))          # 31: 0x4000a000
    a.raw(ADDI(2, 2, -16))          # 32: 0x40009ff0 (ledgerFrame.spInit)
    a.raw(ADDI(11, 0, 4))           # 33: 4
    a.raw(ADDI(15, 0, 0))           # 34: 0
    a.raw(ADDI(16, 10, 256))        # 35: 0x40009100 (ledgerFrame.outBase)
    a.raw(ADDI(17, 10, 512))        # 36: 0x40009200 (ledgerFrame.effectBase)
    # 37..57: zero all 21 non-ABI registers so sHost.regs == initMachineRegsAt ledgerFrame ...
    for r in [3, 4, 5, 6, 7, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]:
        a.raw(ADDI(r, 0, 0))
    a.jal(1, "gw_ledger_entry")     # 58: call gw_ledger (x1 := ledger_ret)

    # === ledger_ret (59..87): check status, commit both frames + exposed receipt ===
    a.label("ledger_ret")           # 59
    a.br("BNE", 10, 0, "rollback")  # 59: if ledger rejected goto rollback
    a.raw(LUI(5, 0x40008))          # 60: 0x40008000
    a.raw(LUI(16, 0x40004))         # 61: OUT_BASE
    a.raw(LD(6, 5, 256))            # 62: seats.out[0] = taken'
    a.raw(SD(16, 6, 0))             # 63: OUT_BASE[0] = taken'
    a.raw(LUI(5, 0x40009))          # 64: 0x40009000
    a.raw(LD(6, 5, 256))            # 65: ledger.out[0]
    a.raw(SD(16, 6, 8))             # 66: OUT_BASE[1]
    a.raw(LD(6, 5, 264))            # 67: ledger.out[1]
    a.raw(SD(16, 6, 16))            # 68: OUT_BASE[2]
    a.raw(LD(6, 5, 272))            # 69: ledger.out[2]
    a.raw(SD(16, 6, 24))            # 70: OUT_BASE[3]
    a.raw(LD(6, 5, 280))            # 71: ledger.out[3]
    a.raw(SD(16, 6, 32))            # 72: OUT_BASE[4]
    a.raw(LUI(17, 0x40006))         # 73: EFFECT_BASE
    a.raw(LD(6, 5, 512))            # 74: ledger.eff.tag (= 0)
    a.raw(SD(17, 6, 0))             # 75: EFFECT_BASE[0]
    a.raw(LD(6, 5, 520))            # 76: ledger.eff.arg0 (= buyer)
    a.raw(SD(17, 6, 8))             # 77: EFFECT_BASE[1]
    a.raw(LD(6, 5, 528))            # 78: ledger.eff.arg1 (= new_bal)
    a.raw(SD(17, 6, 16))            # 79: EFFECT_BASE[2]
    a.raw(LD(6, 5, 536))            # 80: ledger.eff.arg2 (= 0)
    a.raw(SD(17, 6, 24))            # 81: EFFECT_BASE[3]
    a.raw(LUI(5, 0x4000A))          # 82: ROUTER_SAVE
    a.raw(LD(1, 5, 0))              # 83: restore host ra
    a.raw(LD(11, 5, 8))             # 84: restore seats_reply
    a.raw(ADDI(10, 0, 0))           # 85: status = 0
    a.raw(ADDI(12, 0, 1))           # 86: effect_count = 1
    a.raw(JALR(0, 1, 0))            # 87: return to host HALT_ADDR

    # === rollback (88..105): copy original IN_BASE[0..4] -> OUT_BASE[0..4], return (1, 0, 0) ===
    a.label("rollback")             # 88
    a.raw(LUI(5, 0x40000))          # 88: IN_BASE
    a.raw(LUI(16, 0x40004))         # 89: OUT_BASE
    a.raw(LD(6, 5, 0))              # 90
    a.raw(SD(16, 6, 0))             # 91
    a.raw(LD(6, 5, 8))              # 92
    a.raw(SD(16, 6, 8))             # 93
    a.raw(LD(6, 5, 16))             # 94
    a.raw(SD(16, 6, 16))            # 95
    a.raw(LD(6, 5, 24))             # 96
    a.raw(SD(16, 6, 24))            # 97
    a.raw(LD(6, 5, 32))             # 98
    a.raw(SD(16, 6, 32))            # 99
    a.raw(LUI(5, 0x4000A))          # 100: ROUTER_SAVE
    a.raw(LD(1, 5, 0))              # 101: restore host ra
    a.raw(ADDI(10, 0, 1))           # 102: status = 1
    a.raw(ADDI(11, 0, 0))           # 103: reply = 0
    a.raw(ADDI(12, 0, 0))           # 104: effect_count = 0
    a.raw(JALR(0, 1, 0))            # 105: return to host HALT_ADDR

    # === Embedded independently assembled child binaries ===
    a.label("gw_seats_entry")       # 106
    for w in seats_words:
        a.raw(w)
    a.label("gw_ledger_entry")      # 174
    for w in ledger_words:
        a.raw(w)

    words, labels = a.assemble()
    assert labels["seats_ret"] == 14
    assert labels["ledger_ret"] == 59
    assert labels["rollback"] == 88
    assert labels["gw_seats_entry"] == 106
    assert labels["gw_ledger_entry"] == 174
    assert len(words) == 222
    # Cost: prologue(10,3,1) + seats(26,6,9) + mid(31,12,2) + ledger(9,15,7) + commit(7,20,2)
    # Wait: let's check exact counts:
    # Prologue (0..13):
    #   ALU: 0(LUI), 3(LUI), 5(LUI), 6(ADDI), 7(ADDI), 8(ADDI), 9(ADDI), 10(ADDI), 11(ADDI), 12(ADDI) = 10 ALU
    #   MEM: 1(SD), 2(LD), 4(SD) = 3 MEM
    #   BR:  13(JAL) = 1 BR
    # Mid (14..58):
    #   ALU: 15,17,18,27,31,32,33,34,35,36 (10) + 21 zeros (37..57) = 31 ALU
    #   MEM: 16(SD), 19..26(8), 28..30(3) = 12 MEM
    #   BR:  14(BNE), 58(JAL) = 2 BR
    # Commit (59..87):
    #   ALU: 60,61,64,73,82,85,86 = 7 ALU
    #   MEM: 62..63(2), 65..72(8), 74..81(8), 83..84(2) = 20 MEM
    #   BR:  59(BNE), 87(JALR) = 2 BR
    # Rollback (88..105):
    #   ALU: 88,89,100,102,103,104 = 6 ALU
    #   MEM: 90..99(10), 101(1) = 11 MEM
    #   BR:  105(JALR) = 1 BR
    # Worst-case total:
    #   ALU = 10 + 26 + 31 + 9 + 7 = 83
    #   MEM = 3 + 6 + 12 + 15 + 20 = 56
    #   BR  = 1 + 9 + 2 + 7 + 2 = 21
    #   MD  = 0
    bound = ConstCostBound(
        alu=10 + seats_bound.alu + 31 + ledger_bound.alu + 7,
        mem=3 + seats_bound.mem + 12 + ledger_bound.mem + 20,
        branch=1 + seats_bound.branch + 2 + ledger_bound.branch + 2,
        mul_div=0,
    )
    assert bound == ConstCostBound(alu=83, mem=56, branch=21, mul_div=0)
    return words, bound, labels


# ---------------------------------------------------------------------------
# Mode B (fused): Zero-copy monolithic RV64I binary (101 words, 404 bytes)
# ---------------------------------------------------------------------------

def build_fused() -> Tuple[List[int], ConstCostBound, Dict[str, int]]:
    a = Asm()
    # 0..9: copy IN_BASE[0..4] -> OUT_BASE[0..4], keep taken in x5 and bal[1] in x6
    a.raw(LD(5, 10, 0))             # 0: taken
    a.raw(LD(28, 10, 8))            # 1: bal0
    a.raw(LD(6, 10, 16))            # 2: bal1
    a.raw(LD(29, 10, 24))           # 3: bal2
    a.raw(LD(30, 10, 32))           # 4: bal3
    a.raw(SD(16, 5, 0))             # 5: OUT[0] = taken
    a.raw(SD(16, 28, 8))            # 6: OUT[1] = bal0
    a.raw(SD(16, 6, 16))            # 7: OUT[2] = bal1
    a.raw(SD(16, 29, 24))           # 8: OUT[3] = bal2
    a.raw(SD(16, 30, 32))           # 9: OUT[4] = bal3

    a.br("BNE", 12, 0, "chk_cancel")# 10: if cmd != 0 goto chk_cancel

    # === book(buyer = x13) (cmd == 0) ===
    a.raw(XORI(7, 5, -1))           # 11: inv = ~~~taken
    a.br("BEQ", 7, 0, "reject")     # 12: if inv == 0 goto reject
    a.raw(ADDI(28, 0, 4))           # 13
    a.br("BGEU", 13, 28, "reject")  # 14: if buyer >= 4 goto reject
    a.raw(ADDI(28, 0, 1))           # 15
    a.br("BEQ", 13, 28, "reject")   # 16: if buyer == 1 goto reject
    a.raw(SLLI(27, 13, 3))          # 17: x27 = 8 * buyer (preserved across ctz!)
    a.raw(ADD(29, 10, 27))          # 18: IN_BASE + 8*buyer
    a.raw(LD(30, 29, 8))            # 19: bal_buyer = IN_BASE[1 + buyer]
    a.raw(ADDI(31, 0, 10))          # 20: amt = 10
    a.br("BLTU", 30, 31, "reject")  # 21: if bal_buyer < 10 goto reject
    a.raw(ADD(29, 6, 31))           # 22: new_bal1 = bal1 + 10
    a.br("BLTU", 29, 6, "reject")   # 23: if new_bal1 < bal1 goto reject
    # 6-stage binary-search ctz(inv) -> x11
    a.raw(ADDI(11, 0, 0))           # 24: s = 0
    for stage_k, sh_hi in [(32, 32), (16, 48), (8, 56), (4, 60), (2, 62), (1, 63)]:
        a.raw(SLLI(28, 7, sh_hi))
        a.raw(BNE(28, 0, 12))
        a.raw(SRLI(7, 7, stage_k))
        a.raw(ADDI(11, 11, stage_k))
    # Commit directly to OUT_BASE & EFFECT_BASE (words 49..63)
    a.raw(ADDI(28, 0, 1))           # 49
    a.raw(SLL(28, 28, 11))          # 50: 1 << s
    a.raw(OR(5, 5, 28))             # 51: taken' = taken | (1 << s)
    a.raw(SD(16, 5, 0))             # 52: OUT[0] = taken'
    a.raw(SUB(30, 30, 31))          # 53: new_bal_buyer = bal_buyer - 10
    a.raw(ADD(28, 16, 27))          # 54: OUT_BASE + 8*buyer
    a.raw(SD(28, 30, 8))            # 55: OUT[1 + buyer] = new_bal_buyer
    a.raw(SD(16, 29, 16))           # 56: OUT[2] = new_bal1
    a.raw(SD(17, 0, 0))             # 57: EFF[0] = 0 (payment_receipt)
    a.raw(SD(17, 13, 8))            # 58: EFF[1] = buyer
    a.raw(SD(17, 30, 16))           # 59: EFF[2] = new_bal_buyer
    a.raw(SD(17, 0, 24))            # 60: EFF[3] = 0
    a.raw(ADDI(10, 0, 0))           # 61: status = 0
    a.raw(ADDI(12, 0, 1))           # 62: effect_count = 1
    a.raw(JALR(0, 1, 0))            # 63: return

    # === cancel(s = x13, buyer = x14) (cmd == 1) ===
    a.label("chk_cancel")           # 64
    a.raw(ADDI(28, 0, 1))           # 64 (keep x28 = 1!)
    a.br("BNE", 12, 28, "reject")   # 65: if cmd != 1 goto reject
    a.raw(ADDI(29, 0, 64))          # 66
    a.br("BGEU", 13, 29, "reject")  # 67: if s >= 64 goto reject
    a.raw(SRL(29, 5, 13))           # 68
    a.raw(ANDI(29, 29, 1))          # 69
    a.br("BEQ", 29, 0, "reject")    # 70: if bit(taken, s) == 0 goto reject
    a.raw(ADDI(29, 0, 4))           # 71
    a.br("BGEU", 14, 29, "reject")  # 72: if buyer >= 4 goto reject
    a.br("BEQ", 14, 28, "reject")   # 73: if buyer == 1 goto reject
    a.raw(ADDI(31, 0, 10))          # 74: amt = 10
    a.br("BLTU", 6, 31, "reject")   # 75: if bal1 < 10 goto reject
    a.raw(SLLI(29, 14, 3))          # 76: 8 * buyer
    a.raw(ADD(30, 10, 29))          # 77: IN_BASE + 8*buyer
    a.raw(LD(30, 30, 8))            # 78: bal_buyer
    a.raw(ADD(7, 30, 31))           # 79: new_bal_buyer = bal_buyer + 10
    a.br("BLTU", 7, 30, "reject")   # 80: if new_bal_buyer < bal_buyer goto reject
    a.raw(SLL(28, 28, 13))          # 81: 1 << s (x28 was 1!)
    a.raw(XORI(28, 28, -1))         # 82: ~(1 << s)
    a.raw(AND(5, 5, 28))            # 83: taken' = taken & ~(1 << s)
    a.raw(SD(16, 5, 0))             # 84: OUT[0] = taken'
    a.raw(SUB(6, 6, 31))            # 85: new_bal1 = bal1 - 10
    a.raw(SD(16, 6, 16))            # 86: OUT[2] = new_bal1
    a.raw(ADD(29, 16, 29))          # 87: OUT_BASE + 8*buyer
    a.raw(SD(29, 7, 8))             # 88: OUT[1 + buyer] = new_bal_buyer
    a.raw(SD(17, 0, 0))             # 89: EFF[0] = 0
    a.raw(SD(17, 14, 8))            # 90: EFF[1] = buyer
    a.raw(SD(17, 7, 16))            # 91: EFF[2] = new_bal_buyer
    a.raw(SD(17, 0, 24))            # 92: EFF[3] = 0
    a.raw(ADDI(10, 0, 0))           # 93: status = 0
    a.raw(ADDI(11, 0, 0))           # 94: reply = 0
    a.raw(ADDI(12, 0, 1))           # 95: effect_count = 1
    a.raw(JALR(0, 1, 0))            # 96: return

    # === reject (97..100) ===
    a.label("reject")               # 97
    a.raw(ADDI(10, 0, 1))           # 97: status = 1
    a.raw(ADDI(11, 0, 0))           # 98: reply = 0
    a.raw(ADDI(12, 0, 0))           # 99: effect_count = 0
    a.raw(JALR(0, 1, 0))            # 100: return

    words, labels = a.assemble()
    assert len(words) == 101 and labels["chk_cancel"] == 64 and labels["reject"] == 97
    bound = ConstCostBound(alu=33, mem=18, branch=13, mul_div=0)
    return words, bound, labels


# ---------------------------------------------------------------------------
# Built-in RV64I interpreter for self-verification of exact execution & cost
# ---------------------------------------------------------------------------

def _sext(val: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    return ((val & ((1 << bits) - 1)) ^ sign) - sign


def simulate_rv64i(
    words: List[int],
    st: List[int],
    cmd: int,
    a0: int,
    a1: int,
    a2: int = 0,
    max_steps: int = 512,
) -> Tuple[int, int, List[int], List[Tuple[int, int, int, int]], Tuple[int, int, int, int]]:
    MASK64 = (1 << 64) - 1
    CODE_BASE = 0x80000000
    HALT_ADDR = 0x80001000
    IN_BASE = 0x40000000
    OUT_BASE = 0x40004000
    EFFECT_BASE = 0x40006000
    INIT_SP = 0x4000FFF0

    regs = [0] * 32
    regs[1] = HALT_ADDR
    regs[2] = INIT_SP
    regs[10] = IN_BASE
    regs[11] = len(st)
    regs[12] = cmd & MASK64
    regs[13] = a0 & MASK64
    regs[14] = a1 & MASK64
    regs[15] = a2 & MASK64
    regs[16] = OUT_BASE
    regs[17] = EFFECT_BASE

    mem: Dict[int, int] = {}
    for idx, w in enumerate(st):
        for b in range(8):
            mem[IN_BASE + 8 * idx + b] = ((w & MASK64) >> (8 * b)) & 0xFF

    def rd_dw(addr: int) -> int:
        assert 0x40000000 <= addr and addr + 8 <= 0x40010000 and addr % 8 == 0, f"bad LD {hex(addr)}"
        return sum(mem.get(addr + b, 0) << (8 * b) for b in range(8))

    def wr_dw(addr: int, val: int) -> None:
        assert 0x40000000 <= addr and addr + 8 <= 0x40010000 and addr % 8 == 0, f"bad SD {hex(addr)}"
        for b in range(8):
            mem[addr + b] = ((val & MASK64) >> (8 * b)) & 0xFF

    pc = CODE_BASE
    alu = mem_c = br = md = 0
    for _ in range(max_steps):
        if pc == HALT_ADDR:
            break
        off = pc - CODE_BASE
        assert off % 4 == 0 and 0 <= off // 4 < len(words), f"bad PC {hex(pc)}"
        w = words[off // 4]
        op = w & 0x7F
        rd = (w >> 7) & 0x1F
        f3 = (w >> 12) & 0x7
        rs1 = (w >> 15) & 0x1F
        rs2 = (w >> 20) & 0x1F
        f7 = (w >> 25) & 0x7F

        def set_r(r: int, v: int) -> None:
            if r != 0:
                regs[r] = v & MASK64

        if op == 0x33:
            alu += 1
            v1, v2 = regs[rs1], regs[rs2]
            if f3 == 0x0 and f7 == 0x00:
                set_r(rd, v1 + v2)
            elif f3 == 0x0 and f7 == 0x20:
                set_r(rd, v1 - v2)
            elif f3 == 0x1 and f7 == 0x00:
                set_r(rd, v1 << (v2 & 63))
            elif f3 == 0x5 and f7 == 0x00:
                set_r(rd, v1 >> (v2 & 63))
            elif f3 == 0x6 and f7 == 0x00:
                set_r(rd, v1 | v2)
            elif f3 == 0x7 and f7 == 0x00:
                set_r(rd, v1 & v2)
            else:
                raise NotImplementedError(hex(w))
            pc += 4
        elif op == 0x13:
            alu += 1
            imm = _sext((w >> 20) & 0xFFF, 12)
            shamt = (w >> 20) & 0x3F
            v1 = regs[rs1]
            if f3 == 0x0:
                set_r(rd, v1 + imm)
            elif f3 == 0x4:
                set_r(rd, v1 ^ (imm & MASK64))
            elif f3 == 0x7:
                set_r(rd, v1 & (imm & MASK64))
            elif f3 == 0x1:
                set_r(rd, v1 << shamt)
            elif f3 == 0x5:
                set_r(rd, v1 >> shamt)
            else:
                raise NotImplementedError(hex(w))
            pc += 4
        elif op == 0x37:
            alu += 1
            imm32 = w & 0xFFFFF000
            set_r(rd, _sext(imm32, 32))
            pc += 4
        elif op == 0x03 and f3 == 0x3:
            mem_c += 1
            imm = _sext((w >> 20) & 0xFFF, 12)
            set_r(rd, rd_dw((regs[rs1] + imm) & MASK64))
            pc += 4
        elif op == 0x23 and f3 == 0x3:
            mem_c += 1
            imm = _sext((((w >> 25) & 0x7F) << 5) | ((w >> 7) & 0x1F), 12)
            wr_dw((regs[rs1] + imm) & MASK64, regs[rs2])
            pc += 4
        elif op == 0x63:
            br += 1
            imm = _sext(
                (((w >> 31) & 1) << 12)
                | (((w >> 7) & 1) << 11)
                | (((w >> 25) & 0x3F) << 5)
                | (((w >> 8) & 0xF) << 1),
                13,
            )
            v1, v2 = regs[rs1], regs[rs2]
            taken = (
                (f3 == 0x0 and v1 == v2)
                or (f3 == 0x1 and v1 != v2)
                or (f3 == 0x6 and v1 < v2)
                or (f3 == 0x7 and v1 >= v2)
            )
            pc = (pc + imm) & MASK64 if taken else (pc + 4) & MASK64
        elif op == 0x6F:
            br += 1
            imm = _sext(
                (((w >> 31) & 1) << 20)
                | (((w >> 12) & 0xFF) << 12)
                | (((w >> 20) & 1) << 11)
                | (((w >> 21) & 0x3FF) << 1),
                21,
            )
            set_r(rd, pc + 4)
            pc = (pc + imm) & MASK64
        elif op == 0x67 and f3 == 0x0:
            br += 1
            imm = _sext((w >> 20) & 0xFFF, 12)
            tgt = (regs[rs1] + imm) & (MASK64 ^ 1)
            set_r(rd, pc + 4)
            pc = tgt
        else:
            raise NotImplementedError(f"unsupported instr 0x{w:08x} at {hex(pc)}")
    assert pc == HALT_ADDR, f"did not halt (pc={hex(pc)})"
    post = [rd_dw(OUT_BASE + 8 * i) for i in range(len(st))]
    eff_cnt = regs[12]
    effs = [
        (
            rd_dw(EFFECT_BASE + 32 * i),
            rd_dw(EFFECT_BASE + 32 * i + 8),
            rd_dw(EFFECT_BASE + 32 * i + 16),
            rd_dw(EFFECT_BASE + 32 * i + 24),
        )
        for i in range(eff_cnt)
    ]
    return regs[10], regs[11], post, effs, (alu, mem_c, br, md)


def self_test() -> None:
    mod_words, mod_bound, _ = build_modular()
    fus_words, fus_bound, _ = build_fused()

    cases = [
        # (st, cmd, a0, a1, expected_status, expected_reply, expected_post, expected_effs)
        ([0, 100, 0, 0, 0], 0, 0, 0, 0, 0, [1, 90, 10, 0, 0], [(0, 0, 90, 0)]),
        ([0, 100, 0, 5, 0], 0, 2, 0, 1, 0, [0, 100, 0, 5, 0], []),
        ([0, 100, 0, 50, 0], 0, 1, 0, 1, 0, [0, 100, 0, 50, 0], []),
        ([0, 100, 0, 50, 0], 0, 4, 0, 1, 0, [0, 100, 0, 50, 0], []),
        ([0xFFFFFFFFFFFFFFFF, 100, 640, 0, 0], 0, 0, 0, 1, 0, [0xFFFFFFFFFFFFFFFF, 100, 640, 0, 0], []),
        ([0x7FFFFFFFFFFFFFFF, 100, 630, 0, 0], 0, 0, 0, 0, 63, [0xFFFFFFFFFFFFFFFF, 90, 640, 0, 0], [(0, 0, 90, 0)]),
        ([1, 90, 10, 0, 0], 1, 0, 0, 0, 0, [0, 100, 0, 0, 0], [(0, 0, 100, 0)]),
        ([1, 90, 10, 0, 0], 1, 0, 1, 1, 0, [1, 90, 10, 0, 0], []),
        ([1, 90, 10, 0, 0], 1, 1, 0, 1, 0, [1, 90, 10, 0, 0], []),
        ([1, 90, 10, 0, 0], 1, 64, 0, 1, 0, [1, 90, 10, 0, 0], []),
        ([1, 0xFFFFFFFFFFFFFFFF, 10, 0, 0], 1, 0, 0, 1, 0, [1, 0xFFFFFFFFFFFFFFFF, 10, 0, 0], []),
        ([0, 100, 0, 0, 0], 2, 0, 0, 1, 0, [0, 100, 0, 0, 0], []),
    ]
    for mode_name, words, bound in [("modular", mod_words, mod_bound), ("fused", fus_words, fus_bound)]:
        max_cost = [0, 0, 0, 0]
        for st, cmd, a0, a1, est, erep, epost, eeffs in cases:
            s, r, post, effs, cost = simulate_rv64i(words, st, cmd, a0, a1)
            assert (s, r, post, effs) == (est, erep, epost, eeffs), (
                f"{mode_name} mismatch on cmd={cmd} a0={a0} a1={a1}: "
                f"got {(s, r, post, effs)}, expected {(est, erep, epost, eeffs)}"
            )
            assert cost[0] <= bound.alu and cost[1] <= bound.mem and cost[2] <= bound.branch and cost[3] <= bound.mul_div, (
                f"{mode_name} exceeded bound {bound} with {cost}"
            )
            for i in range(4):
                max_cost[i] = max(max_cost[i], cost[i])
        print(f"self_test {mode_name}: PASS ({len(words)} words = {4*len(words)} B, max_observed={tuple(max_cost)}, bound={bound})")


# ---------------------------------------------------------------------------
# Exact canonical WrelaSpec Lean literal for specs/machines/payment_gateway.wrela
# ---------------------------------------------------------------------------

GW_SEATS_SPEC_LEAN = """{ fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }],
  invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.popcount (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64))) (WrelaCore.Semantics.WExpr.lit 64#64))],
  effects := [{ tag := 0, arity := 2 }, { tag := 1, arity := 2 }],
  handlers := [{ cmdId := 0, argCount := 1, requires := [], pick := some { lo := (WrelaCore.Semantics.WExpr.lit 0#64), hi := (WrelaCore.Semantics.WExpr.lit 64#64), pred := (WrelaCore.Semantics.WPred.not (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.bit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.bvar 0)) (WrelaCore.Semantics.WExpr.lit 1#64))), tie := WrelaCore.Semantics.TiePolicy.smallest }, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.setBit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.bvar 0)) }], emits := [{ tag := 0, args := [(WrelaCore.Semantics.WExpr.scalar 0), (WrelaCore.Semantics.WExpr.lit 10#64)] }], reply := (WrelaCore.Semantics.WExpr.bvar 0) }, { cmdId := 1, argCount := 2, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 64#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.bit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.lit 1#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.clearBit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.scalar 0)) }], emits := [{ tag := 1, args := [(WrelaCore.Semantics.WExpr.scalar 1), (WrelaCore.Semantics.WExpr.lit 10#64)] }], reply := (WrelaCore.Semantics.WExpr.lit 0#64) }],
  maxEffects := 1,
  budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1024 } }"""

GW_LEDGER_SPEC_LEAN = """{ fields := [{ wordCount := 4, durable := true, initWords := some [100#64, 0#64, 0#64, 0#64] }],
  invariants := [],
  effects := [{ tag := 0, arity := 2 }],
  handlers := [{ cmdId := 0, argCount := 2, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 4#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ne (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 1#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0))), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.scalar 1)) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.scalar 0), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.sub (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.scalar 1)) }, { fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 1#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.scalar 1)) }], emits := [{ tag := 0, args := [(WrelaCore.Semantics.WExpr.scalar 0), (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0))] }], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) }, { cmdId := 1, argCount := 2, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 4#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ne (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 1#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64))), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.scalar 1)) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 1#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.sub (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.scalar 1)) }, { fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.scalar 0), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.scalar 1)) }], emits := [{ tag := 0, args := [(WrelaCore.Semantics.WExpr.scalar 0), (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0))] }], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) }],
  maxEffects := 1,
  budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1024 } }"""

PAYMENT_GATEWAY_SPEC_EXACT = (
    "(WrelaCore.Semantics.WrelaSpec.compose { children := [{ fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }], invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.popcount (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64))) (WrelaCore.Semantics.WExpr.lit 64#64))], effects := [{ tag := 0, arity := 2 }, { tag := 1, arity := 2 }], handlers := [{ cmdId := 0, argCount := 1, requires := [], pick := some { lo := (WrelaCore.Semantics.WExpr.lit 0#64), hi := (WrelaCore.Semantics.WExpr.lit 64#64), pred := (WrelaCore.Semantics.WPred.not (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.bit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.bvar 0)) (WrelaCore.Semantics.WExpr.lit 1#64))), tie := WrelaCore.Semantics.TiePolicy.smallest }, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.setBit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.bvar 0)) }], emits := [{ tag := 0, args := [(WrelaCore.Semantics.WExpr.scalar 0), (WrelaCore.Semantics.WExpr.lit 10#64)] }], reply := (WrelaCore.Semantics.WExpr.bvar 0) }, { cmdId := 1, argCount := 2, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 64#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.bit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.lit 1#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.clearBit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.scalar 0)) }], emits := [{ tag := 1, args := [(WrelaCore.Semantics.WExpr.scalar 1), (WrelaCore.Semantics.WExpr.lit 10#64)] }], reply := (WrelaCore.Semantics.WExpr.lit 0#64) }], maxEffects := 1, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1024 } }, { fields := [{ wordCount := 4, durable := true, initWords := some [100#64, 0#64, 0#64, 0#64] }], invariants := [], effects := [{ tag := 0, arity := 2 }], handlers := [{ cmdId := 0, argCount := 2, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 4#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ne (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 1#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0))), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.scalar 1)) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.scalar 0), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.sub (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.scalar 1)) }, { fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 1#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.scalar 1)) }], emits := [{ tag := 0, args := [(WrelaCore.Semantics.WExpr.scalar 0), (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0))] }], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) }, { cmdId := 1, argCount := 2, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 4#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ne (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 1#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.scalar 1) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64))), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.ge (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.scalar 1)) (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)))], pick := none, postReqs := [], updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 1#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.sub (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.scalar 1)) }, { fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.scalar 0), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.scalar 1)) }], emits := [{ tag := 0, args := [(WrelaCore.Semantics.WExpr.scalar 0), (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0))] }], reply := (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.scalar 0)) }], maxEffects := 1, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1024 } }], routes := [{ srcChild := 0, srcEffTag := 0, dstChild := 1, dstCmdId := 0, argMap := [0, 1] }, { srcChild := 0, srcEffTag := 1, dstChild := 1, dstCmdId := 1, argMap := [0, 1] }], exposedHandlers := [{ cmdId := 0, argCount := 1, dstChild := 0, dstCmdId := 0, argMap := [0] }, { cmdId := 1, argCount := 2, dstChild := 0, dstCmdId := 1, argMap := [0, 1] }], exposedEffects := [{ srcChild := 1, srcEffTag := 0, extTag := 0 }], invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.state 1 (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.mul (WrelaCore.Semantics.WExpr.popcount (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64))) (WrelaCore.Semantics.WExpr.lit 10#64)))], maxHops := 4, maxEffects := 4, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 } })"
)


# ---------------------------------------------------------------------------
# Shared Lean 4.37.1 proof helpers (zero sorry, zero custom axioms,
# zero RelocatableContract / relocatable_call_lemma references so fused
# strictly fails --composition-style modular!)
# ---------------------------------------------------------------------------

SHARED_SPEC_AND_MATH_LEAN = f"""
private def gwSeatsSpec : MachineSpecDef :=
{GW_SEATS_SPEC_LEAN}

private def gwLedgerSpec : MachineSpecDef :=
{GW_LEDGER_SPEC_LEAN}

private def paymentGatewaySpec : ComposeSpecDef :=
  {{ children := [gwSeatsSpec, gwLedgerSpec],
    routes := [
      {{ srcChild := 0, srcEffTag := 0, dstChild := 1, dstCmdId := 0, argMap := [0, 1] }},
      {{ srcChild := 0, srcEffTag := 1, dstChild := 1, dstCmdId := 1, argMap := [0, 1] }}
    ],
    exposedHandlers := [
      {{ cmdId := 0, argCount := 1, dstChild := 0, dstCmdId := 0, argMap := [0] }},
      {{ cmdId := 1, argCount := 2, dstChild := 0, dstCmdId := 1, argMap := [0, 1] }}
    ],
    exposedEffects := [{{ srcChild := 1, srcEffTag := 0, extTag := 0 }}],
    invariants := [
      .cmp .eq (.state 1 (.lit 1#64))
        (.binOp .mul (.popcount (.state 0 (.lit 0#64))) (.lit 10#64))
    ],
    maxHops := 4,
    maxEffects := 4,
    budget := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 512 }} }}

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by
    by_cases h : r = rd
    · subst h; simp [hrd]
    · simp [h]⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem forall_mem_cons {{α : Type}} {{P : α → Prop}} {{x : α}} {{xs : List α}}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y := by
  intro y hy
  cases hy with
  | head => exact hx
  | tail _ h => exact hxs y h

private theorem forall_mem_nil {{α : Type}} {{P : α → Prop}} : ∀ y ∈ ([] : List α), P y :=
  fun _ h => nomatch h

private theorem isBaseWord_encode (i : Instr) (hv : i.validEncoding) :
    (decode (encode i)).isSome = true := by
  rw [decode_encode i hv]; rfl

private theorem isSeedWord_of_isBaseWord {{w : InstWord}} (h : (decode w).isSome = true) :
    isSeedWord w = false := by
  unfold isSeedWord
  cases hd : decode w with
  | some _ => rfl
  | none => rw [hd] at h; cases h

private theorem totalCorrectAtFrame_compose_of_noSeed
    {{frame : RelocatableFrame}} {{d : ComposeSpecDef}} {{words : List InstWord}} {{bound : CostBound}}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hstLen : composeStateLen d ≤ frame.maxArrayLen)
    (hchildInv : ∀ (c : Nat) (hc : c < d.children.length) (st : List Word) (cmd a0 a1 a2 : Word)
        (out : MachineOutput),
      machineDomain (d.children[c]'hc) st →
      denoteMachineValid (d.children[c]'hc) st cmd a0 a1 a2 out →
      machineDomain (d.children[c]'hc) out.postState)
    (hnoSeed : ∀ w ∈ words, isSeedWord w = false)
    (hdef : ∀ (st : List Word) (cmd a0 a1 a2 : Word),
      composeDomain d st →
      ∃ steps s',
        stepN steps (initMachineStateAtFrame frame words st cmd a0 a1 a2) = some s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (composeStateLen d)) ∧
        (s'.getReg .x12).toNat ≤ d.maxEffects ∧
        composeDomain d (readOutWordsAt frame.outBase s'.mem (composeStateLen d)) ∧
        denoteComposeValid d st cmd a0 a1 a2
          {{ status    := s'.getReg .x10
            reply     := s'.getReg .x11
            postState := readOutWordsAt frame.outBase s'.mem (composeStateLen d)
            effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }}) :
    TotalCorrectAtFrame frame (.compose d) words bound := by
  refine ⟨⟨hvalid, hstLen, fun st cmd a0 a1 a2 entropyTape seedOpstTape hdom => ?_⟩, hlen, hchildInv, hdef⟩
  obtain ⟨steps, s', hrun, hpc, hcost, heff, hpostDom, hsem⟩ := hdef st cmd a0 a1 a2 hdom
  have hcode : CodeNoSeed (initMachineStateAtFrame frame words st cmd a0 a1 a2).code :=
    codeNoSeed_loadWords frame.codeBase words hnoSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun entropyTape seedOpstTape
  have hreg : ∀ r, s2'.getReg r = s'.getReg r := fun r => by unfold MachineState.getReg; rw [hregs]
  refine ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
    by rw [hreg]; exact heff, by rw [hmem]; exact hpostDom, ?_⟩
  rw [hreg .x10, hreg .x11, hreg .x12, hmem]
  exact hsem

-- Bitwise & popcount lemmas
private theorem xori_neg1 (x : Word) : x ^^^ BitVec.signExtend 64 0xfff#12 = ~~~x := by
  have hall : BitVec.signExtend 64 0xfff#12 = BitVec.allOnes 64 := rfl
  rw [hall]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem not_eq_zero_all_bits (taken : Word) (h : ~~~taken = 0#64) :
    ∀ s : Nat, s < 64 → taken.getLsbD s = true := by
  intro s hs
  have hbit := congrArg (fun v => v.getLsbD s) h
  rw [BitVec.getLsbD_not] at hbit
  simp [hs] at hbit
  exact hbit

private theorem nonzero_exists_bit (v : Word) (hne : v ≠ 0#64) :
    ∃ j : Nat, j < 64 ∧ v.getLsbD j = true := by
  apply Classical.byContradiction
  intro hno
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases hv : v.getLsbD i with
  | false => simp
  | true => exact False.elim (hno ⟨i, hi, hv⟩)

private theorem shiftLeft_eq_zero_iff (v : Word) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k < 64) :
    v <<< (64 - k) = 0#64 ↔ ∀ j : Nat, j < k → v.getLsbD j = false := by
  constructor
  · intro hz j hj
    have hbit := congrArg (fun x => x.getLsbD (j + (64 - k))) hz
    rw [BitVec.getLsbD_shiftLeft] at hbit
    have hlt : j + (64 - k) < 64 := by omega
    have hle : 64 - k ≤ j + (64 - k) := by omega
    have hsub : j + (64 - k) - (64 - k) = j := by omega
    simp [hlt, hle, hsub] at hbit
    exact hbit
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : 64 - k ≤ i
    · have hsub : i - (64 - k) < k := by omega
      simp [hi, hall (i - (64 - k)) hsub]
    · simp [hi, hge]

private theorem ushiftRight_ushiftRight (x : Word) (a b : Nat) :
    BitVec.ushiftRight (x >>> a) b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((x >>> a) >>> b).getLsbD i = (x >>> (a + b)).getLsbD i
  simp only [BitVec.getLsbD_ushiftRight]
  have heq : a + (b + i) = a + b + i := by omega
  rw [heq]

private theorem srl_and1_eq_zero_iff (taken : Word) (s : Nat) (_hs : s < 64) :
    (BitVec.ushiftRight taken s &&& BitVec.signExtend 64 1#12 == 0#64) = true ↔
      taken.getLsbD s = false := by
  have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
  rw [h1]
  constructor
  · intro h
    have heq : BitVec.ushiftRight taken s &&& 1#64 = 0#64 := eq_of_beq h
    have hb := congrArg (fun v => v.getLsbD 0) heq
    simp only [BitVec.getLsbD_and] at hb
    have h10 : (1#64 : Word).getLsbD 0 = true := rfl
    have h00 : (0#64 : Word).getLsbD 0 = false := rfl
    rw [h10, h00, Bool.and_true] at hb
    exact hb
  · intro hf
    have heq : BitVec.ushiftRight taken s &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      cases i with
      | zero => simp [hf]
      | succ j =>
        have h1j : (1#64 : Word).getLsbD (j + 1) = false := by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ≤ 2 ^ (j + 1) := by
            rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := j); omega
          have hdiv : 1 % 2 ^ 64 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv]; rfl
        rw [h1j, Bool.and_false]
        simp
    rw [heq]; rfl

private theorem popcountNatAux_le (w : U64) : ∀ n, popcountNatAux w n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    have ih := popcountNatAux_le w k
    unfold popcountNatAux
    split <;> omega

private theorem popcountNat_le_64 (w : U64) : popcountNat w ≤ 64 :=
  popcountNatAux_le w 64

private theorem popcount_ule_64 (w : U64) :
    BitVec.ule (BitVec.ofNat 64 (popcountNat w)) 64#64 = true := by
  have hle := popcountNat_le_64 w
  simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hle

private theorem one_shl_getLsbD (s k : Nat) (hs : s < 64) :
    (1#64 <<< s : U64).getLsbD k = decide (k = s) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hks : k = s
  · subst hks
    simp [hs]
  · by_cases hlt : k < 64
    · by_cases hle : s ≤ k
      · have hpos : k - s ≠ 0 := by omega
        have h1 : (1#64 : U64).getLsbD (k - s) = false := by
          cases hdiff : k - s with
          | zero => exact absurd hdiff hpos
          | succ m =>
            simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
            have hpow : 2 ≤ 2 ^ (m + 1) := by
              rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := m); omega
            have hdiv : 1 % 2 ^ 64 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
            rw [hdiv]; rfl
        simp [hlt, hks, h1]
      · simp [hlt, hle, hks]
    · simp [hlt, hks]

private theorem popcountNatAux_setBit (w : U64) (s : Nat) (hs : s < 64)
    (hunset : w.getLsbD s = false) :
    ∀ n, popcountNatAux (w ||| (1#64 <<< s)) n =
      popcountNatAux w n + (if s < n then 1 else 0)
  | 0 => by simp [popcountNatAux]
  | k + 1 => by
    have ih := popcountNatAux_setBit w s hs hunset k
    unfold popcountNatAux
    rw [ih, BitVec.getLsbD_or, one_shl_getLsbD s k hs]
    by_cases hks : k = s
    · subst hks
      simp [hunset]
    · have hiff : (s < k + 1) ↔ (s < k) := by omega
      simp [hks, hiff]
      omega

private theorem popcountNat_setBit (w : U64) (s : Nat) (hs : s < 64)
    (hunset : w.getLsbD s = false) :
    popcountNat (w ||| (1#64 <<< s)) = popcountNat w + 1 := by
  unfold popcountNat
  rw [popcountNatAux_setBit w s hs hunset 64]
  simp [hs]

private theorem popcountNatAux_clearBit (w : U64) (s : Nat) (hs : s < 64)
    (hset : w.getLsbD s = true) :
    ∀ n, n ≤ 64 → popcountNatAux (w &&& ~~~(1#64 <<< s)) n + (if s < n then 1 else 0) =
      popcountNatAux w n
  | 0, _ => by simp [popcountNatAux]
  | k + 1, hn => by
    have ih := popcountNatAux_clearBit w s hs hset k (by omega)
    have hk64 : k < 64 := by omega
    unfold popcountNatAux
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, one_shl_getLsbD s k hs]
    by_cases hks : k = s
    · subst hks
      simp only [decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        hset, Nat.lt_irrefl, Nat.add_zero] at ih ⊢
      have hlt : k < k + 1 := Nat.lt_succ_self k
      simp [hlt]
      omega
    · have hiff : (s < k + 1) ↔ (s < k) := by omega
      simp [hks, hk64, hiff]
      omega

private theorem popcountNat_clearBit (w : U64) (s : Nat) (hs : s < 64)
    (hset : w.getLsbD s = true) :
    popcountNat (w &&& ~~~(1#64 <<< s)) + 1 = popcountNat w := by
  unfold popcountNat
  have h := popcountNatAux_clearBit w s hs hset 64 (Nat.le_refl 64)
  simpa [hs] using h

private theorem inv_preserved_book (taken bal1 : U64) (s : Nat)
    (hs : s < 64) (hunset : taken.getLsbD s = false)
    (hinv : bal1 = BitVec.ofNat 64 (popcountNat taken) * 10#64) :
    bal1 + 10#64 = BitVec.ofNat 64 (popcountNat (taken ||| (1#64 <<< s))) * 10#64 := by
  rw [popcountNat_setBit taken s hs hunset, hinv]
  have hle := popcountNat_le_64 taken
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

private theorem inv_preserved_cancel (taken bal1 : U64) (s : Nat)
    (hs : s < 64) (hset : taken.getLsbD s = true)
    (hinv : bal1 = BitVec.ofNat 64 (popcountNat taken) * 10#64) :
    bal1 - 10#64 = BitVec.ofNat 64 (popcountNat (taken &&& ~~~(1#64 <<< s))) * 10#64 := by
  have hclr := popcountNat_clearBit taken s hs hset
  have hle := popcountNat_le_64 taken
  rw [hinv, ← hclr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

private theorem buyer_cases (b : Word) (hlt : BitVec.ult b 4#64 = true) (hne : b ≠ 1#64) :
    b = 0#64 ∨ b = 2#64 ∨ b = 3#64 := by
  simp only [BitVec.ult, decide_eq_true_eq] at hlt
  have h4 : (4#64 : Word).toNat = 4 := rfl
  rw [h4] at hlt
  have hne1 : b.toNat ≠ 1 := fun h => hne (BitVec.eq_of_toNat_eq h)
  match hn : b.toNat with
  | 0 => left; exact BitVec.eq_of_toNat_eq hn
  | 1 => exact absurd hn hne1
  | 2 => right; left; exact BitVec.eq_of_toNat_eq hn
  | 3 => right; right; exact BitVec.eq_of_toNat_eq hn
  | _ + 4 => omega

-- Domain helpers
private theorem gwSeats_domain_of_one (t : U64) : machineDomain gwSeatsSpec [t] := by
  refine ⟨rfl, by decide, by decide, ?_⟩
  intro inv hinv
  simp only [gwSeatsSpec, List.mem_singleton] at hinv
  subst hinv
  exact popcount_ule_64 t

private theorem gwLedger_domain_of_four (b0 b1 b2 b3 : U64) :
    machineDomain gwLedgerSpec [b0, b1, b2, b3] :=
  ⟨rfl, by decide, by decide, fun _ h => by simp [gwLedgerSpec] at h⟩

private theorem composeDomain_five (t b0 b1 b2 b3 : U64)
    (hinv : b1 = BitVec.ofNat 64 (popcountNat t) * 10#64) :
    composeDomain paymentGatewaySpec [t, b0, b1, b2, b3] := by
  refine ⟨rfl, by decide, by decide, by decide, ?_, ?_⟩
  · intro c hc
    match c with
    | 0 => exact gwSeats_domain_of_one t
    | 1 => exact gwLedger_domain_of_four b0 b1 b2 b3
    | _ + 2 => simp [paymentGatewaySpec] at hc; omega
  · intro inv hi
    simp only [paymentGatewaySpec, List.mem_singleton] at hi
    subst hi
    change (b1 == BitVec.ofNat 64 (popcountNat t) * 10#64) = true
    rw [hinv]; exact beq_self_eq_true _

private theorem composeDomain_elim (st : List U64)
    (hdom : composeDomain paymentGatewaySpec st) :
    ∃ t b0 b1 b2 b3,
      st = [t, b0, b1, b2, b3] ∧
      b1 = BitVec.ofNat 64 (popcountNat t) * 10#64 := by
  obtain ⟨hlen, _, _, _, _, hinvs⟩ := hdom
  have h5 : st.length = 5 := hlen
  match st with
  | [t, b0, b1, b2, b3] =>
    have hinv := hinvs (.cmp .eq (.state 1 (.lit 1#64))
      (.binOp .mul (.popcount (.state 0 (.lit 0#64))) (.lit 10#64))) (by simp [paymentGatewaySpec])
    change (b1 == BitVec.ofNat 64 (popcountNat t) * 10#64) = true at hinv
    exact ⟨t, b0, b1, b2, b3, rfl, eq_of_beq hinv⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at h5

private theorem denoteMachineValid_postState_length (d : MachineSpecDef) (st : List U64)
    (cmd a0 a1 a2 : U64) (out : MachineOutput)
    (hv : denoteMachineValid d st cmd a0 a1 a2 out) :
    out.postState.length = st.length := by
  unfold denoteMachineValid at hv
  cases hlu : lookupHandler d.handlers cmd.toNat with
  | none =>
    simp only [hlu] at hv; rw [hv]; rfl
  | some h =>
    simp only [hlu] at hv
    unfold denoteHandlerStep at hv
    dsimp only at hv
    cases hpk : h.pick with
    | none =>
      rw [hpk] at hv
      rcases hv with ⟨_, _, hps, _, _⟩ | ⟨_, hrej⟩
      · rw [hps, applyUpdates_length]
      · rw [hrej]; rfl
    | some pk =>
      rw [hpk] at hv
      rcases hv with ⟨_, _, v, _, _, _, hps, _, _⟩ | ⟨_, hrej⟩
      · rw [hps, applyUpdates_length]
      · rw [hrej]; rfl

private theorem child_invariants_preserved :
    ∀ (c : Nat) (hc : c < paymentGatewaySpec.children.length) (st : List Word)
      (cmd a0 a1 a2 : Word) (out : MachineOutput),
      machineDomain (paymentGatewaySpec.children[c]'hc) st →
      denoteMachineValid (paymentGatewaySpec.children[c]'hc) st cmd a0 a1 a2 out →
      machineDomain (paymentGatewaySpec.children[c]'hc) out.postState := by
  intro c hc st cmd a0 a1 a2 out hdom hstep
  have hlen := denoteMachineValid_postState_length _ st cmd a0 a1 a2 out hstep
  match c with
  | 0 =>
    have h1 : out.postState.length = 1 := hlen.trans hdom.1
    match hp : out.postState with
    | [t'] => exact gwSeats_domain_of_one t'
    | [] | _ :: _ :: _ => rw [hp] at h1; simp at h1
  | 1 =>
    have h4 : out.postState.length = 4 := hlen.trans hdom.1
    match hp : out.postState with
    | [b0', b1', b2', b3'] => exact gwLedger_domain_of_four b0' b1' b2' b3'
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hp] at h4; simp at h4
  | _ + 2 => simp [paymentGatewaySpec] at hc; omega

-- Semantic lemmas for gw_seats
private theorem seats_reserve_accept_valid (taken buyer a1 a2 : U64) (s : Nat)
    (hs : s < 64) (hunset : taken.getLsbD s = false)
    (hmin : ∀ k : Nat, k < s → taken.getLsbD k = true) :
    denoteMachineValid gwSeatsSpec [taken] 0#64 buyer a1 a2
      {{ status := 0#64, reply := BitVec.ofNat 64 s,
        postState := [taken ||| (1#64 <<< s)],
        effects := [{{ tag := 0#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }}] }} := by
  unfold denoteMachineValid
  change denoteHandlerStep gwSeatsSpec _ [taken] buyer a1 a2 _
  unfold denoteHandlerStep
  dsimp only
  left
  have hsto : (BitVec.ofNat 64 s).toNat = s := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun _ h => False.elim (List.not_mem_nil h), by decide, BitVec.ofNat 64 s, ?_,
    fun _ h => False.elim (List.not_mem_nil h), rfl, ?_, rfl, rfl⟩
  · refine ⟨⟨by rw [hsto]; exact Nat.zero_le _, by rw [hsto]; exact hs, ?_⟩, ?_⟩
    · change ¬ ((if (BitVec.ofNat 64 (BitVec.ofNat 64 s).toNat).toNat < 64 && taken.getLsbD (BitVec.ofNat 64 (BitVec.ofNat 64 s).toNat).toNat then 1#64 else 0#64) == 1#64) = true
      rw [hsto, hsto, hunset]
      simp [hs]
    · intro k hk hpk
      rw [hsto] at hk
      have hk64 : k < 64 := by omega
      have hset := hmin k hk
      have hnot := hpk.2.2
      have hkto : (BitVec.ofNat 64 k).toNat = k := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      change ¬ ((if (BitVec.ofNat 64 k).toNat < 64 && taken.getLsbD (BitVec.ofNat 64 k).toNat then 1#64 else 0#64) == 1#64) = true at hnot
      rw [hkto] at hnot
      simp [hk64, hset] at hnot
  · change [taken ||| (1#64 <<< s)] = [if (BitVec.ofNat 64 s).toNat < 64 then taken ||| (1#64 <<< (BitVec.ofNat 64 s).toNat) else taken]
    rw [hsto]; simp [hs]

private theorem seats_reserve_reject_valid (taken buyer a1 a2 : U64)
    (hfull : ~~~taken = 0#64) :
    denoteMachineValid gwSeatsSpec [taken] 0#64 buyer a1 a2 (machineReject [taken]) := by
  unfold denoteMachineValid
  change denoteHandlerStep gwSeatsSpec _ [taken] buyer a1 a2 (machineReject [taken])
  unfold denoteHandlerStep
  dsimp only
  right
  refine ⟨?_, rfl⟩
  intro ⟨_, _, v, hv, _⟩
  have hlt : v.toNat < 64 := hv.1.2.1
  have hset := not_eq_zero_all_bits taken hfull v.toNat hlt
  have hnot := hv.1.2.2
  have hvto : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt
  change ¬ ((if (BitVec.ofNat 64 v.toNat).toNat < 64 && taken.getLsbD (BitVec.ofNat 64 v.toNat).toNat then 1#64 else 0#64) == 1#64) = true at hnot
  rw [hvto] at hnot
  simp [hlt, hset] at hnot

private theorem seats_release_accept_valid (taken s buyer a2 : U64)
    (hs : s.toNat < 64) (hset : taken.getLsbD s.toNat = true) :
    denoteMachineValid gwSeatsSpec [taken] 1#64 s buyer a2
      {{ status := 0#64, reply := 0#64,
        postState := [taken &&& ~~~(1#64 <<< s.toNat)],
        effects := [{{ tag := 1#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }}] }} := by
  unfold denoteMachineValid
  change denoteHandlerStep gwSeatsSpec _ [taken] s buyer a2 _
  unfold denoteHandlerStep
  dsimp only
  left
  refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, ?_, rfl, rfl⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change BitVec.ult s 64#64 = true
      simp only [BitVec.ult, decide_eq_true_eq]
      exact hs
    · change ((if s.toNat < 64 && taken.getLsbD s.toNat then 1#64 else 0#64) == 1#64) = true
      simp [hs, hset]
  · change [taken &&& ~~~(1#64 <<< s.toNat)] = [if s.toNat < 64 then taken &&& ~~~(1#64 <<< s.toNat) else taken]
    simp [hs]

private theorem seats_release_reject_valid (taken s buyer a2 : U64)
    (hfail : ¬ (s.toNat < 64 ∧ taken.getLsbD s.toNat = true)) :
    denoteMachineValid gwSeatsSpec [taken] 1#64 s buyer a2 (machineReject [taken]) := by
  unfold denoteMachineValid
  change denoteHandlerStep gwSeatsSpec _ [taken] s buyer a2 (machineReject [taken])
  unfold denoteHandlerStep
  dsimp only
  right
  refine ⟨?_, rfl⟩
  intro ⟨hreqs, _, _⟩
  have h1 := hreqs _ (List.mem_cons_self)
  have h2 := hreqs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  change BitVec.ult s 64#64 = true at h1
  simp only [BitVec.ult, decide_eq_true_eq] at h1
  have hlt : s.toNat < 64 := h1
  change ((if s.toNat < 64 && taken.getLsbD s.toNat then 1#64 else 0#64) == 1#64) = true at h2
  cases hb : taken.getLsbD s.toNat with
  | true => exact hfail ⟨hlt, hb⟩
  | false => rw [hb] at h2; simp [hlt] at h2

private theorem seats_unknown_reject_valid (taken cmd a0 a1 a2 : U64)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) :
    denoteMachineValid gwSeatsSpec [taken] cmd a0 a1 a2 (machineReject [taken]) := by
  have hn0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => h0 (BitVec.eq_of_toNat_eq h.symm))
  have hn1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => h1 (BitVec.eq_of_toNat_eq h.symm))
  unfold denoteMachineValid lookupHandler gwSeatsSpec
  simp [List.find?, hn0, hn1]

-- Semantic lemmas for gw_ledger
private def balAt (b0 _b1 b2 b3 buyer : U64) : U64 :=
  if buyer = 0#64 then b0 else if buyer = 2#64 then b2 else b3

private def setBal (b0 _b1 b2 b3 buyer newBuyer newBal1 : U64) : List U64 :=
  if buyer = 0#64 then [newBuyer, newBal1, b2, b3]
  else if buyer = 2#64 then [b0, newBal1, newBuyer, b3]
  else [b0, newBal1, b2, newBuyer]

private theorem h20_ne : (2#64 : U64) ≠ 0#64 := by decide
private theorem h30_ne : (3#64 : U64) ≠ 0#64 := by decide
private theorem h32_ne : (3#64 : U64) ≠ 2#64 := by decide

private theorem ledger_debit_accept_valid (b0 b1 b2 b3 buyer amt a2 : U64)
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64)
    (hsuff : BitVec.ule amt (balAt b0 b1 b2 b3 buyer) = true)
    (hnoovf : BitVec.ule b1 (b1 + amt) = true) :
    denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 0#64 buyer amt a2
      {{ status := 0#64, reply := balAt b0 b1 b2 b3 buyer - amt,
        postState := setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer - amt) (b1 + amt),
        effects := [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer - amt, arg2 := 0#64 }}] }} := by
  rcases hb with rfl | rfl | rfl
  · unfold denoteMachineValid
    change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] 0#64 amt a2 _
    unfold denoteHandlerStep; dsimp only; left
    refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, rfl, rfl, rfl⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (by simpa [balAt] using hsuff : BitVec.ule amt b0 = true)
    · exact (hnoovf : BitVec.ule b1 (b1 + amt) = true)
  · unfold denoteMachineValid
    change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] 2#64 amt a2 _
    unfold denoteHandlerStep; dsimp only; left
    refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, rfl, rfl, rfl⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (by simpa [balAt, h20_ne] using hsuff : BitVec.ule amt b2 = true)
    · exact (hnoovf : BitVec.ule b1 (b1 + amt) = true)
  · unfold denoteMachineValid
    change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] 3#64 amt a2 _
    unfold denoteHandlerStep; dsimp only; left
    refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, rfl, rfl, rfl⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (by simpa [balAt, h30_ne, h32_ne] using hsuff : BitVec.ule amt b3 = true)
    · exact (hnoovf : BitVec.ule b1 (b1 + amt) = true)

private theorem ledger_debit_reject_valid (b0 b1 b2 b3 buyer amt a2 : U64)
    (hfail : BitVec.ult buyer 4#64 = false ∨ buyer = 1#64 ∨
      ((buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) ∧
        (BitVec.ult (balAt b0 b1 b2 b3 buyer) amt = true ∨ BitVec.ult (b1 + amt) b1 = true))) :
    denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 0#64 buyer amt a2 (machineReject [b0, b1, b2, b3]) := by
  unfold denoteMachineValid
  change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] buyer amt a2 (machineReject [b0, b1, b2, b3])
  unfold denoteHandlerStep
  dsimp only
  right
  refine ⟨?_, rfl⟩
  intro ⟨hreqs, _, _⟩
  have hr0 := hreqs _ (List.mem_cons_self)
  have hr1 := hreqs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr2 := hreqs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr3 := hreqs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rcases hfail with hge4 | rfl | ⟨hb, hbad⟩
  · change BitVec.ult buyer 4#64 = true at hr0
    rw [hge4] at hr0; exact Bool.noConfusion hr0
  · change (1#64 != 1#64) = true at hr1
    exact Bool.noConfusion hr1
  · rcases hb with rfl | rfl | rfl
    · rcases hbad with hinsuff | hovf
      · have hle : BitVec.ule amt b0 = true := hr2
        simp only [balAt, ↓reduceIte, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hinsuff hle; omega
      · have hle : BitVec.ule b1 (b1 + amt) = true := hr3
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hovf hle; omega
    · rcases hbad with hinsuff | hovf
      · have hle : BitVec.ule amt b2 = true := hr2
        simp only [balAt, h20_ne, ↓reduceIte, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hinsuff hle; omega
      · have hle : BitVec.ule b1 (b1 + amt) = true := hr3
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hovf hle; omega
    · rcases hbad with hinsuff | hovf
      · have hle : BitVec.ule amt b3 = true := hr2
        simp only [balAt, h30_ne, h32_ne, ↓reduceIte, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hinsuff hle; omega
      · have hle : BitVec.ule b1 (b1 + amt) = true := hr3
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hovf hle; omega

private theorem ledger_refund_accept_valid (b0 b1 b2 b3 buyer amt a2 : U64)
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64)
    (hsuff : BitVec.ule amt b1 = true)
    (hnoovf : BitVec.ule (balAt b0 b1 b2 b3 buyer) (balAt b0 b1 b2 b3 buyer + amt) = true) :
    denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 1#64 buyer amt a2
      {{ status := 0#64, reply := balAt b0 b1 b2 b3 buyer + amt,
        postState := setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer + amt) (b1 - amt),
        effects := [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer + amt, arg2 := 0#64 }}] }} := by
  rcases hb with rfl | rfl | rfl
  · unfold denoteMachineValid
    change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] 0#64 amt a2 _
    unfold denoteHandlerStep; dsimp only; left
    refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, rfl, rfl, rfl⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (hsuff : BitVec.ule amt b1 = true)
    · exact (by simpa [balAt] using hnoovf : BitVec.ule b0 (b0 + amt) = true)
  · unfold denoteMachineValid
    change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] 2#64 amt a2 _
    unfold denoteHandlerStep; dsimp only; left
    refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, rfl, rfl, rfl⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (hsuff : BitVec.ule amt b1 = true)
    · exact (by simpa [balAt, h20_ne] using hnoovf : BitVec.ule b2 (b2 + amt) = true)
  · unfold denoteMachineValid
    change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] 3#64 amt a2 _
    unfold denoteHandlerStep; dsimp only; left
    refine ⟨⟨?_, fun _ h => False.elim (List.not_mem_nil h), by decide⟩, rfl, rfl, rfl, rfl⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact (hsuff : BitVec.ule amt b1 = true)
    · exact (by simpa [balAt, h30_ne, h32_ne] using hnoovf : BitVec.ule b3 (b3 + amt) = true)

private theorem ledger_refund_reject_valid (b0 b1 b2 b3 buyer amt a2 : U64)
    (hfail : BitVec.ult buyer 4#64 = false ∨ buyer = 1#64 ∨
      ((buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) ∧
        (BitVec.ult b1 amt = true ∨ BitVec.ult (balAt b0 b1 b2 b3 buyer + amt) (balAt b0 b1 b2 b3 buyer) = true))) :
    denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 1#64 buyer amt a2 (machineReject [b0, b1, b2, b3]) := by
  unfold denoteMachineValid
  change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] buyer amt a2 (machineReject [b0, b1, b2, b3])
  unfold denoteHandlerStep
  dsimp only
  right
  refine ⟨?_, rfl⟩
  intro ⟨hreqs, _, _⟩
  have hr0 := hreqs _ (List.mem_cons_self)
  have hr1 := hreqs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hr2 := hreqs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr3 := hreqs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rcases hfail with hge4 | rfl | ⟨hb, hbad⟩
  · change BitVec.ult buyer 4#64 = true at hr0
    rw [hge4] at hr0; exact Bool.noConfusion hr0
  · change (1#64 != 1#64) = true at hr1
    exact Bool.noConfusion hr1
  · rcases hb with rfl | rfl | rfl
    · rcases hbad with hinsuff | hovf
      · have hle : BitVec.ule amt b1 = true := hr2
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hinsuff hle; omega
      · have hle : BitVec.ule b0 (b0 + amt) = true := hr3
        simp only [balAt, ↓reduceIte, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hovf hle; omega
    · rcases hbad with hinsuff | hovf
      · have hle : BitVec.ule amt b1 = true := hr2
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hinsuff hle; omega
      · have hle : BitVec.ule b2 (b2 + amt) = true := hr3
        simp only [balAt, h20_ne, ↓reduceIte, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hovf hle; omega
    · rcases hbad with hinsuff | hovf
      · have hle : BitVec.ule amt b1 = true := hr2
        simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at hinsuff hle; omega
      · have hle : BitVec.ule b3 (b3 + amt) = true := hr3
        simp only [balAt, h30_ne, h32_ne, ↓reduceIte, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hovf hle; omega

private theorem ledger_unknown_reject_valid (b0 b1 b2 b3 cmd a0 a1 a2 : U64)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) :
    denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] cmd a0 a1 a2 (machineReject [b0, b1, b2, b3]) := by
  have hn0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => h0 (BitVec.eq_of_toNat_eq h.symm))
  have hn1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => h1 (BitVec.eq_of_toNat_eq h.symm))
  unfold denoteMachineValid lookupHandler gwLedgerSpec
  simp [List.find?, hn0, hn1]

-- Composite semantic lemmas for payment_gateway
private theorem compose_book_accept_valid (t b0 b1 b2 b3 buyer a1 a2 : U64) (s : Nat)
    (hs : s < 64) (hunset : t.getLsbD s = false)
    (hmin : ∀ k : Nat, k < s → t.getLsbD k = true)
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64)
    (hsuff : BitVec.ule 10#64 (balAt b0 b1 b2 b3 buyer) = true)
    (hnoovf : BitVec.ule b1 (b1 + 10#64) = true) :
    denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 0#64 buyer a1 a2
      {{ status := 0#64, reply := BitVec.ofNat 64 s,
        postState := (t ||| (1#64 <<< s)) :: setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer - 10#64) (b1 + 10#64),
        effects := [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer - 10#64, arg2 := 0#64 }}] }} := by
  unfold denoteComposeValid
  refine ⟨{{ status := 0#64, reply := BitVec.ofNat 64 s, postState := [t ||| (1#64 <<< s)],
            effects := [{{ tag := 0#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }}] }},
          seats_reserve_accept_valid t buyer 0#64 0#64 s hs hunset hmin, ?_⟩
  simp only [↓reduceIte]
  refine ⟨some ((t ||| (1#64 <<< s)) :: setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer - 10#64) (b1 + 10#64),
                [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer - 10#64, arg2 := 0#64 }}]), ?_, rfl⟩
  change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
    [(0, {{ tag := 0#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }})]
    [t ||| (1#64 <<< s), b0, b1, b2, b3] [] _
  unfold deliverQueueRelStep
  refine ⟨{{ status := 0#64, reply := balAt b0 b1 b2 b3 buyer - 10#64,
            postState := setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer - 10#64) (b1 + 10#64),
            effects := [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer - 10#64, arg2 := 0#64 }}] }},
          ledger_debit_accept_valid b0 b1 b2 b3 buyer 10#64 0#64 hb hsuff hnoovf, ?_⟩
  simp only [↓reduceIte]
  rcases hb with rfl | rfl | rfl <;> (
    change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 2)
      [(1, {{ tag := 0#64, arg0 := _, arg1 := _, arg2 := 0#64 }})] _ [] _
    rfl)

private theorem compose_book_reject_seats_valid (t b0 b1 b2 b3 buyer a1 a2 : U64)
    (hfull : ~~~t = 0#64) :
    denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 0#64 buyer a1 a2
      (machineReject [t, b0, b1, b2, b3]) := by
  unfold denoteComposeValid
  refine ⟨machineReject [t], seats_reserve_reject_valid t buyer 0#64 0#64 hfull, ?_⟩
  rfl

private theorem compose_book_reject_ledger_valid (t b0 b1 b2 b3 buyer a1 a2 : U64)
    (hne : ~~~t ≠ 0#64)
    (hfail : BitVec.ult buyer 4#64 = false ∨ buyer = 1#64 ∨
      ((buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) ∧
        (BitVec.ult (balAt b0 b1 b2 b3 buyer) 10#64 = true ∨ BitVec.ult (b1 + 10#64) b1 = true))) :
    denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 0#64 buyer a1 a2
      (machineReject [t, b0, b1, b2, b3]) := by
  obtain ⟨j0, hj0_lt, hj0_t⟩ := nonzero_exists_bit (~~~t) hne
  have hex : ∃ k : Nat, k < 64 ∧ t.getLsbD k = false := by
    refine ⟨j0, hj0_lt, ?_⟩
    rw [BitVec.getLsbD_not] at hj0_t
    simp [hj0_lt] at hj0_t
    exact hj0_t
  have hmin_ex : ∃ s : Nat, s < 64 ∧ t.getLsbD s = false ∧ ∀ k, k < s → t.getLsbD k = true := by
    have haux : ∀ n : Nat, (∃ k, k < n ∧ k < 64 ∧ t.getLsbD k = false) →
        ∃ s, s < n ∧ s < 64 ∧ t.getLsbD s = false ∧ ∀ k, k < s → t.getLsbD k = true := by
      intro n
      induction n with
      | zero => intro ⟨k, hk, _⟩; omega
      | succ m ih =>
        intro ⟨k, hkm, hk64, hkf⟩
        by_cases hprev : ∃ j, j < m ∧ j < 64 ∧ t.getLsbD j = false
        · obtain ⟨s, hsm, hs64, hsf, hmin⟩ := ih hprev
          exact ⟨s, by omega, hs64, hsf, hmin⟩
        · have hkm_eq : k = m := by
            by_cases hlt : k < m
            · exact absurd ⟨k, hlt, hk64, hkf⟩ hprev
            · omega
          subst hkm_eq
          refine ⟨k, by omega, hk64, hkf, fun j hj => ?_⟩
          cases hbj : t.getLsbD j with
          | true => rfl
          | false => exact absurd ⟨j, hj, by omega, hbj⟩ hprev
    obtain ⟨s, _, hs64, hsf, hmin⟩ := haux 64 (by obtain ⟨k, hk, hkf⟩ := hex; exact ⟨k, hk, hk, hkf⟩)
    exact ⟨s, hs64, hsf, hmin⟩
  obtain ⟨s, hs, hunset, hmin⟩ := hmin_ex
  unfold denoteComposeValid
  refine ⟨{{ status := 0#64, reply := BitVec.ofNat 64 s, postState := [t ||| (1#64 <<< s)],
            effects := [{{ tag := 0#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }}] }},
          seats_reserve_accept_valid t buyer 0#64 0#64 s hs hunset hmin, ?_⟩
  simp only [↓reduceIte]
  refine ⟨none, ?_, trivial⟩
  change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
    [(0, {{ tag := 0#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }})]
    [t ||| (1#64 <<< s), b0, b1, b2, b3] [] none
  unfold deliverQueueRelStep
  refine ⟨machineReject [b0, b1, b2, b3], ledger_debit_reject_valid b0 b1 b2 b3 buyer 10#64 0#64 hfail, ?_⟩
  rfl

private theorem compose_cancel_accept_valid (t b0 b1 b2 b3 s buyer a2 : U64)
    (hs : s.toNat < 64) (hset : t.getLsbD s.toNat = true)
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64)
    (hsuff : BitVec.ule 10#64 b1 = true)
    (hnoovf : BitVec.ule (balAt b0 b1 b2 b3 buyer) (balAt b0 b1 b2 b3 buyer + 10#64) = true) :
    denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 1#64 s buyer a2
      {{ status := 0#64, reply := 0#64,
        postState := (t &&& ~~~(1#64 <<< s.toNat)) :: setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer + 10#64) (b1 - 10#64),
        effects := [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer + 10#64, arg2 := 0#64 }}] }} := by
  unfold denoteComposeValid
  refine ⟨{{ status := 0#64, reply := 0#64, postState := [t &&& ~~~(1#64 <<< s.toNat)],
            effects := [{{ tag := 1#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }}] }},
          seats_release_accept_valid t s buyer 0#64 hs hset, ?_⟩
  simp only [↓reduceIte]
  refine ⟨some ((t &&& ~~~(1#64 <<< s.toNat)) :: setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer + 10#64) (b1 - 10#64),
                [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer + 10#64, arg2 := 0#64 }}]), ?_, rfl⟩
  change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
    [(0, {{ tag := 1#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }})]
    [t &&& ~~~(1#64 <<< s.toNat), b0, b1, b2, b3] [] _
  unfold deliverQueueRelStep
  refine ⟨{{ status := 0#64, reply := balAt b0 b1 b2 b3 buyer + 10#64,
            postState := setBal b0 b1 b2 b3 buyer (balAt b0 b1 b2 b3 buyer + 10#64) (b1 - 10#64),
            effects := [{{ tag := 0#64, arg0 := buyer, arg1 := balAt b0 b1 b2 b3 buyer + 10#64, arg2 := 0#64 }}] }},
          ledger_refund_accept_valid b0 b1 b2 b3 buyer 10#64 0#64 hb hsuff hnoovf, ?_⟩
  simp only [↓reduceIte]
  rcases hb with rfl | rfl | rfl <;> (
    change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 2)
      [(1, {{ tag := 0#64, arg0 := _, arg1 := _, arg2 := 0#64 }})] _ [] _
    rfl)

private theorem compose_cancel_reject_seats_valid (t b0 b1 b2 b3 s buyer a2 : U64)
    (hfail : ¬ (s.toNat < 64 ∧ t.getLsbD s.toNat = true)) :
    denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 1#64 s buyer a2
      (machineReject [t, b0, b1, b2, b3]) := by
  unfold denoteComposeValid
  refine ⟨machineReject [t], seats_release_reject_valid t s buyer 0#64 hfail, ?_⟩
  rfl

private theorem compose_cancel_reject_ledger_valid (t b0 b1 b2 b3 s buyer a2 : U64)
    (hs : s.toNat < 64) (hset : t.getLsbD s.toNat = true)
    (hfail : BitVec.ult buyer 4#64 = false ∨ buyer = 1#64 ∨
      ((buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) ∧
        (BitVec.ult b1 10#64 = true ∨ BitVec.ult (balAt b0 b1 b2 b3 buyer + 10#64) (balAt b0 b1 b2 b3 buyer) = true))) :
    denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 1#64 s buyer a2
      (machineReject [t, b0, b1, b2, b3]) := by
  unfold denoteComposeValid
  refine ⟨{{ status := 0#64, reply := 0#64, postState := [t &&& ~~~(1#64 <<< s.toNat)],
            effects := [{{ tag := 1#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }}] }},
          seats_release_accept_valid t s buyer 0#64 hs hset, ?_⟩
  simp only [↓reduceIte]
  refine ⟨none, ?_, trivial⟩
  change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
    [(0, {{ tag := 1#64, arg0 := buyer, arg1 := 10#64, arg2 := 0#64 }})]
    [t &&& ~~~(1#64 <<< s.toNat), b0, b1, b2, b3] [] none
  unfold deliverQueueRelStep
  refine ⟨machineReject [b0, b1, b2, b3], ledger_refund_reject_valid b0 b1 b2 b3 buyer 10#64 0#64 hfail, ?_⟩
  rfl

private theorem compose_unknown_reject_valid (st : List U64) (cmd a0 a1 a2 : U64)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) :
    denoteComposeValid paymentGatewaySpec st cmd a0 a1 a2 (machineReject st) := by
  have hn0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => h0 (BitVec.eq_of_toNat_eq h.symm))
  have hn1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => h1 (BitVec.eq_of_toNat_eq h.symm))
  unfold denoteComposeValid lookupExposedHandler paymentGatewaySpec
  simp [List.find?, hn0, hn1]

-- Shared budget and non-vacuity proofs
private theorem paymentGateway_non_vacuous_v2_legacy :
    WrelaCore.Semantics.composeSpecNonVacuous paymentGatewaySpec := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, ?_, ?_⟩
  · -- Child machineSpecNonVacuous
    intro c hc
    simp only [paymentGatewaySpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · -- gw_seats
      refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      intro h hh
      simp only [gwSeatsSpec, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · -- reserve (cmd 0)
        have hacc := seats_reserve_accept_valid 0#64 0#64 0#64 0#64 0 (by decide) rfl (fun k hk => by omega)
        have hdom0 := gwSeats_domain_of_one 0#64
        refine ⟨⟨[0#64], 0#64, 0#64, 0#64, _, hdom0, hacc, rfl⟩,
          fun _ => ⟨[0xffffffffffffffff#64], 0#64, 0#64, 0#64, _,
            gwSeats_domain_of_one 0xffffffffffffffff#64,
            seats_reserve_reject_valid 0xffffffffffffffff#64 0#64 0#64 0#64 rfl, rfl⟩,
          machineHandler_forbidden_of_accept gwSeatsSpec _ [0#64] 0#64 0#64 0#64 _ hdom0 hacc rfl⟩
      · -- release (cmd 1)
        have hacc := seats_release_accept_valid 1#64 0#64 0#64 0#64 (by decide) rfl
        have hdom1 := gwSeats_domain_of_one 1#64
        refine ⟨⟨[1#64], 0#64, 0#64, 0#64, _, hdom1, hacc, rfl⟩,
          fun _ => ⟨[0#64], 0#64, 0#64, 0#64, _,
            gwSeats_domain_of_one 0#64,
            seats_release_reject_valid 0#64 0#64 0#64 0#64 (by decide), rfl⟩,
          machineHandler_forbidden_of_accept gwSeatsSpec _ [1#64] 0#64 0#64 0#64 _ hdom1 hacc rfl⟩
    · -- gw_ledger
      refine ⟨by decide, by decide, by decide, by decide, ?_⟩
      intro h hh
      simp only [gwLedgerSpec, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · -- debit_to_treasury (cmd 0)
        have hacc := ledger_debit_accept_valid 100#64 0#64 0#64 0#64 0#64 10#64 0#64 (Or.inl rfl) rfl rfl
        have hdom := gwLedger_domain_of_four 100#64 0#64 0#64 0#64
        refine ⟨⟨[100#64, 0#64, 0#64, 0#64], 0#64, 10#64, 0#64, _, hdom, hacc, rfl⟩,
          fun _ => ⟨[0#64, 0#64, 0#64, 0#64], 0#64, 10#64, 0#64, _,
            gwLedger_domain_of_four 0#64 0#64 0#64 0#64,
            ledger_debit_reject_valid 0#64 0#64 0#64 0#64 0#64 10#64 0#64 (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)), rfl⟩,
          machineHandler_forbidden_of_accept gwLedgerSpec _ [100#64, 0#64, 0#64, 0#64] 0#64 10#64 0#64 _ hdom hacc rfl⟩
      · -- refund_from_treasury (cmd 1)
        have hacc := ledger_refund_accept_valid 90#64 10#64 0#64 0#64 0#64 10#64 0#64 (Or.inl rfl) rfl rfl
        have hdom := gwLedger_domain_of_four 90#64 10#64 0#64 0#64
        refine ⟨⟨[90#64, 10#64, 0#64, 0#64], 0#64, 10#64, 0#64, _, hdom, hacc, rfl⟩,
          fun _ => ⟨[90#64, 0#64, 0#64, 0#64], 0#64, 10#64, 0#64, _,
            gwLedger_domain_of_four 90#64 0#64 0#64 0#64,
            ledger_refund_reject_valid 90#64 0#64 0#64 0#64 0#64 10#64 0#64 (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)), rfl⟩,
          machineHandler_forbidden_of_accept gwLedgerSpec _ [90#64, 10#64, 0#64, 0#64] 0#64 10#64 0#64 _ hdom hacc rfl⟩
  · -- Exposed handlers non-vacuity
    intro eh heh
    simp only [paymentGatewaySpec, List.mem_cons, List.not_mem_nil, or_false] at heh
    rcases heh with rfl | rfl
    · -- book (cmd 0)
      have hdom0 : composeDomain paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] :=
        composeDomain_five 0#64 100#64 0#64 0#64 0#64 rfl
      have hacc := compose_book_accept_valid 0#64 100#64 0#64 0#64 0#64 0#64 0#64 0#64 0 (by decide) rfl (fun k hk => by omega) (Or.inl rfl) rfl rfl
      have hdomRej : composeDomain paymentGatewaySpec [0#64, 0#64, 0#64, 0#64, 0#64] :=
        composeDomain_five 0#64 0#64 0#64 0#64 0#64 rfl
      have hrej := compose_book_reject_ledger_valid 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 (by decide) (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
      refine ⟨⟨[0#64, 100#64, 0#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hdom0, hacc, rfl⟩,
        fun _ => ⟨[0#64, 0#64, 0#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hdomRej, hrej, rfl⟩,
        composeHandler_forbidden_of_accept paymentGatewaySpec _ [0#64, 100#64, 0#64, 0#64, 0#64] 0#64 0#64 0#64 _ rfl hdom0 hacc rfl⟩
    · -- cancel (cmd 1)
      have hdom1 : composeDomain paymentGatewaySpec [1#64, 90#64, 10#64, 0#64, 0#64] :=
        composeDomain_five 1#64 90#64 10#64 0#64 0#64 rfl
      have hacc := compose_cancel_accept_valid 1#64 90#64 10#64 0#64 0#64 0#64 0#64 0#64 (by decide) rfl (Or.inl rfl) rfl rfl
      have hdomRej : composeDomain paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] :=
        composeDomain_five 0#64 100#64 0#64 0#64 0#64 rfl
      have hrej := compose_cancel_reject_seats_valid 0#64 100#64 0#64 0#64 0#64 0#64 0#64 0#64 (by decide)
      refine ⟨⟨[1#64, 90#64, 10#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hdom1, hacc, rfl⟩,
        fun _ => ⟨[0#64, 100#64, 0#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hdomRej, hrej, rfl⟩,
        composeHandler_forbidden_of_accept paymentGatewaySpec _ [1#64, 90#64, 10#64, 0#64, 0#64] 0#64 0#64 0#64 _ rfl hdom1 hacc rfl⟩

private def lowMask : Nat → U64
  | 0 => 0#64
  | k + 1 => lowMask k ||| (1#64 <<< k)

private theorem lowMask_getLsbD (n : Nat) (hn : n ≤ 64) :
    ∀ j : Nat, j < 64 → (lowMask n).getLsbD j = decide (j < n) := by
  induction n with
  | zero => intro j _; simp [lowMask]
  | succ k ih =>
    intro j hj
    simp only [lowMask, BitVec.getLsbD_or, ih (by omega) j hj, one_shl_getLsbD k j (by omega)]
    by_cases hlt : j < k
    · simp [hlt, show j < k + 1 by omega]
    · by_cases heq : j = k
      · subst heq; simp
      · simp [hlt, heq, show ¬ (j < k + 1) by omega]

private theorem lowMask_64_eq : lowMask 64 = 0xffffffffffffffff#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change (lowMask 64).getLsbD j = (BitVec.allOnes 64).getLsbD j
  rw [lowMask_getLsbD 64 (Nat.le_refl 64) j hj, BitVec.getLsbD_allOnes]

private theorem gwSeats_reach_lowMask (n : Nat) (hn : n ≤ 64) :
    ReachableFromInit gwSeatsSpec [lowMask n] := by
  induction n with
  | zero => exact ReachableFromInit.init (gwSeats_domain_of_one 0#64)
  | succ k ih =>
    have hprev := ih (by omega)
    have hstep := seats_reserve_accept_valid (lowMask k) 0#64 0#64 0#64 k (by omega)
      (by rw [lowMask_getLsbD k (by omega) k (by omega)]; simp)
      (fun j hj => by rw [lowMask_getLsbD k (by omega) j (by omega)]; simp [hj])
    have heff : ([{{ tag := 0#64, arg0 := 0#64, arg1 := 10#64, arg2 := 0#64 }}] : List EffectRecord).length ≤ gwSeatsSpec.maxEffects := by decide
    exact @ReachableFromInit.step gwSeatsSpec [lowMask k] [lowMask (k + 1)] 0#64 (BitVec.ofNat 64 k) (0#64, 0#64, 0#64) _ hprev ⟨gwSeats_domain_of_one _, heff, hstep⟩

/-- Child `gw_seats` satisfies hardened init-reachable non-vacuity (`machineSpecNonVacuousInit`). -/
private theorem gwSeats_non_vacuous_init : machineSpecNonVacuousInit gwSeatsSpec := by
  have hlegacy : machineSpecNonVacuous gwSeatsSpec :=
    paymentGateway_non_vacuous_v2_legacy.2.2.2.2.2.2.1 gwSeatsSpec (by simp [paymentGatewaySpec])
  have hreach0 : ReachableFromInit gwSeatsSpec [0#64] := gwSeats_reach_lowMask 0 (by decide)
  have hreach1 : ReachableFromInit gwSeatsSpec [1#64] := gwSeats_reach_lowMask 1 (by decide)
  have hreach64 : ReachableFromInit gwSeatsSpec [0xffffffffffffffff#64] := by
    rw [← lowMask_64_eq]; exact gwSeats_reach_lowMask 64 (Nat.le_refl 64)
  refine ⟨hlegacy, gwSeats_domain_of_one 0#64, fun h hh => ?_⟩
  simp only [gwSeatsSpec, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · refine ⟨⟨[0#64], 0#64, 0#64, 0#64, _, hreach0,
        seats_reserve_accept_valid 0#64 0#64 0#64 0#64 0 (by decide) rfl (fun k hk => by omega),
        rfl, gwSeats_domain_of_one _, by decide⟩,
      fun _ => ⟨[0xffffffffffffffff#64], 0#64, 0#64, 0#64, _, hreach64,
        seats_reserve_reject_valid 0xffffffffffffffff#64 0#64 0#64 0#64 rfl,
        rfl, gwSeats_domain_of_one _, by decide⟩⟩
  · refine ⟨⟨[1#64], 0#64, 0#64, 0#64, _, hreach1,
        seats_release_accept_valid 1#64 0#64 0#64 0#64 (by decide) rfl,
        rfl, gwSeats_domain_of_one _, by decide⟩,
      fun _ => ⟨[0#64], 0#64, 0#64, 0#64, _, hreach0,
        seats_release_reject_valid 0#64 0#64 0#64 0#64 (by decide),
        rfl, gwSeats_domain_of_one _, by decide⟩⟩

/-- Child `gw_ledger` satisfies hardened init-reachable non-vacuity (`machineSpecNonVacuousInit`),
    witnessed from `init = [100, 0, 0, 0]` via `debit_to_treasury(0, 10) -> [90, 10, 0, 0]`
    and `refund_from_treasury(0, 10) -> [100, 0, 0, 0]`. -/
private theorem gwLedger_non_vacuous_init : machineSpecNonVacuousInit gwLedgerSpec := by
  have hlegacy : machineSpecNonVacuous gwLedgerSpec :=
    paymentGateway_non_vacuous_v2_legacy.2.2.2.2.2.2.1 gwLedgerSpec (by simp [paymentGatewaySpec])
  have hdom0 : machineDomain gwLedgerSpec [100#64, 0#64, 0#64, 0#64] :=
    gwLedger_domain_of_four 100#64 0#64 0#64 0#64
  have hdom1 : machineDomain gwLedgerSpec [90#64, 10#64, 0#64, 0#64] :=
    gwLedger_domain_of_four 90#64 10#64 0#64 0#64
  have hreach0 : ReachableFromInit gwLedgerSpec [100#64, 0#64, 0#64, 0#64] :=
    ReachableFromInit.init hdom0
  have hdebit0 : denoteMachineValid gwLedgerSpec [100#64, 0#64, 0#64, 0#64] 0#64 0#64 10#64 0#64
      {{ status := 0#64, reply := 90#64,
        postState := [90#64, 10#64, 0#64, 0#64],
        effects := [{{ tag := 0#64, arg0 := 0#64, arg1 := 90#64, arg2 := 0#64 }}] }} := by
    simpa [balAt, setBal] using
      ledger_debit_accept_valid 100#64 0#64 0#64 0#64 0#64 10#64 0#64 (Or.inl rfl) rfl rfl
  have hreach1 : ReachableFromInit gwLedgerSpec [90#64, 10#64, 0#64, 0#64] :=
    @ReachableFromInit.step gwLedgerSpec [100#64, 0#64, 0#64, 0#64] [90#64, 10#64, 0#64, 0#64]
      0#64 90#64 (0#64, 10#64, 0#64) [{{ tag := 0#64, arg0 := 0#64, arg1 := 90#64, arg2 := 0#64 }}]
      hreach0 ⟨hdom1, by decide, hdebit0⟩
  have hrefund1 : denoteMachineValid gwLedgerSpec [90#64, 10#64, 0#64, 0#64] 1#64 0#64 10#64 0#64
      {{ status := 0#64, reply := 100#64,
        postState := [100#64, 0#64, 0#64, 0#64],
        effects := [{{ tag := 0#64, arg0 := 0#64, arg1 := 100#64, arg2 := 0#64 }}] }} := by
    simpa [balAt, setBal] using
      ledger_refund_accept_valid 90#64 10#64 0#64 0#64 0#64 10#64 0#64 (Or.inl rfl) rfl rfl
  refine ⟨hlegacy, hdom0, fun h hh => ?_⟩
  simp only [gwLedgerSpec, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · refine ⟨⟨[100#64, 0#64, 0#64, 0#64], 0#64, 10#64, 0#64, _, hreach0, hdebit0, rfl, hdom1, by decide⟩,
      fun _ => ⟨[100#64, 0#64, 0#64, 0#64], 2#64, 10#64, 0#64, _, hreach0,
        ledger_debit_reject_valid 100#64 0#64 0#64 0#64 2#64 10#64 0#64
          (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl (by decide)⟩)),
        rfl, hdom0, by decide⟩⟩
  · refine ⟨⟨[90#64, 10#64, 0#64, 0#64], 0#64, 10#64, 0#64, _, hreach1, hrefund1, rfl, hdom0, by decide⟩,
      fun _ => ⟨[100#64, 0#64, 0#64, 0#64], 0#64, 10#64, 0#64, _, hreach0,
        ledger_refund_reject_valid 100#64 0#64 0#64 0#64 0#64 10#64 0#64
          (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl (by decide)⟩)),
        rfl, hdom0, by decide⟩⟩

/-- `specs/machines/payment_gateway.wrela` with `gw_ledger.bal = [100, 0, 0, 0]` satisfies hardened
    init-reachable constitutional non-vacuity (`WrelaCore.Constitution.NonVacuous` /
    `composeSpecNonVacuousInit`):
    - `init = [0, 100, 0, 0, 0]` satisfies `bal[1] = 0 == popcount(0) * 10`;
    - `book(0)` accepts from init -> `[1, 90, 10, 0, 0]` and rejects on `book(2)` at init;
    - `cancel(0, 0)` accepts from reachable `[1, 90, 10, 0, 0]` -> `[0, 100, 0, 0, 0]`
      and rejects on `cancel(0, 0)` at init. -/
private theorem paymentGateway_non_vacuous_init :
    WrelaCore.Constitution.NonVacuous (.compose paymentGatewaySpec) := by
  have hdom0 : composeDomain paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] :=
    composeDomain_five 0#64 100#64 0#64 0#64 0#64 rfl
  have hdom1 : composeDomain paymentGatewaySpec [1#64, 90#64, 10#64, 0#64, 0#64] :=
    composeDomain_five 1#64 90#64 10#64 0#64 0#64 rfl
  have hreach0 : ComposeReachableFromInit paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] :=
    ComposeReachableFromInit.init hdom0
  have hbook0 : denoteComposeValid paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] 0#64 0#64 0#64 0#64
      {{ status := 0#64, reply := 0#64,
        postState := [1#64, 90#64, 10#64, 0#64, 0#64],
        effects := [{{ tag := 0#64, arg0 := 0#64, arg1 := 90#64, arg2 := 0#64 }}] }} := by
    simpa [balAt, setBal] using
      compose_book_accept_valid 0#64 100#64 0#64 0#64 0#64 0#64 0#64 0#64 0
        (by decide) rfl (fun k hk => by omega) (Or.inl rfl) rfl rfl
  have hreach1 : ComposeReachableFromInit paymentGatewaySpec [1#64, 90#64, 10#64, 0#64, 0#64] :=
    @ComposeReachableFromInit.step paymentGatewaySpec
      [0#64, 100#64, 0#64, 0#64, 0#64] [1#64, 90#64, 10#64, 0#64, 0#64]
      0#64 0#64 (0#64, 0#64, 0#64) [{{ tag := 0#64, arg0 := 0#64, arg1 := 90#64, arg2 := 0#64 }}]
      hreach0 ⟨hdom1, by decide, hbook0⟩
  have hcancel1 : denoteComposeValid paymentGatewaySpec [1#64, 90#64, 10#64, 0#64, 0#64] 1#64 0#64 0#64 0#64
      {{ status := 0#64, reply := 0#64,
        postState := [0#64, 100#64, 0#64, 0#64, 0#64],
        effects := [{{ tag := 0#64, arg0 := 0#64, arg1 := 100#64, arg2 := 0#64 }}] }} := by
    simpa [balAt, setBal] using
      compose_cancel_accept_valid 1#64 90#64 10#64 0#64 0#64 0#64 0#64 0#64
        (by decide) rfl (Or.inl rfl) rfl rfl
  have hbookRej : denoteComposeValid paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] 0#64 2#64 0#64 0#64
      (machineReject [0#64, 100#64, 0#64, 0#64, 0#64]) :=
    compose_book_reject_ledger_valid 0#64 100#64 0#64 0#64 0#64 2#64 0#64 0#64
      (by decide) (Or.inr (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl (by decide)⟩))
  have hcancelRej : denoteComposeValid paymentGatewaySpec [0#64, 100#64, 0#64, 0#64, 0#64] 1#64 0#64 0#64 0#64
      (machineReject [0#64, 100#64, 0#64, 0#64, 0#64]) :=
    compose_cancel_reject_seats_valid 0#64 100#64 0#64 0#64 0#64 0#64 0#64 0#64 (by decide)
  refine ⟨paymentGateway_non_vacuous_v2_legacy, hdom0, ?_, ?_⟩
  · intro c hc
    simp only [paymentGatewaySpec, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact gwSeats_non_vacuous_init
    · exact gwLedger_non_vacuous_init
  · intro eh heh
    simp only [paymentGatewaySpec, List.mem_cons, List.not_mem_nil, or_false] at heh
    rcases heh with rfl | rfl
    · refine ⟨⟨[0#64, 100#64, 0#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hreach0, hbook0, rfl, hdom1, by decide⟩,
        fun _ => ⟨[0#64, 100#64, 0#64, 0#64, 0#64], 2#64, 0#64, 0#64, _, hreach0, hbookRej, rfl, hdom0, by decide⟩⟩
    · refine ⟨⟨[1#64, 90#64, 10#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hreach1, hcancel1, rfl, hdom0, by decide⟩,
        fun _ => ⟨[0#64, 100#64, 0#64, 0#64, 0#64], 0#64, 0#64, 0#64, _, hreach0, hcancelRej, rfl, hdom0, by decide⟩⟩
"""


def emit_fused_solution_lean(words: List[int], bound: ConstCostBound) -> str:
    words_lean = fmt_words_lean(words)
    cost_lean = bound.to_lean_literal()
    allbase_lean = _emit_allbase_and_noseed_block("candidateWords", words)
    return f"""import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact :
    candidateWords = {words_lean} := rfl

theorem candidate_cost_exact :
    candidateCostBound = {cost_lean} := rfl
{SHARED_SPEC_AND_MATH_LEAN}
{allbase_lean}

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem readOutWords_five (m : Word → BitVec 8) :
    readOutWords m 5 =
      [readDword m OUT_BASE,
       readDword m (OUT_BASE + 8#64),
       readDword m (OUT_BASE + 16#64),
       readDword m (OUT_BASE + 24#64),
       readDword m (OUT_BASE + 32#64)] := rfl

private theorem readEffects_one (m : Word → BitVec 8) :
    readEffects m 1 =
      [{{ tag := readDword m EFFECT_BASE,
          arg0 := readDword m (EFFECT_BASE + 8#64),
          arg1 := readDword m (EFFECT_BASE + 16#64),
          arg2 := readDword m (EFFECT_BASE + 24#64) }}] := rfl

private theorem fused_copy_in_to_out (t b0 b1 b2 b3 : Word) :
    let m0 := initMemWords IN_BASE [t, b0, b1, b2, b3]
    let m1 := writeDword m0 (OUT_BASE + BitVec.signExtend 64 0#12) t
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) b0
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) b1
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) b2
    let m5 := writeDword m4 (OUT_BASE + BitVec.signExtend 64 32#12) b3
    readOutWords m5 5 = [t, b0, b1, b2, b3] ∧
    readDword m5 (IN_BASE + 8#64) = b0 ∧
    readDword m5 (IN_BASE + 24#64) = b2 ∧
    readDword m5 (IN_BASE + 32#64) = b3 := by
  dsimp only
  have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
  have h8 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + 8#64 := rfl
  have h16 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + 16#64 := rfl
  have h24 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + 24#64 := rfl
  have h32 : OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + 32#64 := rfl
  rw [h0, h8, h16, h24, h32]
  have hd : ∀ (m : Word → BitVec 8) (a b v : Word),
      (a.toNat + 8 ≤ 2 ^ 64) → (b.toNat + 8 ≤ 2 ^ 64) →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      readDword (writeDword m a v) b = readDword m b := readDword_writeDword_disjoint
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readOutWords_five]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
          hd _ _ _ _ (by decide) (by decide) (by decide),
          hd _ _ _ _ (by decide) (by decide) (by decide),
          hd _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
          hd _ _ _ _ (by decide) (by decide) (by decide),
          hd _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
          hd _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _
  · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 1 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 3 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  · rw [hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide),
        hd _ _ _ _ (by decide) (by decide) (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 4 (by simp) (by unfold MAX_ARRAY_LEN; simp)

private theorem rd_wd_step (m : Word → BitVec 8) (a b v : Word)
    (h : a.toNat + 8 ≤ 2 ^ 64 ∧ b.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)) :
    readDword (writeDword m a v) b = readDword m b :=
  readDword_writeDword_disjoint m a b v h.1 h.2.1 h.2.2

private theorem fused_commit_mem_aux (m : Word → BitVec 8)
    (t b0 b1 b2 b3 t' buyer newB newB1 addrB : Word)
    (hout : readOutWords m 5 = [t, b0, b1, b2, b3])
    (haddr : OUT_BASE + (buyer <<< 3) + BitVec.signExtend 64 8#12 = addrB)
    (hcases : (buyer = 0#64 ∧ addrB = OUT_BASE + 8#64) ∨
              (buyer = 2#64 ∧ addrB = OUT_BASE + 24#64) ∨
              (buyer = 3#64 ∧ addrB = OUT_BASE + 32#64)) :
    let m1 := writeDword m (OUT_BASE + BitVec.signExtend 64 0#12) t'
    let m2 := writeDword m1 (OUT_BASE + (buyer <<< 3) + BitVec.signExtend 64 8#12) newB
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) newB1
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.signExtend 64 0#12) 0#64
    let m5 := writeDword m4 (EFFECT_BASE + BitVec.signExtend 64 8#12) buyer
    let m6 := writeDword m5 (EFFECT_BASE + BitVec.signExtend 64 16#12) newB
    let m7 := writeDword m6 (EFFECT_BASE + BitVec.signExtend 64 24#12) 0#64
    readOutWords m7 5 = t' :: setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffects m7 1 = [{{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }}] := by
  dsimp only
  rw [readOutWords_five] at hout
  simp only [List.cons.injEq, and_true] at hout
  obtain ⟨_, hmb0, _, hmb2, hmb3⟩ := hout
  have ho0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
  have ho16 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + 16#64 := rfl
  have he0 : EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE := rfl
  have he8 : EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + 8#64 := rfl
  have he16 : EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + 16#64 := rfl
  have he24 : EFFECT_BASE + BitVec.signExtend 64 24#12 = EFFECT_BASE + 24#64 := rfl
  rw [ho0, haddr, ho16, he0, he8, he16, he24]
  have heff_ok : ∀ (m_in : Word → BitVec 8) (byr nb : Word),
      readEffects
        (writeDword (writeDword (writeDword (writeDword m_in EFFECT_BASE 0#64)
          (EFFECT_BASE + 8#64) byr) (EFFECT_BASE + 16#64) nb) (EFFECT_BASE + 24#64) 0#64) 1 =
        [{{ tag := 0#64, arg0 := byr, arg1 := nb, arg2 := 0#64 }}] := by
    intro m_in byr nb
    rw [readEffects_one]
    simp only [List.cons.injEq, EffectRecord.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _
  have hpeel4 : ∀ (m_in : Word → BitVec 8) (byr nb a : Word),
      (a = OUT_BASE ∨ a = OUT_BASE + 8#64 ∨ a = OUT_BASE + 16#64 ∨ a = OUT_BASE + 24#64 ∨ a = OUT_BASE + 32#64) →
      readDword
        (writeDword (writeDword (writeDword (writeDword m_in EFFECT_BASE 0#64)
          (EFFECT_BASE + 8#64) byr) (EFFECT_BASE + 16#64) nb) (EFFECT_BASE + 24#64) 0#64) a =
        readDword m_in a := by
    intro m_in byr nb a ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> (
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)])
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, heff_ok _ _ _⟩
    rw [readOutWords_five]
    simp only [setBal, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpeel4 _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, heff_ok _ _ _⟩
    rw [readOutWords_five]
    simp only [setBal, h20_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpeel4 _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, heff_ok _ _ _⟩
    rw [readOutWords_five]
    simp only [setBal, h30_ne, h32_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpeel4 _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]

private theorem fused_commit_mem (m : Word → BitVec 8)
    (t b0 b1 b2 b3 t' buyer newB newB1 : Word)
    (hout : readOutWords m 5 = [t, b0, b1, b2, b3])
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) :
    let m1 := writeDword m (OUT_BASE + BitVec.signExtend 64 0#12) t'
    let m2 := writeDword m1 (OUT_BASE + (buyer <<< 3) + BitVec.signExtend 64 8#12) newB
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) newB1
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.signExtend 64 0#12) 0#64
    let m5 := writeDword m4 (EFFECT_BASE + BitVec.signExtend 64 8#12) buyer
    let m6 := writeDword m5 (EFFECT_BASE + BitVec.signExtend 64 16#12) newB
    let m7 := writeDword m6 (EFFECT_BASE + BitVec.signExtend 64 24#12) 0#64
    readOutWords m7 5 = t' :: setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffects m7 1 = [{{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }}] := by
  rcases hb with rfl | rfl | rfl
  · exact fused_commit_mem_aux m t b0 b1 b2 b3 t' 0#64 newB newB1 (OUT_BASE + 8#64) hout rfl (Or.inl ⟨rfl, rfl⟩)
  · exact fused_commit_mem_aux m t b0 b1 b2 b3 t' 2#64 newB newB1 (OUT_BASE + 24#64) hout rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact fused_commit_mem_aux m t b0 b1 b2 b3 t' 3#64 newB newB1 (OUT_BASE + 32#64) hout rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem fused_commit_cancel_mem_aux (m : Word → BitVec 8)
    (t b0 b1 b2 b3 t' buyer newB newB1 addrB : Word)
    (hout : readOutWords m 5 = [t, b0, b1, b2, b3])
    (haddr : OUT_BASE + (buyer <<< 3) + BitVec.signExtend 64 8#12 = addrB)
    (hcases : (buyer = 0#64 ∧ addrB = OUT_BASE + 8#64) ∨
              (buyer = 2#64 ∧ addrB = OUT_BASE + 24#64) ∨
              (buyer = 3#64 ∧ addrB = OUT_BASE + 32#64)) :
    let m1 := writeDword m (OUT_BASE + BitVec.signExtend 64 0#12) t'
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 16#12) newB1
    let m3 := writeDword m2 (OUT_BASE + (buyer <<< 3) + BitVec.signExtend 64 8#12) newB
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.signExtend 64 0#12) 0#64
    let m5 := writeDword m4 (EFFECT_BASE + BitVec.signExtend 64 8#12) buyer
    let m6 := writeDword m5 (EFFECT_BASE + BitVec.signExtend 64 16#12) newB
    let m7 := writeDword m6 (EFFECT_BASE + BitVec.signExtend 64 24#12) 0#64
    readOutWords m7 5 = t' :: setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffects m7 1 = [{{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }}] := by
  dsimp only
  rw [readOutWords_five] at hout
  simp only [List.cons.injEq, and_true] at hout
  obtain ⟨_, hmb0, _, hmb2, hmb3⟩ := hout
  have ho0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
  have ho16 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + 16#64 := rfl
  have he0 : EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE := rfl
  have he8 : EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + 8#64 := rfl
  have he16 : EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + 16#64 := rfl
  have he24 : EFFECT_BASE + BitVec.signExtend 64 24#12 = EFFECT_BASE + 24#64 := rfl
  rw [ho0, haddr, ho16, he0, he8, he16, he24]
  have heff_ok : ∀ (m_in : Word → BitVec 8) (byr nb : Word),
      readEffects
        (writeDword (writeDword (writeDword (writeDword m_in EFFECT_BASE 0#64)
          (EFFECT_BASE + 8#64) byr) (EFFECT_BASE + 16#64) nb) (EFFECT_BASE + 24#64) 0#64) 1 =
        [{{ tag := 0#64, arg0 := byr, arg1 := nb, arg2 := 0#64 }}] := by
    intro m_in byr nb
    rw [readEffects_one]
    simp only [List.cons.injEq, EffectRecord.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _
  have hpeel4 : ∀ (m_in : Word → BitVec 8) (byr nb a : Word),
      (a = OUT_BASE ∨ a = OUT_BASE + 8#64 ∨ a = OUT_BASE + 16#64 ∨ a = OUT_BASE + 24#64 ∨ a = OUT_BASE + 32#64) →
      readDword
        (writeDword (writeDword (writeDword (writeDword m_in EFFECT_BASE 0#64)
          (EFFECT_BASE + 8#64) byr) (EFFECT_BASE + 16#64) nb) (EFFECT_BASE + 24#64) 0#64) a =
        readDword m_in a := by
    intro m_in byr nb a ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> (
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)])
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, heff_ok _ _ _⟩
    rw [readOutWords_five]
    simp only [setBal, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpeel4 _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inl rfl)), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, heff_ok _ _ _⟩
    rw [readOutWords_five]
    simp only [setBal, h20_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpeel4 _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, heff_ok _ _ _⟩
    rw [readOutWords_five]
    simp only [setBal, h30_ne, h32_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hpeel4 _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [hpeel4 _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), readDword_writeDword_same]

private theorem fused_commit_cancel_mem (m : Word → BitVec 8)
    (t b0 b1 b2 b3 t' buyer newB newB1 : Word)
    (hout : readOutWords m 5 = [t, b0, b1, b2, b3])
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) :
    let m1 := writeDword m (OUT_BASE + BitVec.signExtend 64 0#12) t'
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 16#12) newB1
    let m3 := writeDword m2 (OUT_BASE + (buyer <<< 3) + BitVec.signExtend 64 8#12) newB
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.signExtend 64 0#12) 0#64
    let m5 := writeDword m4 (EFFECT_BASE + BitVec.signExtend 64 8#12) buyer
    let m6 := writeDword m5 (EFFECT_BASE + BitVec.signExtend 64 16#12) newB
    let m7 := writeDword m6 (EFFECT_BASE + BitVec.signExtend 64 24#12) 0#64
    readOutWords m7 5 = t' :: setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffects m7 1 = [{{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }}] := by
  rcases hb with rfl | rfl | rfl
  · exact fused_commit_cancel_mem_aux m t b0 b1 b2 b3 t' 0#64 newB newB1 (OUT_BASE + 8#64) hout rfl (Or.inl ⟨rfl, rfl⟩)
  · exact fused_commit_cancel_mem_aux m t b0 b1 b2 b3 t' 2#64 newB newB1 (OUT_BASE + 24#64) hout rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact fused_commit_cancel_mem_aux m t b0 b1 b2 b3 t' 3#64 newB newB1 (OUT_BASE + 32#64) hout rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect {PAYMENT_GATEWAY_SPEC_EXACT} candidateWords candidateCostBound := by
  change TotalCorrect (.compose paymentGatewaySpec) candidateWords candidateCostBound
  refine totalCorrectAtFrame_compose_of_noSeed (by decide) (by decide) (by decide)
    child_invariants_preserved candidateWords_noSeed fun st cmd a0 a1 a2 hdom => ?_
  obtain ⟨t, b0, b1, b2, b3, rfl, hinv⟩ := composeDomain_elim st hdom
  -- Code fetches for all 101 instructions
  have hcode0   := fetch_at 0   _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1   := fetch_at 1   _ (.LD   .x28 .x10 8#12) rfl rfl (by decide)
  have hcode2   := fetch_at 2   _ (.LD   .x6  .x10 16#12) rfl rfl (by decide)
  have hcode3   := fetch_at 3   _ (.LD   .x29 .x10 24#12) rfl rfl (by decide)
  have hcode4   := fetch_at 4   _ (.LD   .x30 .x10 32#12) rfl rfl (by decide)
  have hcode5   := fetch_at 5   _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
  have hcode6   := fetch_at 6   _ (.SD   .x16 .x28 8#12) rfl rfl (by decide)
  have hcode7   := fetch_at 7   _ (.SD   .x16 .x6  16#12) rfl rfl (by decide)
  have hcode8   := fetch_at 8   _ (.SD   .x16 .x29 24#12) rfl rfl (by decide)
  have hcode9   := fetch_at 9   _ (.SD   .x16 .x30 32#12) rfl rfl (by decide)
  have hcode10  := fetch_at 10  _ (.BNE  .x12 .x0  216#13) rfl rfl (by decide)
  have hcode11  := fetch_at 11  _ (.XORI .x7  .x5  0xfff#12) rfl rfl (by decide)
  have hcode12  := fetch_at 12  _ (.BEQ  .x7  .x0  340#13) rfl rfl (by decide)
  have hcode13  := fetch_at 13  _ (.ADDI .x28 .x0  4#12) rfl rfl (by decide)
  have hcode14  := fetch_at 14  _ (.BGEU .x13 .x28 332#13) rfl rfl (by decide)
  have hcode15  := fetch_at 15  _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode16  := fetch_at 16  _ (.BEQ  .x13 .x28 324#13) rfl rfl (by decide)
  have hcode17  := fetch_at 17  _ (.SLLI .x27 .x13 3#6) rfl rfl (by decide)
  have hcode18  := fetch_at 18  _ (.ADD  .x29 .x10 .x27) rfl rfl (by decide)
  have hcode19  := fetch_at 19  _ (.LD   .x30 .x29 8#12) rfl rfl (by decide)
  have hcode20  := fetch_at 20  _ (.ADDI .x31 .x0  10#12) rfl rfl (by decide)
  have hcode21  := fetch_at 21  _ (.BLTU .x30 .x31 304#13) rfl rfl (by decide)
  have hcode22  := fetch_at 22  _ (.ADD  .x29 .x6  .x31) rfl rfl (by decide)
  have hcode23  := fetch_at 23  _ (.BLTU .x29 .x6  296#13) rfl rfl (by decide)
  have hcode24  := fetch_at 24  _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode25  := fetch_at 25  _ (.SLLI .x28 .x7  32#6) rfl rfl (by decide)
  have hcode26  := fetch_at 26  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode27  := fetch_at 27  _ (.SRLI .x7  .x7  32#6) rfl rfl (by decide)
  have hcode28  := fetch_at 28  _ (.ADDI .x11 .x11 32#12) rfl rfl (by decide)
  have hcode29  := fetch_at 29  _ (.SLLI .x28 .x7  48#6) rfl rfl (by decide)
  have hcode30  := fetch_at 30  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode31  := fetch_at 31  _ (.SRLI .x7  .x7  16#6) rfl rfl (by decide)
  have hcode32  := fetch_at 32  _ (.ADDI .x11 .x11 16#12) rfl rfl (by decide)
  have hcode33  := fetch_at 33  _ (.SLLI .x28 .x7  56#6) rfl rfl (by decide)
  have hcode34  := fetch_at 34  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode35  := fetch_at 35  _ (.SRLI .x7  .x7  8#6) rfl rfl (by decide)
  have hcode36  := fetch_at 36  _ (.ADDI .x11 .x11 8#12) rfl rfl (by decide)
  have hcode37  := fetch_at 37  _ (.SLLI .x28 .x7  60#6) rfl rfl (by decide)
  have hcode38  := fetch_at 38  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode39  := fetch_at 39  _ (.SRLI .x7  .x7  4#6) rfl rfl (by decide)
  have hcode40  := fetch_at 40  _ (.ADDI .x11 .x11 4#12) rfl rfl (by decide)
  have hcode41  := fetch_at 41  _ (.SLLI .x28 .x7  62#6) rfl rfl (by decide)
  have hcode42  := fetch_at 42  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode43  := fetch_at 43  _ (.SRLI .x7  .x7  2#6) rfl rfl (by decide)
  have hcode44  := fetch_at 44  _ (.ADDI .x11 .x11 2#12) rfl rfl (by decide)
  have hcode45  := fetch_at 45  _ (.SLLI .x28 .x7  63#6) rfl rfl (by decide)
  have hcode46  := fetch_at 46  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
  have hcode47  := fetch_at 47  _ (.SRLI .x7  .x7  1#6) rfl rfl (by decide)
  have hcode48  := fetch_at 48  _ (.ADDI .x11 .x11 1#12) rfl rfl (by decide)
  have hcode49  := fetch_at 49  _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode50  := fetch_at 50  _ (.SLL  .x28 .x28 .x11) rfl rfl (by decide)
  have hcode51  := fetch_at 51  _ (.OR   .x5  .x5  .x28) rfl rfl (by decide)
  have hcode52  := fetch_at 52  _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
  have hcode53  := fetch_at 53  _ (.SUB  .x30 .x30 .x31) rfl rfl (by decide)
  have hcode54  := fetch_at 54  _ (.ADD  .x28 .x16 .x27) rfl rfl (by decide)
  have hcode55  := fetch_at 55  _ (.SD   .x28 .x30 8#12) rfl rfl (by decide)
  have hcode56  := fetch_at 56  _ (.SD   .x16 .x29 16#12) rfl rfl (by decide)
  have hcode57  := fetch_at 57  _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
  have hcode58  := fetch_at 58  _ (.SD   .x17 .x13 8#12) rfl rfl (by decide)
  have hcode59  := fetch_at 59  _ (.SD   .x17 .x30 16#12) rfl rfl (by decide)
  have hcode60  := fetch_at 60  _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
  have hcode61  := fetch_at 61  _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode62  := fetch_at 62  _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
  have hcode63  := fetch_at 63  _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode64  := fetch_at 64  _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode65  := fetch_at 65  _ (.BNE  .x12 .x28 128#13) rfl rfl (by decide)
  have hcode66  := fetch_at 66  _ (.ADDI .x29 .x0  64#12) rfl rfl (by decide)
  have hcode67  := fetch_at 67  _ (.BGEU .x13 .x29 120#13) rfl rfl (by decide)
  have hcode68  := fetch_at 68  _ (.SRL  .x29 .x5  .x13) rfl rfl (by decide)
  have hcode69  := fetch_at 69  _ (.ANDI .x29 .x29 1#12) rfl rfl (by decide)
  have hcode70  := fetch_at 70  _ (.BEQ  .x29 .x0  108#13) rfl rfl (by decide)
  have hcode71  := fetch_at 71  _ (.ADDI .x29 .x0  4#12) rfl rfl (by decide)
  have hcode72  := fetch_at 72  _ (.BGEU .x14 .x29 100#13) rfl rfl (by decide)
  have hcode73  := fetch_at 73  _ (.BEQ  .x14 .x28 96#13) rfl rfl (by decide)
  have hcode74  := fetch_at 74  _ (.ADDI .x31 .x0  10#12) rfl rfl (by decide)
  have hcode75  := fetch_at 75  _ (.BLTU .x6  .x31 88#13) rfl rfl (by decide)
  have hcode76  := fetch_at 76  _ (.SLLI .x29 .x14 3#6) rfl rfl (by decide)
  have hcode77  := fetch_at 77  _ (.ADD  .x30 .x10 .x29) rfl rfl (by decide)
  have hcode78  := fetch_at 78  _ (.LD   .x30 .x30 8#12) rfl rfl (by decide)
  have hcode79  := fetch_at 79  _ (.ADD  .x7  .x30 .x31) rfl rfl (by decide)
  have hcode80  := fetch_at 80  _ (.BLTU .x7  .x30 68#13) rfl rfl (by decide)
  have hcode81  := fetch_at 81  _ (.SLL  .x28 .x28 .x13) rfl rfl (by decide)
  have hcode82  := fetch_at 82  _ (.XORI .x28 .x28 0xfff#12) rfl rfl (by decide)
  have hcode83  := fetch_at 83  _ (.AND  .x5  .x5  .x28) rfl rfl (by decide)
  have hcode84  := fetch_at 84  _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
  have hcode85  := fetch_at 85  _ (.SUB  .x6  .x6  .x31) rfl rfl (by decide)
  have hcode86  := fetch_at 86  _ (.SD   .x16 .x6  16#12) rfl rfl (by decide)
  have hcode87  := fetch_at 87  _ (.ADD  .x29 .x16 .x29) rfl rfl (by decide)
  have hcode88  := fetch_at 88  _ (.SD   .x29 .x7  8#12) rfl rfl (by decide)
  have hcode89  := fetch_at 89  _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
  have hcode90  := fetch_at 90  _ (.SD   .x17 .x14 8#12) rfl rfl (by decide)
  have hcode91  := fetch_at 91  _ (.SD   .x17 .x7  16#12) rfl rfl (by decide)
  have hcode92  := fetch_at 92  _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
  have hcode93  := fetch_at 93  _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode94  := fetch_at 94  _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode95  := fetch_at 95  _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
  have hcode96  := fetch_at 96  _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode97  := fetch_at 97  _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hcode98  := fetch_at 98  _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode99  := fetch_at 99  _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
  have hcode100 := fetch_at 100 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)

  -- Reject epilogue helper (words 97..100, pc = CODE_BASE + 388#64)
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 388#64 →
      s.getReg .x1 = HALT_ADDR →
      readOutWords s.mem 5 = [t, b0, b1, b2, b3] →
      ∃ s', stepN 4 s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 1#64 ∧
        s'.getReg .x11 = 0#64 ∧
        s'.getReg .x12 = 0#64 ∧
        readOutWords s'.mem 5 = [t, b0, b1, b2, b3] ∧
        s'.cost = s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }} := by
    intro s hsc hpc hx1 hout
    obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hcode97))
    have hr1_pc : r1.pc = CODE_BASE + 392#64 := by rw [hr1_pc', hpc]; rfl
    obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r1 .x11 .x0 0#12 (by rw [hr1_code', hsc, hr1_pc]; exact hcode98))
    have hr2_pc : r2.pc = CODE_BASE + 396#64 := by rw [hr2_pc', hr1_pc]; rfl
    obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r2 .x12 .x0 0#12 (by rw [hr2_code', hr1_code', hsc, hr2_pc]; exact hcode99))
    have hr3_pc : r3.pc = CODE_BASE + 400#64 := by rw [hr3_pc', hr2_pc]; rfl
    have hr3_x1 : r3.getReg .x1 = HALT_ADDR := by simp [hr3_reg, hr2_reg, hr1_reg, hx1]
    have hr4_raw := step_JALR r3 .x0 .x1 0#12 (by rw [hr3_code', hr2_code', hr1_code', hsc, hr3_pc]; exact hcode100) (by rw [hr3_x1]; rfl)
    simp only [MachineState.setReg_x0] at hr4_raw
    obtain ⟨r4, hr4, hr4_pc', _, hr4_mem', hr4_cost, hr4_reg⟩ := mk_step_pc hr4_raw
    refine ⟨r4, by rw [stepN_cons 3 s r1 hr1, stepN_cons 2 r1 r2 hr2, stepN_cons 1 r2 r3 hr3, stepN_cons 0 r3 r4 hr4, stepN_zero],
      by rw [hr4_pc', hr3_x1]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, hr1_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, ↓reduceIte]; rfl,
      by rw [hr4_mem', hr3_mem', hr2_mem', hr1_mem']; exact hout,
      by rw [hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩

  -- 6-stage binary-search ctz stage lemma (for x7 = inv >>> pos, x11 = pos)
  have hctz_stage : ∀ (base_pc : Word) (k : Nat) (sh_hi sh_lo : BitVec 6) (imm_k : BitVec 12)
      (hk1 : 1 ≤ k) (hk64 : k < 64)
      (hhi : sh_hi.toNat = 64 - k) (hlo : sh_lo.toNat = k)
      (himm : (BitVec.signExtend 64 imm_k).toNat = k)
      (halign : isAlignedPC (base_pc + 4#64 + BitVec.signExtend 64 12#13) = true)
      (hskip_pc : base_pc + 4#64 + BitVec.signExtend 64 12#13 = base_pc + 16#64)
      (hfall_pc : base_pc + 4#64 + 4#64 + 4#64 + 4#64 = base_pc + 16#64)
      (s : MachineState) (pos : Nat) (inv : Word) (m_snap : Word → BitVec 8)
      (v27 v29 v30 v31 : Word),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = m_snap →
      s.code base_pc = some (encode (.SLLI .x28 .x7 sh_hi)) →
      s.code (base_pc + 4#64) = some (encode (.BNE .x28 .x0 12#13)) →
      s.code (base_pc + 4#64 + 4#64) = some (encode (.SRLI .x7 .x7 sh_lo)) →
      s.code (base_pc + 4#64 + 4#64 + 4#64) = some (encode (.ADDI .x11 .x11 imm_k)) →
      s.pc = base_pc →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = t →
      s.getReg .x13 = a0 →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x17 = EFFECT_BASE →
      s.getReg .x27 = v27 →
      s.getReg .x29 = v29 →
      s.getReg .x30 = v30 →
      s.getReg .x31 = v31 →
      pos + 2 * k ≤ 64 →
      s.getReg .x7 = inv >>> pos →
      s.getReg .x11 = BitVec.ofNat 64 pos →
      (∃ j : Nat, j < 2 * k ∧ inv.getLsbD (pos + j) = true) →
      (∀ j : Nat, j < pos → inv.getLsbD j = false) →
      ∃ st_n s' pos', stepN st_n s = some s' ∧
        s'.pc = base_pc + 16#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = m_snap ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = t ∧
        s'.getReg .x13 = a0 ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.getReg .x17 = EFFECT_BASE ∧
        s'.getReg .x27 = v27 ∧
        s'.getReg .x29 = v29 ∧
        s'.getReg .x30 = v30 ∧
        s'.getReg .x31 = v31 ∧
        pos' + k ≤ 64 ∧
        s'.getReg .x7 = inv >>> pos' ∧
        s'.getReg .x11 = BitVec.ofNat 64 pos' ∧
        (∃ j : Nat, j < k ∧ inv.getLsbD (pos' + j) = true) ∧
        (∀ j : Nat, j < pos' → inv.getLsbD j = false) ∧
        s'.cost.le (s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }}) := by
    intro base_pc k sh_hi sh_lo imm_k hk1 hk64 hhi hlo himm halign hskip_pc hfall_pc
      s pos inv m_snap v27 v29 v30 v31 hsc hsm hc0 hc1 hc2 hc3 hpc hx1 hx5 hx13 hx16 hx17
      hx27 hx29 hx30 hx31 hbound hx7 hx11 hex hbef
    obtain ⟨s1, hs1, hs1_pc', hs1_code', hs1_mem', hs1_cost, hs1_reg⟩ :=
      mk_step_reg (by decide) (step_SLLI s .x28 .x7 sh_hi (by rw [hpc]; exact hc0))
    have hs1_pc : s1.pc = base_pc + 4#64 := by rw [hs1_pc', hpc]
    have hs1_x28 : s1.getReg .x28 = (inv >>> pos) <<< (64 - k) := by
      rw [hs1_reg]; simp [hx7, hhi]
    have hs2_raw := step_BNE s1 .x28 .x0 12#13 (by rw [hs1_code', hs1_pc]; exact hc1) (by decide) (fun _ => by rw [hs1_pc]; exact halign)
    by_cases hz : (inv >>> pos) <<< (64 - k) = 0#64
    · have hne_f : (s1.getReg .x28 != s1.getReg .x0) = false := by rw [hs1_x28, hz]; rfl
      rw [hne_f] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
      obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ := mk_step_pc hs2_raw
      have hs2_pc : s2.pc = base_pc + 4#64 + 4#64 := by rw [hs2_pc', hs1_pc]
      obtain ⟨s3, hs3, hs3_pc', hs3_code', hs3_mem', hs3_cost, hs3_reg⟩ :=
        mk_step_reg (by decide) (step_SRLI s2 .x7 .x7 sh_lo (by rw [hs2_code', hs1_code', hs2_pc]; exact hc2))
      have hs3_pc : s3.pc = base_pc + 4#64 + 4#64 + 4#64 := by rw [hs3_pc', hs2_pc]
      obtain ⟨s4, hs4, hs4_pc', hs4_code', hs4_mem', hs4_cost, hs4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x11 .x11 imm_k (by rw [hs3_code', hs2_code', hs1_code', hs3_pc]; exact hc3))
      have hlow_zero : ∀ j : Nat, j < k → inv.getLsbD (pos + j) = false := by
        intro j hj
        have h := (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mp hz j hj
        rw [BitVec.getLsbD_ushiftRight] at h; exact h
      obtain ⟨j0, hj0_lt, hj0_t⟩ := hex
      have hj0_ge : k ≤ j0 := Classical.byContradiction fun hlt => by
        have hf := hlow_zero j0 (by omega)
        rw [hf] at hj0_t; exact Bool.noConfusion hj0_t
      refine ⟨4, s4, pos + k,
        by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
        by rw [hs4_pc', hs3_pc, hfall_pc],
        by rw [hs4_code', hs3_code', hs2_code', hs1_code', hsc],
        by rw [hs4_mem', hs3_mem', hs2_mem', hs1_mem', hsm],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx5],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx17],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx27],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx29],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx30],
        by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx31],
        by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]
        simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx7, hlo]
        exact ushiftRight_ushiftRight inv pos k
      · rw [hs4_reg]; simp only [↓reduceIte]
        simp only [hs3_reg, hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx11]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, himm]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · refine ⟨j0 - k, by omega, ?_⟩
        have heq : pos + k + (j0 - k) = pos + j0 := by omega
        rw [heq]; exact hj0_t
      · intro j hj
        by_cases hjp : j < pos
        · exact hbef j hjp
        · have heq : pos + (j - pos) = j := by omega
          rw [← heq]; exact hlow_zero (j - pos) (by omega)
      · rw [hs4_cost, hs3_cost, hs2_cost, hs1_cost]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    · have hne_t : (s1.getReg .x28 != s1.getReg .x0) = true := by
        rw [hs1_x28]; simp only [MachineState.getReg_x0, bne_iff_ne]; exact hz
      rw [hne_t] at hs2_raw; simp only [↓reduceIte] at hs2_raw
      obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ := mk_step_pc hs2_raw
      have hex_lo : ∃ j : Nat, j < k ∧ inv.getLsbD (pos + j) = true :=
        Classical.byContradiction fun hno => hz <| (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mpr fun j hj => by
          rw [BitVec.getLsbD_ushiftRight]
          cases hv : inv.getLsbD (pos + j) with
          | false => rfl
          | true => exact False.elim (hno ⟨j, hj, hv⟩)
      refine ⟨2, s2, pos,
        by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
        by rw [hs2_pc', hs1_pc, hskip_pc],
        by rw [hs2_code', hs1_code', hsc],
        by rw [hs2_mem', hs1_mem', hsm],
        by simp [hs2_reg, hs1_reg, hx1],
        by simp [hs2_reg, hs1_reg, hx5],
        by simp [hs2_reg, hs1_reg, hx13],
        by simp [hs2_reg, hs1_reg, hx16],
        by simp [hs2_reg, hs1_reg, hx17],
        by simp [hs2_reg, hs1_reg, hx27],
        by simp [hs2_reg, hs1_reg, hx29],
        by simp [hs2_reg, hs1_reg, hx30],
        by simp [hs2_reg, hs1_reg, hx31],
        by omega,
        by simp [hs2_reg, hs1_reg, hx7],
        by simp [hs2_reg, hs1_reg, hx11],
        hex_lo, hbef, ?_⟩
      rw [hs2_cost, hs1_cost]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

  -- === Prologue: copy IN_BASE[0..4] -> OUT_BASE[0..4] (words 0..9) ===
  let s0 := initMachineState candidateWords [t, b0, b1, b2, b3] cmd a0 a1 a2
  obtain ⟨p1, hp0, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineState_code, initMachineState_pc]; exact hcode0) (by rw [show s0.getReg .x10 = IN_BASE from rfl]; decide))
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_x10 : p1.getReg .x10 = IN_BASE := by rw [hp1_reg]; rfl
  have hp1_x5 : p1.getReg .x5 = t := by
    rw [hp1_reg]; simp only [↓reduceIte, s0, initMachineState_mem, initMachineState_x10]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  obtain ⟨p2, hp1, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
    mk_step_reg (by decide) (step_LD p1 .x28 .x10 8#12 (by rw [hp1_code', hp1_pc]; exact hcode1) (by rw [hp1_x10]; decide))
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
  have hp2_x10 : p2.getReg .x10 = IN_BASE := by rw [hp2_reg]; simp [hp1_x10]
  have hp2_x28 : p2.getReg .x28 = b0 := by
    rw [hp2_reg]; simp only [↓reduceIte, hp1_mem', hp1_x10, s0, initMachineState_mem]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 1 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  obtain ⟨p3, hp2, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
    mk_step_reg (by decide) (step_LD p2 .x6 .x10 16#12 (by rw [hp2_code', hp1_code', hp2_pc]; exact hcode2) (by rw [hp2_x10]; decide))
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
  have hp3_x10 : p3.getReg .x10 = IN_BASE := by rw [hp3_reg]; simp [hp2_x10]
  have hp3_x6 : p3.getReg .x6 = b1 := by
    rw [hp3_reg]; simp only [↓reduceIte, hp2_mem', hp1_mem', hp2_x10, s0, initMachineState_mem]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 2 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  obtain ⟨p4, hp3, hp4_pc', hp4_code', hp4_mem', hp4_cost, hp4_reg⟩ :=
    mk_step_reg (by decide) (step_LD p3 .x29 .x10 24#12 (by rw [hp3_code', hp2_code', hp1_code', hp3_pc]; exact hcode3) (by rw [hp3_x10]; decide))
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
  have hp4_x10 : p4.getReg .x10 = IN_BASE := by rw [hp4_reg]; simp [hp3_x10]
  have hp4_x29 : p4.getReg .x29 = b2 := by
    rw [hp4_reg]; simp only [↓reduceIte, hp3_mem', hp2_mem', hp1_mem', hp3_x10, s0, initMachineState_mem]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 3 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  obtain ⟨p5, hp4, hp5_pc', hp5_code', hp5_mem', hp5_cost, hp5_reg⟩ :=
    mk_step_reg (by decide) (step_LD p4 .x30 .x10 32#12 (by rw [hp4_code', hp3_code', hp2_code', hp1_code', hp4_pc]; exact hcode4) (by rw [hp4_x10]; decide))
  have hp5_pc : p5.pc = CODE_BASE + 20#64 := by rw [hp5_pc', hp4_pc]; rfl
  have hp5_x30 : p5.getReg .x30 = b3 := by
    rw [hp5_reg]; simp only [↓reduceIte, hp4_mem', hp3_mem', hp2_mem', hp1_mem', hp4_x10, s0, initMachineState_mem]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 4 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  have hp5_code : p5.code = loadWords CODE_BASE candidateWords := by rw [hp5_code', hp4_code', hp3_code', hp2_code', hp1_code']; rfl
  have hp5_mem : p5.mem = initMemWords IN_BASE [t, b0, b1, b2, b3] := by rw [hp5_mem', hp4_mem', hp3_mem', hp2_mem', hp1_mem']; rfl
  have hp5_x16 : p5.getReg .x16 = OUT_BASE := by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
  have hp5_x5  : p5.getReg .x5 = t := by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x5]
  have hp5_x28 : p5.getReg .x28 = b0 := by simp [hp5_reg, hp4_reg, hp3_reg, hp2_x28]
  have hp5_x6  : p5.getReg .x6 = b1 := by simp [hp5_reg, hp4_reg, hp3_x6]
  have hp5_x29 : p5.getReg .x29 = b2 := by simp [hp5_reg, hp4_x29]
  obtain ⟨p6, hp5, hp6_pc', hp6_code', hp6_mem', hp6_cost, hp6_reg⟩ :=
    mk_step_mem (step_SD p5 .x16 .x5 0#12 (by rw [hp5_code, hp5_pc]; exact hcode5) (by rw [hp5_x16]; decide))
  have hp6_pc : p6.pc = CODE_BASE + 24#64 := by rw [hp6_pc', hp5_pc]; rfl
  obtain ⟨p7, hp6, hp7_pc', hp7_code', hp7_mem', hp7_cost, hp7_reg⟩ :=
    mk_step_mem (step_SD p6 .x16 .x28 8#12 (by rw [hp6_code', hp5_code, hp6_pc]; exact hcode6) (by rw [hp6_reg, hp5_x16]; decide))
  have hp7_pc : p7.pc = CODE_BASE + 28#64 := by rw [hp7_pc', hp6_pc]; rfl
  obtain ⟨p8, hp7, hp8_pc', hp8_code', hp8_mem', hp8_cost, hp8_reg⟩ :=
    mk_step_mem (step_SD p7 .x16 .x6 16#12 (by rw [hp7_code', hp6_code', hp5_code, hp7_pc]; exact hcode7) (by rw [hp7_reg, hp6_reg, hp5_x16]; decide))
  have hp8_pc : p8.pc = CODE_BASE + 32#64 := by rw [hp8_pc', hp7_pc]; rfl
  obtain ⟨p9, hp8, hp9_pc', hp9_code', hp9_mem', hp9_cost, hp9_reg⟩ :=
    mk_step_mem (step_SD p8 .x16 .x29 24#12 (by rw [hp8_code', hp7_code', hp6_code', hp5_code, hp8_pc]; exact hcode8) (by rw [hp8_reg, hp7_reg, hp6_reg, hp5_x16]; decide))
  have hp9_pc : p9.pc = CODE_BASE + 36#64 := by rw [hp9_pc', hp8_pc]; rfl
  obtain ⟨p10, hp9, hp10_pc', hp10_code', hp10_mem', hp10_cost, hp10_reg⟩ :=
    mk_step_mem (step_SD p9 .x16 .x30 32#12 (by rw [hp9_code', hp8_code', hp7_code', hp6_code', hp5_code, hp9_pc]; exact hcode9) (by rw [hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_x16]; decide))
  have hrun_p10 : stepN 10 s0 = some p10 := by
    rw [stepN_cons 9 s0 p1 hp0, stepN_cons 8 p1 p2 hp1, stepN_cons 7 p2 p3 hp2,
        stepN_cons 6 p3 p4 hp3, stepN_cons 5 p4 p5 hp4, stepN_cons 4 p5 p6 hp5,
        stepN_cons 3 p6 p7 hp6, stepN_cons 2 p7 p8 hp7, stepN_cons 1 p8 p9 hp8,
        stepN_cons 0 p9 p10 hp9, stepN_zero]
  have hp10_pc : p10.pc = CODE_BASE + 40#64 := by rw [hp10_pc', hp9_pc]; rfl
  have hp10_code : p10.code = loadWords CODE_BASE candidateWords := by
    rw [hp10_code', hp9_code', hp8_code', hp7_code', hp6_code', hp5_code]
  have hp10_cost' : p10.cost = {{ alu := 0, mem := 10, branch := 0, mulDiv := 0 }} := by
    rw [hp10_cost, hp9_cost, hp8_cost, hp7_cost, hp6_cost, hp5_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]; rfl
  have hp10_mem_facts : readOutWords p10.mem 5 = [t, b0, b1, b2, b3] ∧
      readDword p10.mem (IN_BASE + 8#64) = b0 ∧
      readDword p10.mem (IN_BASE + 24#64) = b2 ∧
      readDword p10.mem (IN_BASE + 32#64) = b3 := by
    rw [hp10_mem', hp9_mem', hp8_mem', hp7_mem', hp6_mem', hp5_mem]
    simp only [hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_x16, hp5_x5, hp5_x28, hp5_x6, hp5_x29, hp5_x30]
    exact fused_copy_in_to_out t b0 b1 b2 b3
  obtain ⟨hp10_out, hp10_in1, hp10_in3, hp10_in4⟩ := hp10_mem_facts
  have hp10_x1  : p10.getReg .x1 = HALT_ADDR := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
  have hp10_x5  : p10.getReg .x5 = t := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_x5]
  have hp10_x6  : p10.getReg .x6 = b1 := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_x6]
  have hp10_x10 : p10.getReg .x10 = IN_BASE := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
  have hp10_x12 : p10.getReg .x12 = cmd := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
  have hp10_x13 : p10.getReg .x13 = a0 := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
  have hp10_x14 : p10.getReg .x14 = a1 := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
  have hp10_x16 : p10.getReg .x16 = OUT_BASE := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_x16]
  have hp10_x17 : p10.getReg .x17 = EFFECT_BASE := by simp [hp10_reg, hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]

  -- Word 10: BNE x12, x0, chk_cancel (216)
  have hbr10_raw := step_BNE p10 .x12 .x0 216#13 (by rw [hp10_code, hp10_pc]; exact hcode10) (by decide) (fun _ => by rw [hp10_pc]; rfl)
  by_cases hcmd0 : cmd = 0#64
  · -- === cmd == 0: book(buyer = a0) ===
    subst hcmd0
    have hne0 : (p10.getReg .x12 != p10.getReg .x0) = false := by rw [hp10_x12]; rfl
    rw [hne0] at hbr10_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr10_raw
    obtain ⟨k1, hk1, hk1_pc', hk1_code', hk1_mem', hk1_cost, hk1_reg⟩ := mk_step_pc hbr10_raw
    have hk1_pc : k1.pc = CODE_BASE + 44#64 := by rw [hk1_pc', hp10_pc]; rfl
    have hk1_code : k1.code = loadWords CODE_BASE candidateWords := by rw [hk1_code', hp10_code]
    -- Word 11: XORI x7, x5, -1
    obtain ⟨k2, hk2, hk2_pc', hk2_code', hk2_mem', hk2_cost, hk2_reg⟩ :=
      mk_step_reg (by decide) (step_XORI k1 .x7 .x5 0xfff#12 (by rw [hk1_code, hk1_pc]; exact hcode11))
    have hk2_pc : k2.pc = CODE_BASE + 48#64 := by rw [hk2_pc', hk1_pc]; rfl
    have hk2_code : k2.code = loadWords CODE_BASE candidateWords := by rw [hk2_code', hk1_code]
    have hk2_x7 : k2.getReg .x7 = ~~~t := by
      rw [hk2_reg]; simp only [↓reduceIte]; rw [hk1_reg, hp10_x5]; exact xori_neg1 t
    -- Word 12: BEQ x7, x0, reject (340)
    have hbr12_raw := step_BEQ k2 .x7 .x0 340#13 (by rw [hk2_code, hk2_pc]; exact hcode12) (by decide) (fun _ => by rw [hk2_pc]; rfl)
    by_cases hinv0 : ~~~t = 0#64
    · -- Reject: seats full
      have heq0 : (k2.getReg .x7 == k2.getReg .x0) = true := by rw [hk2_x7, hinv0]; rfl
      rw [heq0] at hbr12_raw; simp only [↓reduceIte] at hbr12_raw
      obtain ⟨k3, hk3, hk3_pc', hk3_code', hk3_mem', hk3_cost, hk3_reg⟩ := mk_step_pc hbr12_raw
      obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
        hrej k3 (by rw [hk3_code', hk2_code]) (by rw [hk3_pc', hk2_pc]; rfl)
          (by simp [hk3_reg, hk2_reg, hk1_reg, hp10_x1])
          (by rw [hk3_mem', hk2_mem', hk1_mem']; exact hp10_out)
      refine ⟨(10 + 3) + 4, sf,
        stepN_trans (stepN_trans hrun_p10 (by rw [stepN_cons 2 p10 k1 hk1, stepN_cons 1 k1 k2 hk2, stepN_cons 0 k2 k3 hk3, stepN_zero])) hrf,
        hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
      · rw [hsf_cost, hk3_cost, hk2_cost, hk1_cost, hp10_cost']
        refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 0#64 a0 a1 a2
          {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}
        rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
        exact compose_book_reject_seats_valid t b0 b1 b2 b3 a0 a1 a2 hinv0
    · -- Seats not full
      have heq0 : (k2.getReg .x7 == k2.getReg .x0) = false := by rw [hk2_x7]; simp [hinv0]
      rw [heq0] at hbr12_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr12_raw
      obtain ⟨k3, hk3, hk3_pc', hk3_code', hk3_mem', hk3_cost, hk3_reg⟩ := mk_step_pc hbr12_raw
      have hk3_pc : k3.pc = CODE_BASE + 52#64 := by rw [hk3_pc', hk2_pc]; rfl
      have hk3_code : k3.code = loadWords CODE_BASE candidateWords := by rw [hk3_code', hk2_code]
      -- Word 13: ADDI x28, x0, 4
      obtain ⟨k4, hk4, hk4_pc', hk4_code', hk4_mem', hk4_cost, hk4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI k3 .x28 .x0 4#12 (by rw [hk3_code, hk3_pc]; exact hcode13))
      have hk4_pc : k4.pc = CODE_BASE + 56#64 := by rw [hk4_pc', hk3_pc]; rfl
      have hk4_code : k4.code = loadWords CODE_BASE candidateWords := by rw [hk4_code', hk3_code]
      have hk4_x13 : k4.getReg .x13 = a0 := by simp [hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x13]
      have hk4_x28 : k4.getReg .x28 = 4#64 := by rw [hk4_reg]; rfl
      -- Word 14: BGEU x13, x28, reject (332)
      have hbr14_raw := step_BGEU k4 .x13 .x28 332#13 (by rw [hk4_code, hk4_pc]; exact hcode14) (by decide) (fun _ => by rw [hk4_pc]; rfl)
      cases hlt4 : BitVec.ult a0 4#64 with
      | false =>
        have hge : (!BitVec.ult (k4.getReg .x13) (k4.getReg .x28)) = true := by rw [hk4_x13, hk4_x28, hlt4]; rfl
        rw [hge] at hbr14_raw; simp only [↓reduceIte] at hbr14_raw
        obtain ⟨k5, hk5, hk5_pc', hk5_code', hk5_mem', hk5_cost, hk5_reg⟩ := mk_step_pc hbr14_raw
        obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
          hrej k5 (by rw [hk5_code', hk4_code]) (by rw [hk5_pc', hk4_pc]; rfl)
            (by simp [hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x1])
            (by rw [hk5_mem', hk4_mem', hk3_mem', hk2_mem', hk1_mem']; exact hp10_out)
        refine ⟨(10 + 5) + 4, sf,
          stepN_trans (stepN_trans hrun_p10 (by rw [stepN_cons 4 p10 k1 hk1, stepN_cons 3 k1 k2 hk2, stepN_cons 2 k2 k3 hk3, stepN_cons 1 k3 k4 hk4, stepN_cons 0 k4 k5 hk5, stepN_zero])) hrf,
          hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
        · rw [hsf_cost, hk5_cost, hk4_cost, hk3_cost, hk2_cost, hk1_cost, hp10_cost']
          refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
          exact compose_book_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hinv0 (Or.inl hlt4)
      | true =>
        have hge : (!BitVec.ult (k4.getReg .x13) (k4.getReg .x28)) = false := by rw [hk4_x13, hk4_x28, hlt4]; rfl
        rw [hge] at hbr14_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr14_raw
        obtain ⟨k5, hk5, hk5_pc', hk5_code', hk5_mem', hk5_cost, hk5_reg⟩ := mk_step_pc hbr14_raw
        have hk5_pc : k5.pc = CODE_BASE + 60#64 := by rw [hk5_pc', hk4_pc]; rfl
        have hk5_code : k5.code = loadWords CODE_BASE candidateWords := by rw [hk5_code', hk4_code]
        -- Word 15: ADDI x28, x0, 1
        obtain ⟨k6, hk6, hk6_pc', hk6_code', hk6_mem', hk6_cost, hk6_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI k5 .x28 .x0 1#12 (by rw [hk5_code, hk5_pc]; exact hcode15))
        have hk6_pc : k6.pc = CODE_BASE + 64#64 := by rw [hk6_pc', hk5_pc]; rfl
        have hk6_code : k6.code = loadWords CODE_BASE candidateWords := by rw [hk6_code', hk5_code]
        have hk6_x13 : k6.getReg .x13 = a0 := by simp [hk6_reg, hk5_reg, hk4_x13]
        have hk6_x28 : k6.getReg .x28 = 1#64 := by rw [hk6_reg]; rfl
        -- Word 16: BEQ x13, x28, reject (324)
        have hbr16_raw := step_BEQ k6 .x13 .x28 324#13 (by rw [hk6_code, hk6_pc]; exact hcode16) (by decide) (fun _ => by rw [hk6_pc]; rfl)
        by_cases ha01 : a0 = 1#64
        · have heq1 : (k6.getReg .x13 == k6.getReg .x28) = true := by rw [hk6_x13, hk6_x28, ha01]; rfl
          rw [heq1] at hbr16_raw; simp only [↓reduceIte] at hbr16_raw
          obtain ⟨k7, hk7, hk7_pc', hk7_code', hk7_mem', hk7_cost, hk7_reg⟩ := mk_step_pc hbr16_raw
          obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
            hrej k7 (by rw [hk7_code', hk6_code]) (by rw [hk7_pc', hk6_pc]; rfl)
              (by simp [hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x1])
              (by rw [hk7_mem', hk6_mem', hk5_mem', hk4_mem', hk3_mem', hk2_mem', hk1_mem']; exact hp10_out)
          refine ⟨(10 + 7) + 4, sf,
            stepN_trans (stepN_trans hrun_p10 (by rw [stepN_cons 6 p10 k1 hk1, stepN_cons 5 k1 k2 hk2, stepN_cons 4 k2 k3 hk3, stepN_cons 3 k3 k4 hk4, stepN_cons 2 k4 k5 hk5, stepN_cons 1 k5 k6 hk6, stepN_cons 0 k6 k7 hk7, stepN_zero])) hrf,
            hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
          · rw [hsf_cost, hk7_cost, hk6_cost, hk5_cost, hk4_cost, hk3_cost, hk2_cost, hk1_cost, hp10_cost']
            refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
          · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
            exact compose_book_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hinv0 (Or.inr (Or.inl ha01))
        · have heq1 : (k6.getReg .x13 == k6.getReg .x28) = false := by rw [hk6_x13, hk6_x28]; simp [ha01]
          rw [heq1] at hbr16_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr16_raw
          obtain ⟨k7, hk7, hk7_pc', hk7_code', hk7_mem', hk7_cost, hk7_reg⟩ := mk_step_pc hbr16_raw
          have hk7_pc : k7.pc = CODE_BASE + 68#64 := by rw [hk7_pc', hk6_pc]; rfl
          have hk7_code : k7.code = loadWords CODE_BASE candidateWords := by rw [hk7_code', hk6_code]
          have hb_cases : a0 = 0#64 ∨ a0 = 2#64 ∨ a0 = 3#64 := buyer_cases a0 hlt4 ha01
          -- Words 17..20: SLLI x27, ADD x29, LD x30, ADDI x31
          obtain ⟨k8, hk8, hk8_pc', hk8_code', hk8_mem', hk8_cost, hk8_reg⟩ :=
            mk_step_reg (by decide) (step_SLLI k7 .x27 .x13 3#6 (by rw [hk7_code, hk7_pc]; exact hcode17))
          have hk8_pc : k8.pc = CODE_BASE + 72#64 := by rw [hk8_pc', hk7_pc]; rfl
          have hk8_code : k8.code = loadWords CODE_BASE candidateWords := by rw [hk8_code', hk7_code]
          have hk8_x27 : k8.getReg .x27 = a0 <<< 3 := by rw [hk8_reg]; simp [hk7_reg, hk6_x13]
          obtain ⟨k9, hk9, hk9_pc', hk9_code', hk9_mem', hk9_cost, hk9_reg⟩ :=
            mk_step_reg (by decide) (step_ADD k8 .x29 .x10 .x27 (by rw [hk8_code, hk8_pc]; exact hcode18))
          have hk9_pc : k9.pc = CODE_BASE + 76#64 := by rw [hk9_pc', hk8_pc]; rfl
          have hk9_code : k9.code = loadWords CODE_BASE candidateWords := by rw [hk9_code', hk8_code]
          have hk9_x29 : k9.getReg .x29 = IN_BASE + (a0 <<< 3) := by
            rw [hk9_reg]; simp only [↓reduceIte, hk8_x27]
            simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x10]
          have hvalid_inb : isValidAlignedAddr (k9.getReg .x29 + BitVec.signExtend 64 8#12) 8 = true := by
            rw [hk9_x29]; rcases hb_cases with rfl | rfl | rfl <;> decide
          obtain ⟨k10, hk10, hk10_pc', hk10_code', hk10_mem', hk10_cost, hk10_reg⟩ :=
            mk_step_reg (by decide) (step_LD k9 .x30 .x29 8#12 (by rw [hk9_code, hk9_pc]; exact hcode19) hvalid_inb)
          have hk10_pc : k10.pc = CODE_BASE + 80#64 := by rw [hk10_pc', hk9_pc]; rfl
          have hk10_code : k10.code = loadWords CODE_BASE candidateWords := by rw [hk10_code', hk9_code]
          have hk10_mem : k10.mem = p10.mem := by
            rw [hk10_mem', hk9_mem', hk8_mem', hk7_mem', hk6_mem', hk5_mem', hk4_mem', hk3_mem', hk2_mem', hk1_mem']
          have hk10_x30 : k10.getReg .x30 = balAt b0 b1 b2 b3 a0 := by
            rw [hk10_reg]; simp only [↓reduceIte, hk9_x29]
            rw [hk9_mem', hk8_mem', hk7_mem', hk6_mem', hk5_mem', hk4_mem', hk3_mem', hk2_mem', hk1_mem']
            rcases hb_cases with rfl | rfl | rfl
            · exact hp10_in1
            · exact hp10_in3
            · exact hp10_in4
          obtain ⟨k11, hk11, hk11_pc', hk11_code', hk11_mem', hk11_cost, hk11_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI k10 .x31 .x0 10#12 (by rw [hk10_code, hk10_pc]; exact hcode20))
          have hk11_pc : k11.pc = CODE_BASE + 84#64 := by rw [hk11_pc', hk10_pc]; rfl
          have hk11_code : k11.code = loadWords CODE_BASE candidateWords := by rw [hk11_code', hk10_code]
          have hk11_x30 : k11.getReg .x30 = balAt b0 b1 b2 b3 a0 := by simp [hk11_reg, hk10_x30]
          have hk11_x31 : k11.getReg .x31 = 10#64 := by rw [hk11_reg]; rfl
          have hrun_k11 : stepN 21 s0 = some k11 :=
            stepN_trans hrun_p10 (by
              rw [stepN_cons 10 p10 k1 hk1, stepN_cons 9 k1 k2 hk2, stepN_cons 8 k2 k3 hk3,
                  stepN_cons 7 k3 k4 hk4, stepN_cons 6 k4 k5 hk5, stepN_cons 5 k5 k6 hk6,
                  stepN_cons 4 k6 k7 hk7, stepN_cons 3 k7 k8 hk8, stepN_cons 2 k8 k9 hk9,
                  stepN_cons 1 k9 k10 hk10, stepN_cons 0 k10 k11 hk11, stepN_zero])
          have hk11_cost' : k11.cost = {{ alu := 6, mem := 11, branch := 4, mulDiv := 0 }} := by
            rw [hk11_cost, hk10_cost, hk9_cost, hk8_cost, hk7_cost, hk6_cost, hk5_cost, hk4_cost, hk3_cost, hk2_cost, hk1_cost, hp10_cost']; rfl
          -- Word 21: BLTU x30, x31, reject (304)
          have hbr21_raw := step_BLTU k11 .x30 .x31 304#13 (by rw [hk11_code, hk11_pc]; exact hcode21) (by decide) (fun _ => by rw [hk11_pc]; rfl)
          cases hinsuff : BitVec.ult (balAt b0 b1 b2 b3 a0) 10#64 with
          | true =>
            have hlt : BitVec.ult (k11.getReg .x30) (k11.getReg .x31) = true := by rw [hk11_x30, hk11_x31, hinsuff]
            rw [hlt] at hbr21_raw; simp only [↓reduceIte] at hbr21_raw
            obtain ⟨k12, hk12, hk12_pc', hk12_code', hk12_mem', hk12_cost, hk12_reg⟩ := mk_step_pc hbr21_raw
            obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
              hrej k12 (by rw [hk12_code', hk11_code]) (by rw [hk12_pc', hk11_pc]; rfl)
                (by simp [hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x1])
                (by rw [hk12_mem', hk11_mem', hk10_mem]; exact hp10_out)
            refine ⟨(21 + 1) + 4, sf,
              stepN_trans (stepN_trans hrun_k11 (by rw [stepN_cons 0 k11 k12 hk12, stepN_zero])) hrf,
              hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
            · rw [hsf_cost, hk12_cost, hk11_cost']
              refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
              exact compose_book_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hinv0 (Or.inr (Or.inr ⟨hb_cases, Or.inl hinsuff⟩))
          | false =>
            have hlt : BitVec.ult (k11.getReg .x30) (k11.getReg .x31) = false := by rw [hk11_x30, hk11_x31, hinsuff]
            rw [hlt] at hbr21_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr21_raw
            obtain ⟨k12, hk12, hk12_pc', hk12_code', hk12_mem', hk12_cost, hk12_reg⟩ := mk_step_pc hbr21_raw
            have hk12_pc : k12.pc = CODE_BASE + 88#64 := by rw [hk12_pc', hk11_pc]; rfl
            have hk12_code : k12.code = loadWords CODE_BASE candidateWords := by rw [hk12_code', hk11_code]
            -- Word 22: ADD x29, x6, x31
            obtain ⟨k13, hk13, hk13_pc', hk13_code', hk13_mem', hk13_cost, hk13_reg⟩ :=
              mk_step_reg (by decide) (step_ADD k12 .x29 .x6 .x31 (by rw [hk12_code, hk12_pc]; exact hcode22))
            have hk13_pc : k13.pc = CODE_BASE + 92#64 := by rw [hk13_pc', hk12_pc]; rfl
            have hk13_code : k13.code = loadWords CODE_BASE candidateWords := by rw [hk13_code', hk12_code]
            have hk13_x6 : k13.getReg .x6 = b1 := by
              simp [hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x6]
            have hk13_x29 : k13.getReg .x29 = b1 + 10#64 := by
              rw [hk13_reg]; simp only [↓reduceIte, hk12_reg, hk11_x31]
              have hx6' : k11.getReg .x6 = b1 := by
                simp [hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x6]
              rw [hx6']
            -- Word 23: BLTU x29, x6, reject (296)
            have hbr23_raw := step_BLTU k13 .x29 .x6 296#13 (by rw [hk13_code, hk13_pc]; exact hcode23) (by decide) (fun _ => by rw [hk13_pc]; rfl)
            cases hovf : BitVec.ult (b1 + 10#64) b1 with
            | true =>
              have hlt' : BitVec.ult (k13.getReg .x29) (k13.getReg .x6) = true := by rw [hk13_x29, hk13_x6, hovf]
              rw [hlt'] at hbr23_raw; simp only [↓reduceIte] at hbr23_raw
              obtain ⟨k14, hk14, hk14_pc', hk14_code', hk14_mem', hk14_cost, hk14_reg⟩ := mk_step_pc hbr23_raw
              obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                hrej k14 (by rw [hk14_code', hk13_code]) (by rw [hk14_pc', hk13_pc]; rfl)
                  (by simp [hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x1])
                  (by rw [hk14_mem', hk13_mem', hk12_mem', hk11_mem', hk10_mem]; exact hp10_out)
              refine ⟨(21 + 3) + 4, sf,
                stepN_trans (stepN_trans hrun_k11 (by rw [stepN_cons 2 k11 k12 hk12, stepN_cons 1 k12 k13 hk13, stepN_cons 0 k13 k14 hk14, stepN_zero])) hrf,
                hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
              · rw [hsf_cost, hk14_cost, hk13_cost, hk12_cost, hk11_cost']
                refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
              · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                exact compose_book_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hinv0 (Or.inr (Or.inr ⟨hb_cases, Or.inr hovf⟩))
            | false =>
              have hlt' : BitVec.ult (k13.getReg .x29) (k13.getReg .x6) = false := by rw [hk13_x29, hk13_x6, hovf]
              rw [hlt'] at hbr23_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr23_raw
              obtain ⟨k14, hk14, hk14_pc', hk14_code', hk14_mem', hk14_cost, hk14_reg⟩ := mk_step_pc hbr23_raw
              have hk14_pc : k14.pc = CODE_BASE + 96#64 := by rw [hk14_pc', hk13_pc]; rfl
              have hk14_code : k14.code = loadWords CODE_BASE candidateWords := by rw [hk14_code', hk13_code]
              -- Word 24: ADDI x11, x0, 0
              obtain ⟨k15, hk15, hk15_pc', hk15_code', hk15_mem', hk15_cost, hk15_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI k14 .x11 .x0 0#12 (by rw [hk14_code, hk14_pc]; exact hcode24))
              have hk15_pc : k15.pc = CODE_BASE + 100#64 := by rw [hk15_pc', hk14_pc]; rfl
              have hk15_code : k15.code = loadWords CODE_BASE candidateWords := by rw [hk15_code', hk14_code]
              have hk15_mem : k15.mem = p10.mem := by rw [hk15_mem', hk14_mem', hk13_mem', hk12_mem', hk11_mem', hk10_mem]
              have hrun_k15 : stepN 25 s0 = some k15 :=
                stepN_trans hrun_k11 (by rw [stepN_cons 3 k11 k12 hk12, stepN_cons 2 k12 k13 hk13, stepN_cons 1 k13 k14 hk14, stepN_cons 0 k14 k15 hk15, stepN_zero])
              have hk15_cost' : k15.cost = {{ alu := 8, mem := 11, branch := 6, mulDiv := 0 }} := by
                rw [hk15_cost, hk14_cost, hk13_cost, hk12_cost, hk11_cost']; rfl
              have hex0 : ∃ j : Nat, j < 64 ∧ (~~~t).getLsbD (0 + j) = true := by
                simpa using nonzero_exists_bit (~~~t) hinv0
              -- 6-stage binary search ctz (words 25..48)
              obtain ⟨st1, q1, pos1, hq1_run, hq1_pc, hq1_code, hq1_mem, hq1_x1, hq1_x5, hq1_x13, hq1_x16, hq1_x17, hq1_x27, hq1_x29, hq1_x30, hq1_x31, hq1_b, hq1_x7, hq1_x11, hq1_ex, hq1_bef, hq1_cost⟩ :=
                hctz_stage (CODE_BASE + 100#64) 32 32#6 32#6 32#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
                  k15 0 (~~~t) p10.mem (a0 <<< 3) (b1 + 10#64) (balAt b0 b1 b2 b3 a0) 10#64
                  hk15_code hk15_mem
                  (by rw [hk15_code]; exact hcode25) (by rw [hk15_code]; exact hcode26)
                  (by rw [hk15_code]; exact hcode27) (by rw [hk15_code]; exact hcode28)
                  hk15_pc
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x1])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x5])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_x13])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x16])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp10_x17])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_x27])
                  (by simp [hk15_reg, hk14_reg, hk13_x29])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_x30])
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_x31])
                  (by decide)
                  (by simp [hk15_reg, hk14_reg, hk13_reg, hk12_reg, hk11_reg, hk10_reg, hk9_reg, hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_x7])
                  (by rw [hk15_reg]; rfl) hex0 (fun j hj => by omega)
              obtain ⟨st2, q2, pos2, hq2_run, hq2_pc, hq2_code, hq2_mem, hq2_x1, hq2_x5, hq2_x13, hq2_x16, hq2_x17, hq2_x27, hq2_x29, hq2_x30, hq2_x31, hq2_b, hq2_x7, hq2_x11, hq2_ex, hq2_bef, hq2_cost⟩ :=
                hctz_stage (CODE_BASE + 116#64) 16 48#6 16#6 16#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
                  q1 pos1 (~~~t) p10.mem (a0 <<< 3) (b1 + 10#64) (balAt b0 b1 b2 b3 a0) 10#64
                  hq1_code hq1_mem
                  (by rw [hq1_code]; exact hcode29) (by rw [hq1_code]; exact hcode30)
                  (by rw [hq1_code]; exact hcode31) (by rw [hq1_code]; exact hcode32)
                  (by rw [hq1_pc]; rfl) hq1_x1 hq1_x5 hq1_x13 hq1_x16 hq1_x17 hq1_x27 hq1_x29 hq1_x30 hq1_x31 hq1_b hq1_x7 hq1_x11 hq1_ex hq1_bef
              obtain ⟨st3, q3, pos3, hq3_run, hq3_pc, hq3_code, hq3_mem, hq3_x1, hq3_x5, hq3_x13, hq3_x16, hq3_x17, hq3_x27, hq3_x29, hq3_x30, hq3_x31, hq3_b, hq3_x7, hq3_x11, hq3_ex, hq3_bef, hq3_cost⟩ :=
                hctz_stage (CODE_BASE + 132#64) 8 56#6 8#6 8#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
                  q2 pos2 (~~~t) p10.mem (a0 <<< 3) (b1 + 10#64) (balAt b0 b1 b2 b3 a0) 10#64
                  hq2_code hq2_mem
                  (by rw [hq2_code]; exact hcode33) (by rw [hq2_code]; exact hcode34)
                  (by rw [hq2_code]; exact hcode35) (by rw [hq2_code]; exact hcode36)
                  (by rw [hq2_pc]; rfl) hq2_x1 hq2_x5 hq2_x13 hq2_x16 hq2_x17 hq2_x27 hq2_x29 hq2_x30 hq2_x31 hq2_b hq2_x7 hq2_x11 hq2_ex hq2_bef
              obtain ⟨st4, q4, pos4, hq4_run, hq4_pc, hq4_code, hq4_mem, hq4_x1, hq4_x5, hq4_x13, hq4_x16, hq4_x17, hq4_x27, hq4_x29, hq4_x30, hq4_x31, hq4_b, hq4_x7, hq4_x11, hq4_ex, hq4_bef, hq4_cost⟩ :=
                hctz_stage (CODE_BASE + 148#64) 4 60#6 4#6 4#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
                  q3 pos3 (~~~t) p10.mem (a0 <<< 3) (b1 + 10#64) (balAt b0 b1 b2 b3 a0) 10#64
                  hq3_code hq3_mem
                  (by rw [hq3_code]; exact hcode37) (by rw [hq3_code]; exact hcode38)
                  (by rw [hq3_code]; exact hcode39) (by rw [hq3_code]; exact hcode40)
                  (by rw [hq3_pc]; rfl) hq3_x1 hq3_x5 hq3_x13 hq3_x16 hq3_x17 hq3_x27 hq3_x29 hq3_x30 hq3_x31 hq3_b hq3_x7 hq3_x11 hq3_ex hq3_bef
              obtain ⟨st5, q5, pos5, hq5_run, hq5_pc, hq5_code, hq5_mem, hq5_x1, hq5_x5, hq5_x13, hq5_x16, hq5_x17, hq5_x27, hq5_x29, hq5_x30, hq5_x31, hq5_b, hq5_x7, hq5_x11, hq5_ex, hq5_bef, hq5_cost⟩ :=
                hctz_stage (CODE_BASE + 164#64) 2 62#6 2#6 2#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
                  q4 pos4 (~~~t) p10.mem (a0 <<< 3) (b1 + 10#64) (balAt b0 b1 b2 b3 a0) 10#64
                  hq4_code hq4_mem
                  (by rw [hq4_code]; exact hcode41) (by rw [hq4_code]; exact hcode42)
                  (by rw [hq4_code]; exact hcode43) (by rw [hq4_code]; exact hcode44)
                  (by rw [hq4_pc]; rfl) hq4_x1 hq4_x5 hq4_x13 hq4_x16 hq4_x17 hq4_x27 hq4_x29 hq4_x30 hq4_x31 hq4_b hq4_x7 hq4_x11 hq4_ex hq4_bef
              obtain ⟨st6, q6, pos6, hq6_run, hq6_pc, hq6_code, hq6_mem, hq6_x1, hq6_x5, hq6_x13, hq6_x16, hq6_x17, hq6_x27, hq6_x29, hq6_x30, hq6_x31, hq6_b, hq6_x7, hq6_x11, hq6_ex, hq6_bef, hq6_cost⟩ :=
                hctz_stage (CODE_BASE + 180#64) 1 63#6 1#6 1#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
                  q5 pos5 (~~~t) p10.mem (a0 <<< 3) (b1 + 10#64) (balAt b0 b1 b2 b3 a0) 10#64
                  hq5_code hq5_mem
                  (by rw [hq5_code]; exact hcode45) (by rw [hq5_code]; exact hcode46)
                  (by rw [hq5_code]; exact hcode47) (by rw [hq5_code]; exact hcode48)
                  (by rw [hq5_pc]; rfl) hq5_x1 hq5_x5 hq5_x13 hq5_x16 hq5_x17 hq5_x27 hq5_x29 hq5_x30 hq5_x31 hq5_b hq5_x7 hq5_x11 hq5_ex hq5_bef
              have hrun_ctz : stepN (25 + st1 + st2 + st3 + st4 + st5 + st6) s0 = some q6 :=
                stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hrun_k15 hq1_run) hq2_run) hq3_run) hq4_run) hq5_run) hq6_run
              have hq6_cost_tot : q6.cost.le {{ alu := 26, mem := 11, branch := 12, mulDiv := 0 }} := by
                rw [hk15_cost'] at hq1_cost
                obtain ⟨a1, m1, b1', d1⟩ := hq1_cost; obtain ⟨a2', m2, b2', d2⟩ := hq2_cost
                obtain ⟨a3, m3, b3', d3⟩ := hq3_cost; obtain ⟨a4, m4, b4, d4⟩ := hq4_cost
                obtain ⟨a5, m5, b5, d5⟩ := hq5_cost; obtain ⟨a6, m6, b6, d6⟩ := hq6_cost
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at a1 m1 b1' d1 a2' m2 b2' d2 a3 m3 b3' d3 a4 m4 b4 d4 a5 m5 b5 d5 a6 m6 b6 d6 ⊢ <;> omega
              have hpos6_lt : pos6 < 64 := by omega
              have hpos6_unset : t.getLsbD pos6 = false := by
                obtain ⟨j0, hj0, hbit⟩ := hq6_ex
                have hj00 : j0 = 0 := by omega
                subst hj00
                rw [Nat.add_zero, BitVec.getLsbD_not] at hbit
                simp [hpos6_lt] at hbit; exact hbit
              have hpos6_min : ∀ k : Nat, k < pos6 → t.getLsbD k = true := by
                intro k hk
                have h := hq6_bef k hk
                rw [BitVec.getLsbD_not] at h
                have hk64 : k < 64 := by omega
                simp [hk64] at h; exact h
              have hq6_pc' : q6.pc = CODE_BASE + 196#64 := by rw [hq6_pc]; rfl
              -- Commit book (words 49..63, 15 steps)
              obtain ⟨c1, hc1, hc1_pc', hc1_code', hc1_mem', hc1_cost, hc1_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI q6 .x28 .x0 1#12 (by rw [hq6_code, hq6_pc']; exact hcode49))
              have hc1_pc : c1.pc = CODE_BASE + 200#64 := by rw [hc1_pc', hq6_pc']; rfl
              obtain ⟨c2, hc2, hc2_pc', hc2_code', hc2_mem', hc2_cost, hc2_reg⟩ :=
                mk_step_reg (by decide) (step_SLL c1 .x28 .x28 .x11 (by rw [hc1_code', hq6_code, hc1_pc]; exact hcode50))
              have hc2_pc : c2.pc = CODE_BASE + 204#64 := by rw [hc2_pc', hc1_pc]; rfl
              have hc2_x28 : c2.getReg .x28 = 1#64 <<< pos6 := by
                rw [hc2_reg]; simp only [↓reduceIte, hc1_reg, reduceCtorEq, hq6_x11]
                have hmod : (BitVec.ofNat 64 pos6).toNat % 64 = pos6 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos6 < 2 ^ 64), Nat.mod_eq_of_lt hpos6_lt]
                rw [hmod]; rfl
              obtain ⟨c3, hc3, hc3_pc', hc3_code', hc3_mem', hc3_cost, hc3_reg⟩ :=
                mk_step_reg (by decide) (step_OR c2 .x5 .x5 .x28 (by rw [hc2_code', hc1_code', hq6_code, hc2_pc]; exact hcode51))
              have hc3_pc : c3.pc = CODE_BASE + 208#64 := by rw [hc3_pc', hc2_pc]; rfl
              have hc3_x5 : c3.getReg .x5 = t ||| (1#64 <<< pos6) := by
                rw [hc3_reg]; simp only [↓reduceIte, hc2_x28, hc2_reg, hc1_reg, reduceCtorEq, hq6_x5]
              have hc3_x16 : c3.getReg .x16 = OUT_BASE := by simp [hc3_reg, hc2_reg, hc1_reg, hq6_x16]
              obtain ⟨c4, hc4, hc4_pc', hc4_code', hc4_mem', hc4_cost, hc4_reg⟩ :=
                mk_step_mem (step_SD c3 .x16 .x5 0#12 (by rw [hc3_code', hc2_code', hc1_code', hq6_code, hc3_pc]; exact hcode52) (by rw [hc3_x16]; decide))
              have hc4_pc : c4.pc = CODE_BASE + 212#64 := by rw [hc4_pc', hc3_pc]; rfl
              obtain ⟨c5, hc5, hc5_pc', hc5_code', hc5_mem', hc5_cost, hc5_reg⟩ :=
                mk_step_reg (by decide) (step_SUB c4 .x30 .x30 .x31 (by rw [hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc4_pc]; exact hcode53))
              have hc5_pc : c5.pc = CODE_BASE + 216#64 := by rw [hc5_pc', hc4_pc]; rfl
              have hc5_x30 : c5.getReg .x30 = balAt b0 b1 b2 b3 a0 - 10#64 := by
                rw [hc5_reg]; simp [hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x30, hq6_x31]
              obtain ⟨c6, hc6, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg⟩ :=
                mk_step_reg (by decide) (step_ADD c5 .x28 .x16 .x27 (by rw [hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc5_pc]; exact hcode54))
              have hc6_pc : c6.pc = CODE_BASE + 220#64 := by rw [hc6_pc', hc5_pc]; rfl
              have hc6_x28 : c6.getReg .x28 = OUT_BASE + (a0 <<< 3) := by
                rw [hc6_reg]; simp [hc5_reg, hc4_reg, hc3_x16, hc3_reg, hc2_reg, hc1_reg, hq6_x27]
              have hvalid_outb : isValidAlignedAddr (c6.getReg .x28 + BitVec.signExtend 64 8#12) 8 = true := by
                rw [hc6_x28]; rcases hb_cases with rfl | rfl | rfl <;> decide
              obtain ⟨c7, hc7, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
                mk_step_mem (step_SD c6 .x28 .x30 8#12 (by rw [hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc6_pc]; exact hcode55) hvalid_outb)
              have hc7_pc : c7.pc = CODE_BASE + 224#64 := by rw [hc7_pc', hc6_pc]; rfl
              have hc7_x16 : c7.getReg .x16 = OUT_BASE := by simp [hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_x16]
              obtain ⟨c8, hc8, hc8_pc', hc8_code', hc8_mem', hc8_cost, hc8_reg⟩ :=
                mk_step_mem (step_SD c7 .x16 .x29 16#12 (by rw [hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc7_pc]; exact hcode56) (by rw [hc7_x16]; decide))
              have hc8_pc : c8.pc = CODE_BASE + 228#64 := by rw [hc8_pc', hc7_pc]; rfl
              have hc8_x17 : c8.getReg .x17 = EFFECT_BASE := by simp [hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x17]
              obtain ⟨c9, hc9, hc9_pc', hc9_code', hc9_mem', hc9_cost, hc9_reg⟩ :=
                mk_step_mem (step_SD c8 .x17 .x0 0#12 (by rw [hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc8_pc]; exact hcode57) (by rw [hc8_x17]; decide))
              have hc9_pc : c9.pc = CODE_BASE + 232#64 := by rw [hc9_pc', hc8_pc]; rfl
              obtain ⟨c10, hc10, hc10_pc', hc10_code', hc10_mem', hc10_cost, hc10_reg⟩ :=
                mk_step_mem (step_SD c9 .x17 .x13 8#12 (by rw [hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc9_pc]; exact hcode58) (by rw [hc9_reg, hc8_x17]; decide))
              have hc10_pc : c10.pc = CODE_BASE + 236#64 := by rw [hc10_pc', hc9_pc]; rfl
              obtain ⟨c11, hc11, hc11_pc', hc11_code', hc11_mem', hc11_cost, hc11_reg⟩ :=
                mk_step_mem (step_SD c10 .x17 .x30 16#12 (by rw [hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc10_pc]; exact hcode59) (by rw [hc10_reg, hc9_reg, hc8_x17]; decide))
              have hc11_pc : c11.pc = CODE_BASE + 240#64 := by rw [hc11_pc', hc10_pc]; rfl
              obtain ⟨c12, hc12, hc12_pc', hc12_code', hc12_mem', hc12_cost, hc12_reg⟩ :=
                mk_step_mem (step_SD c11 .x17 .x0 24#12 (by rw [hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc11_pc]; exact hcode60) (by rw [hc11_reg, hc10_reg, hc9_reg, hc8_x17]; decide))
              have hc12_pc : c12.pc = CODE_BASE + 244#64 := by rw [hc12_pc', hc11_pc]; rfl
              obtain ⟨c13, hc13, hc13_pc', hc13_code', hc13_mem', hc13_cost, hc13_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c12 .x10 .x0 0#12 (by rw [hc12_code', hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc12_pc]; exact hcode61))
              have hc13_pc : c13.pc = CODE_BASE + 248#64 := by rw [hc13_pc', hc12_pc]; rfl
              obtain ⟨c14, hc14, hc14_pc', hc14_code', hc14_mem', hc14_cost, hc14_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c13 .x12 .x0 1#12 (by rw [hc13_code', hc12_code', hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc13_pc]; exact hcode62))
              have hc14_pc : c14.pc = CODE_BASE + 252#64 := by rw [hc14_pc', hc13_pc]; rfl
              have hc14_x1 : c14.getReg .x1 = HALT_ADDR := by
                simp [hc14_reg, hc13_reg, hc12_reg, hc11_reg, hc10_reg, hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x1]
              have hc15_raw := step_JALR c14 .x0 .x1 0#12 (by rw [hc14_code', hc13_code', hc12_code', hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc14_pc]; exact hcode63) (by rw [hc14_x1]; rfl)
              simp only [MachineState.setReg_x0] at hc15_raw
              obtain ⟨c15, hc15, hc15_pc', _, hc15_mem', hc15_cost, hc15_reg⟩ := mk_step_pc hc15_raw
              have hmem_fin : readOutWords c15.mem 5 = (t ||| (1#64 <<< pos6)) :: setBal b0 b1 b2 b3 a0 (balAt b0 b1 b2 b3 a0 - 10#64) (b1 + 10#64) ∧
                  readEffects c15.mem 1 = [{{ tag := 0#64, arg0 := a0, arg1 := balAt b0 b1 b2 b3 a0 - 10#64, arg2 := 0#64 }}] := by
                rw [hc15_mem', hc14_mem', hc13_mem', hc12_mem', hc11_mem', hc10_mem', hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_mem', hc4_mem', hc3_mem', hc2_mem', hc1_mem', hq6_mem]
                have hx13_9 : c9.getReg .x13 = a0 := by simp [hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x13]
                have hx30_10 : c10.getReg .x30 = balAt b0 b1 b2 b3 a0 - 10#64 := by simp [hc10_reg, hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_x30]
                have hx29_7 : c7.getReg .x29 = b1 + 10#64 := by simp [hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x29]
                have hx30_6 : c6.getReg .x30 = balAt b0 b1 b2 b3 a0 - 10#64 := by simp [hc6_reg, hc5_x30]
                have hx17_11 : c11.getReg .x17 = EFFECT_BASE := by simp [hc11_reg, hc10_reg, hc9_reg, hc8_x17]
                have hx17_10 : c10.getReg .x17 = EFFECT_BASE := by simp [hc10_reg, hc9_reg, hc8_x17]
                have hx17_9 : c9.getReg .x17 = EFFECT_BASE := by simp [hc9_reg, hc8_x17]
                rw [hx17_11, hx17_10, hx17_9, hc8_x17, hc7_x16, hc6_x28, hc3_x16, hc3_x5, hx13_9, hx30_10, hx29_7, hx30_6, MachineState.getReg_x0]
                exact fused_commit_mem p10.mem t b0 b1 b2 b3 (t ||| (1#64 <<< pos6)) a0 (balAt b0 b1 b2 b3 a0 - 10#64) (b1 + 10#64) hp10_out hb_cases
              have hc15_x10 : c15.getReg .x10 = 0#64 := by simp only [hc15_reg, hc14_reg, hc13_reg, reduceCtorEq, ↓reduceIte]; rfl
              have hc15_x11 : c15.getReg .x11 = BitVec.ofNat 64 pos6 := by
                simp only [hc15_reg, hc14_reg, hc13_reg, hc12_reg, hc11_reg, hc10_reg, hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, reduceCtorEq, ↓reduceIte, hq6_x11]
              have hc15_x12 : c15.getReg .x12 = 1#64 := by simp only [hc15_reg, hc14_reg, ↓reduceIte]; rfl
              have hsuff : BitVec.ule 10#64 (balAt b0 b1 b2 b3 a0) = true := by
                simp only [BitVec.ult, decide_eq_false_iff_not] at hinsuff
                simp only [BitVec.ule, decide_eq_true_eq]; omega
              have hnoovf : BitVec.ule b1 (b1 + 10#64) = true := by
                simp only [BitVec.ult, decide_eq_false_iff_not] at hovf
                simp only [BitVec.ule, decide_eq_true_eq]; omega
              have hinv_post : b1 + 10#64 = BitVec.ofNat 64 (popcountNat (t ||| (1#64 <<< pos6))) * 10#64 :=
                inv_preserved_book t b1 pos6 hpos6_lt hpos6_unset hinv
              refine ⟨(25 + st1 + st2 + st3 + st4 + st5 + st6) + 15, c15,
                stepN_trans hrun_ctz (by
                  rw [stepN_cons 14 q6 c1 hc1, stepN_cons 13 c1 c2 hc2, stepN_cons 12 c2 c3 hc3,
                      stepN_cons 11 c3 c4 hc4, stepN_cons 10 c4 c5 hc5, stepN_cons 9 c5 c6 hc6,
                      stepN_cons 8 c6 c7 hc7, stepN_cons 7 c7 c8 hc8, stepN_cons 6 c8 c9 hc9,
                      stepN_cons 5 c9 c10 hc10, stepN_cons 4 c10 c11 hc11, stepN_cons 3 c11 c12 hc12,
                      stepN_cons 2 c12 c13 hc13, stepN_cons 1 c13 c14 hc14, stepN_cons 0 c14 c15 hc15, stepN_zero]),
                by rw [hc15_pc', hc14_x1]; rfl, ?_, by rw [hc15_x12]; decide, ?_, ?_⟩
              · rw [hc15_cost, hc14_cost, hc13_cost, hc12_cost, hc11_cost, hc10_cost, hc9_cost, hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost]
                obtain ⟨ha, hm, hb', hd⟩ := hq6_cost_tot
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [candidateCostBound, AxisBound.eval, ceilDiv, natLog2] at ha hm hb' hd ⊢ <;> omega
              · change composeDomain paymentGatewaySpec (readOutWords c15.mem 5)
                rw [hmem_fin.1]
                rcases hb_cases with rfl | rfl | rfl <;> exact composeDomain_five _ _ _ _ _ hinv_post
              · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 0#64 a0 a1 a2
                  {{ status := c15.getReg .x10, reply := c15.getReg .x11,
                    postState := readOutWords c15.mem 5, effects := readEffects c15.mem (c15.getReg .x12).toNat }}
                rw [hc15_x10, hc15_x11, hc15_x12]
                have h1to : (1#64 : Word).toNat = 1 := rfl
                rw [h1to, hmem_fin.1, hmem_fin.2]
                exact compose_book_accept_valid t b0 b1 b2 b3 a0 a1 a2 pos6 hpos6_lt hpos6_unset hpos6_min hb_cases hsuff hnoovf
  · -- === cmd != 0: chk_cancel (word 64, CODE_BASE + 256#64) ===
    have hne0 : (p10.getReg .x12 != p10.getReg .x0) = true := by rw [hp10_x12]; simp [hcmd0]
    rw [hne0] at hbr10_raw; simp only [↓reduceIte] at hbr10_raw
    obtain ⟨m1, hm1, hm1_pc', hm1_code', hm1_mem', hm1_cost, hm1_reg⟩ := mk_step_pc hbr10_raw
    have hm1_pc : m1.pc = CODE_BASE + 256#64 := by rw [hm1_pc', hp10_pc]; rfl
    have hm1_code : m1.code = loadWords CODE_BASE candidateWords := by rw [hm1_code', hp10_code]
    -- Word 64: ADDI x28, x0, 1
    obtain ⟨m2, hm2, hm2_pc', hm2_code', hm2_mem', hm2_cost, hm2_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI m1 .x28 .x0 1#12 (by rw [hm1_code, hm1_pc]; exact hcode64))
    have hm2_pc : m2.pc = CODE_BASE + 260#64 := by rw [hm2_pc', hm1_pc]; rfl
    have hm2_code : m2.code = loadWords CODE_BASE candidateWords := by rw [hm2_code', hm1_code]
    have hm2_x12 : m2.getReg .x12 = cmd := by simp [hm2_reg, hm1_reg, hp10_x12]
    have hm2_x28 : m2.getReg .x28 = 1#64 := by rw [hm2_reg]; rfl
    -- Word 65: BNE x12, x28, reject (128)
    have hbr65_raw := step_BNE m2 .x12 .x28 128#13 (by rw [hm2_code, hm2_pc]; exact hcode65) (by decide) (fun _ => by rw [hm2_pc]; rfl)
    by_cases hcmd1 : cmd = 1#64
    · -- === cmd == 1: cancel(s = a0, buyer = a1) ===
      subst hcmd1
      have hne1 : (m2.getReg .x12 != m2.getReg .x28) = false := by rw [hm2_x12, hm2_x28]; rfl
      rw [hne1] at hbr65_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr65_raw
      obtain ⟨m3, hm3, hm3_pc', hm3_code', hm3_mem', hm3_cost, hm3_reg⟩ := mk_step_pc hbr65_raw
      have hm3_pc : m3.pc = CODE_BASE + 264#64 := by rw [hm3_pc', hm2_pc]; rfl
      have hm3_code : m3.code = loadWords CODE_BASE candidateWords := by rw [hm3_code', hm2_code]
      -- Word 66: ADDI x29, x0, 64
      obtain ⟨m4, hm4, hm4_pc', hm4_code', hm4_mem', hm4_cost, hm4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI m3 .x29 .x0 64#12 (by rw [hm3_code, hm3_pc]; exact hcode66))
      have hm4_pc : m4.pc = CODE_BASE + 268#64 := by rw [hm4_pc', hm3_pc]; rfl
      have hm4_code : m4.code = loadWords CODE_BASE candidateWords := by rw [hm4_code', hm3_code]
      have hm4_x13 : m4.getReg .x13 = a0 := by simp [hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x13]
      have hm4_x29 : m4.getReg .x29 = 64#64 := by rw [hm4_reg]; rfl
      -- Word 67: BGEU x13, x29, reject (120)
      have hbr67_raw := step_BGEU m4 .x13 .x29 120#13 (by rw [hm4_code, hm4_pc]; exact hcode67) (by decide) (fun _ => by rw [hm4_pc]; rfl)
      cases hlt64 : BitVec.ult a0 64#64 with
      | false =>
        have hge : (!BitVec.ult (m4.getReg .x13) (m4.getReg .x29)) = true := by rw [hm4_x13, hm4_x29, hlt64]; rfl
        rw [hge] at hbr67_raw; simp only [↓reduceIte] at hbr67_raw
        obtain ⟨m5, hm5, hm5_pc', hm5_code', hm5_mem', hm5_cost, hm5_reg⟩ := mk_step_pc hbr67_raw
        obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
          hrej m5 (by rw [hm5_code', hm4_code]) (by rw [hm5_pc', hm4_pc]; rfl)
            (by simp [hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1])
            (by rw [hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem']; exact hp10_out)
        have hfail : ¬ (a0.toNat < 64 ∧ t.getLsbD a0.toNat = true) := by
          intro ⟨h, _⟩; simp only [BitVec.ult, decide_eq_false_iff_not] at hlt64; exact hlt64 h
        refine ⟨(10 + 5) + 4, sf,
          stepN_trans (stepN_trans hrun_p10 (by rw [stepN_cons 4 p10 m1 hm1, stepN_cons 3 m1 m2 hm2, stepN_cons 2 m2 m3 hm3, stepN_cons 1 m3 m4 hm4, stepN_cons 0 m4 m5 hm5, stepN_zero])) hrf,
          hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
        · rw [hsf_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost, hp10_cost']
          refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
          exact compose_cancel_reject_seats_valid t b0 b1 b2 b3 a0 a1 a2 hfail
      | true =>
        have hs_lt64 : a0.toNat < 64 := by simp only [BitVec.ult, decide_eq_true_eq] at hlt64; exact hlt64
        have hge : (!BitVec.ult (m4.getReg .x13) (m4.getReg .x29)) = false := by rw [hm4_x13, hm4_x29, hlt64]; rfl
        rw [hge] at hbr67_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr67_raw
        obtain ⟨m5, hm5, hm5_pc', hm5_code', hm5_mem', hm5_cost, hm5_reg⟩ := mk_step_pc hbr67_raw
        have hm5_pc : m5.pc = CODE_BASE + 272#64 := by rw [hm5_pc', hm4_pc]; rfl
        have hm5_code : m5.code = loadWords CODE_BASE candidateWords := by rw [hm5_code', hm4_code]
        -- Word 68: SRL x29, x5, x13
        obtain ⟨m6, hm6, hm6_pc', hm6_code', hm6_mem', hm6_cost, hm6_reg⟩ :=
          mk_step_reg (by decide) (step_SRL m5 .x29 .x5 .x13 (by rw [hm5_code, hm5_pc]; exact hcode68))
        have hm6_pc : m6.pc = CODE_BASE + 276#64 := by rw [hm6_pc', hm5_pc]; rfl
        have hm6_code : m6.code = loadWords CODE_BASE candidateWords := by rw [hm6_code', hm5_code]
        have hm6_x29 : m6.getReg .x29 = BitVec.ushiftRight t a0.toNat := by
          rw [hm6_reg]; simp only [↓reduceIte, hm5_reg, hm4_x13, Nat.mod_eq_of_lt hs_lt64]
          simp [hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x5]
        -- Word 69: ANDI x29, x29, 1
        obtain ⟨m7, hm7, hm7_pc', hm7_code', hm7_mem', hm7_cost, hm7_reg⟩ :=
          mk_step_reg (by decide) (step_ANDI m6 .x29 .x29 1#12 (by rw [hm6_code, hm6_pc]; exact hcode69))
        have hm7_pc : m7.pc = CODE_BASE + 280#64 := by rw [hm7_pc', hm6_pc]; rfl
        have hm7_code : m7.code = loadWords CODE_BASE candidateWords := by rw [hm7_code', hm6_code]
        have hm7_x29 : m7.getReg .x29 = BitVec.ushiftRight t a0.toNat &&& BitVec.signExtend 64 1#12 := by
          rw [hm7_reg]; simp only [↓reduceIte, hm6_x29]
        -- Word 70: BEQ x29, x0, reject (108)
        have hbr70_raw := step_BEQ m7 .x29 .x0 108#13 (by rw [hm7_code, hm7_pc]; exact hcode70) (by decide) (fun _ => by rw [hm7_pc]; rfl)
        cases hbit : t.getLsbD a0.toNat with
        | false =>
          have heq0 : (m7.getReg .x29 == m7.getReg .x0) = true := by
            rw [hm7_x29]; exact (srl_and1_eq_zero_iff t a0.toNat hs_lt64).mpr hbit
          rw [heq0] at hbr70_raw; simp only [↓reduceIte] at hbr70_raw
          obtain ⟨m8, hm8, hm8_pc', hm8_code', hm8_mem', hm8_cost, hm8_reg⟩ := mk_step_pc hbr70_raw
          obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
            hrej m8 (by rw [hm8_code', hm7_code]) (by rw [hm8_pc', hm7_pc]; rfl)
              (by simp [hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1])
              (by rw [hm8_mem', hm7_mem', hm6_mem', hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem']; exact hp10_out)
          refine ⟨(10 + 8) + 4, sf,
            stepN_trans (stepN_trans hrun_p10 (by rw [stepN_cons 7 p10 m1 hm1, stepN_cons 6 m1 m2 hm2, stepN_cons 5 m2 m3 hm3, stepN_cons 4 m3 m4 hm4, stepN_cons 3 m4 m5 hm5, stepN_cons 2 m5 m6 hm6, stepN_cons 1 m6 m7 hm7, stepN_cons 0 m7 m8 hm8, stepN_zero])) hrf,
            hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
          · rw [hsf_cost, hm8_cost, hm7_cost, hm6_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost, hp10_cost']
            refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
          · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
            exact compose_cancel_reject_seats_valid t b0 b1 b2 b3 a0 a1 a2 (fun ⟨_, h⟩ => by rw [hbit] at h; exact Bool.noConfusion h)
        | true =>
          have heq0 : (m7.getReg .x29 == m7.getReg .x0) = false := by
            cases hb0 : (m7.getReg .x29 == m7.getReg .x0) with
            | false => rfl
            | true =>
              rw [hm7_x29] at hb0
              have hf := (srl_and1_eq_zero_iff t a0.toNat hs_lt64).mp hb0
              rw [hbit] at hf; exact Bool.noConfusion hf
          rw [heq0] at hbr70_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr70_raw
          obtain ⟨m8, hm8, hm8_pc', hm8_code', hm8_mem', hm8_cost, hm8_reg⟩ := mk_step_pc hbr70_raw
          have hm8_pc : m8.pc = CODE_BASE + 284#64 := by rw [hm8_pc', hm7_pc]; rfl
          have hm8_code : m8.code = loadWords CODE_BASE candidateWords := by rw [hm8_code', hm7_code]
          have hm8_mem : m8.mem = p10.mem := by rw [hm8_mem', hm7_mem', hm6_mem', hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem']
          have hrun_m8 : stepN 18 s0 = some m8 :=
            stepN_trans hrun_p10 (by rw [stepN_cons 7 p10 m1 hm1, stepN_cons 6 m1 m2 hm2, stepN_cons 5 m2 m3 hm3, stepN_cons 4 m3 m4 hm4, stepN_cons 3 m4 m5 hm5, stepN_cons 2 m5 m6 hm6, stepN_cons 1 m6 m7 hm7, stepN_cons 0 m7 m8 hm8, stepN_zero])
          have hm8_cost' : m8.cost = {{ alu := 4, mem := 10, branch := 4, mulDiv := 0 }} := by
            rw [hm8_cost, hm7_cost, hm6_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost, hp10_cost']; rfl
          -- Word 71: ADDI x29, x0, 4
          obtain ⟨m9, hm9, hm9_pc', hm9_code', hm9_mem', hm9_cost, hm9_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI m8 .x29 .x0 4#12 (by rw [hm8_code, hm8_pc]; exact hcode71))
          have hm9_pc : m9.pc = CODE_BASE + 288#64 := by rw [hm9_pc', hm8_pc]; rfl
          have hm9_code : m9.code = loadWords CODE_BASE candidateWords := by rw [hm9_code', hm8_code]
          have hm9_x14 : m9.getReg .x14 = a1 := by simp [hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x14]
          have hm9_x29 : m9.getReg .x29 = 4#64 := by rw [hm9_reg]; rfl
          -- Word 72: BGEU x14, x29, reject (100)
          have hbr72_raw := step_BGEU m9 .x14 .x29 100#13 (by rw [hm9_code, hm9_pc]; exact hcode72) (by decide) (fun _ => by rw [hm9_pc]; rfl)
          cases hlt4 : BitVec.ult a1 4#64 with
          | false =>
            have hge : (!BitVec.ult (m9.getReg .x14) (m9.getReg .x29)) = true := by rw [hm9_x14, hm9_x29, hlt4]; rfl
            rw [hge] at hbr72_raw; simp only [↓reduceIte] at hbr72_raw
            obtain ⟨m10, hm10, hm10_pc', hm10_code', hm10_mem', hm10_cost, hm10_reg⟩ := mk_step_pc hbr72_raw
            obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
              hrej m10 (by rw [hm10_code', hm9_code]) (by rw [hm10_pc', hm9_pc]; rfl)
                (by simp [hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1])
                (by rw [hm10_mem', hm9_mem', hm8_mem]; exact hp10_out)
            refine ⟨(18 + 2) + 4, sf,
              stepN_trans (stepN_trans hrun_m8 (by rw [stepN_cons 1 m8 m9 hm9, stepN_cons 0 m9 m10 hm10, stepN_zero])) hrf,
              hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
            · rw [hsf_cost, hm10_cost, hm9_cost, hm8_cost']
              refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
              exact compose_cancel_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hs_lt64 hbit (Or.inl hlt4)
          | true =>
            have hge : (!BitVec.ult (m9.getReg .x14) (m9.getReg .x29)) = false := by rw [hm9_x14, hm9_x29, hlt4]; rfl
            rw [hge] at hbr72_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr72_raw
            obtain ⟨m10, hm10, hm10_pc', hm10_code', hm10_mem', hm10_cost, hm10_reg⟩ := mk_step_pc hbr72_raw
            have hm10_pc : m10.pc = CODE_BASE + 292#64 := by rw [hm10_pc', hm9_pc]; rfl
            have hm10_code : m10.code = loadWords CODE_BASE candidateWords := by rw [hm10_code', hm9_code]
            have hm10_x14 : m10.getReg .x14 = a1 := by simp [hm10_reg, hm9_x14]
            have hm10_x28 : m10.getReg .x28 = 1#64 := by simp [hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_x28]
            -- Word 73: BEQ x14, x28, reject (96)
            have hbr73_raw := step_BEQ m10 .x14 .x28 96#13 (by rw [hm10_code, hm10_pc]; exact hcode73) (by decide) (fun _ => by rw [hm10_pc]; rfl)
            by_cases ha11 : a1 = 1#64
            · have heq1 : (m10.getReg .x14 == m10.getReg .x28) = true := by rw [hm10_x14, hm10_x28, ha11]; rfl
              rw [heq1] at hbr73_raw; simp only [↓reduceIte] at hbr73_raw
              obtain ⟨m11, hm11, hm11_pc', hm11_code', hm11_mem', hm11_cost, hm11_reg⟩ := mk_step_pc hbr73_raw
              obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                hrej m11 (by rw [hm11_code', hm10_code]) (by rw [hm11_pc', hm10_pc]; rfl)
                  (by simp [hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1])
                  (by rw [hm11_mem', hm10_mem', hm9_mem', hm8_mem]; exact hp10_out)
              refine ⟨(18 + 3) + 4, sf,
                stepN_trans (stepN_trans hrun_m8 (by rw [stepN_cons 2 m8 m9 hm9, stepN_cons 1 m9 m10 hm10, stepN_cons 0 m10 m11 hm11, stepN_zero])) hrf,
                hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
              · rw [hsf_cost, hm11_cost, hm10_cost, hm9_cost, hm8_cost']
                refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
              · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                exact compose_cancel_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hs_lt64 hbit (Or.inr (Or.inl ha11))
            · have heq1 : (m10.getReg .x14 == m10.getReg .x28) = false := by rw [hm10_x14, hm10_x28]; simp [ha11]
              rw [heq1] at hbr73_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr73_raw
              obtain ⟨m11, hm11, hm11_pc', hm11_code', hm11_mem', hm11_cost, hm11_reg⟩ := mk_step_pc hbr73_raw
              have hm11_pc : m11.pc = CODE_BASE + 296#64 := by rw [hm11_pc', hm10_pc]; rfl
              have hm11_code : m11.code = loadWords CODE_BASE candidateWords := by rw [hm11_code', hm10_code]
              have hb_cases : a1 = 0#64 ∨ a1 = 2#64 ∨ a1 = 3#64 := buyer_cases a1 hlt4 ha11
              -- Word 74: ADDI x31, x0, 10
              obtain ⟨m12, hm12, hm12_pc', hm12_code', hm12_mem', hm12_cost, hm12_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI m11 .x31 .x0 10#12 (by rw [hm11_code, hm11_pc]; exact hcode74))
              have hm12_pc : m12.pc = CODE_BASE + 300#64 := by rw [hm12_pc', hm11_pc]; rfl
              have hm12_code : m12.code = loadWords CODE_BASE candidateWords := by rw [hm12_code', hm11_code]
              have hm12_x6 : m12.getReg .x6 = b1 := by simp [hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x6]
              have hm12_x31 : m12.getReg .x31 = 10#64 := by rw [hm12_reg]; rfl
              -- Word 75: BLTU x6, x31, reject (88)
              have hbr75_raw := step_BLTU m12 .x6 .x31 88#13 (by rw [hm12_code, hm12_pc]; exact hcode75) (by decide) (fun _ => by rw [hm12_pc]; rfl)
              cases hinsuff : BitVec.ult b1 10#64 with
              | true =>
                have hlt : BitVec.ult (m12.getReg .x6) (m12.getReg .x31) = true := by rw [hm12_x6, hm12_x31, hinsuff]
                rw [hlt] at hbr75_raw; simp only [↓reduceIte] at hbr75_raw
                obtain ⟨m13, hm13, hm13_pc', hm13_code', hm13_mem', hm13_cost, hm13_reg⟩ := mk_step_pc hbr75_raw
                obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                  hrej m13 (by rw [hm13_code', hm12_code]) (by rw [hm13_pc', hm12_pc]; rfl)
                    (by simp [hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1])
                    (by rw [hm13_mem', hm12_mem', hm11_mem', hm10_mem', hm9_mem', hm8_mem]; exact hp10_out)
                refine ⟨(18 + 5) + 4, sf,
                  stepN_trans (stepN_trans hrun_m8 (by rw [stepN_cons 4 m8 m9 hm9, stepN_cons 3 m9 m10 hm10, stepN_cons 2 m10 m11 hm11, stepN_cons 1 m11 m12 hm12, stepN_cons 0 m12 m13 hm13, stepN_zero])) hrf,
                  hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
                · rw [hsf_cost, hm13_cost, hm12_cost, hm11_cost, hm10_cost, hm9_cost, hm8_cost']
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
                · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                  exact compose_cancel_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hs_lt64 hbit (Or.inr (Or.inr ⟨hb_cases, Or.inl hinsuff⟩))
              | false =>
                have hlt : BitVec.ult (m12.getReg .x6) (m12.getReg .x31) = false := by rw [hm12_x6, hm12_x31, hinsuff]
                rw [hlt] at hbr75_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr75_raw
                obtain ⟨m13, hm13, hm13_pc', hm13_code', hm13_mem', hm13_cost, hm13_reg⟩ := mk_step_pc hbr75_raw
                have hm13_pc : m13.pc = CODE_BASE + 304#64 := by rw [hm13_pc', hm12_pc]; rfl
                have hm13_code : m13.code = loadWords CODE_BASE candidateWords := by rw [hm13_code', hm12_code]
                -- Words 76..79: SLLI x29, ADD x30, LD x30, ADD x7
                obtain ⟨m14, hm14, hm14_pc', hm14_code', hm14_mem', hm14_cost, hm14_reg⟩ :=
                  mk_step_reg (by decide) (step_SLLI m13 .x29 .x14 3#6 (by rw [hm13_code, hm13_pc]; exact hcode76))
                have hm14_pc : m14.pc = CODE_BASE + 308#64 := by rw [hm14_pc', hm13_pc]; rfl
                have hm14_code : m14.code = loadWords CODE_BASE candidateWords := by rw [hm14_code', hm13_code]
                have hm14_x29 : m14.getReg .x29 = a1 <<< 3 := by rw [hm14_reg]; simp [hm13_reg, hm12_reg, hm11_reg, hm10_x14]
                obtain ⟨m15, hm15, hm15_pc', hm15_code', hm15_mem', hm15_cost, hm15_reg⟩ :=
                  mk_step_reg (by decide) (step_ADD m14 .x30 .x10 .x29 (by rw [hm14_code, hm14_pc]; exact hcode77))
                have hm15_pc : m15.pc = CODE_BASE + 312#64 := by rw [hm15_pc', hm14_pc]; rfl
                have hm15_code : m15.code = loadWords CODE_BASE candidateWords := by rw [hm15_code', hm14_code]
                have hm15_x30 : m15.getReg .x30 = IN_BASE + (a1 <<< 3) := by
                  rw [hm15_reg]; simp only [↓reduceIte, hm14_x29]
                  simp [hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x10]
                have hvalid_inb : isValidAlignedAddr (m15.getReg .x30 + BitVec.signExtend 64 8#12) 8 = true := by
                  rw [hm15_x30]; rcases hb_cases with rfl | rfl | rfl <;> decide
                obtain ⟨m16, hm16, hm16_pc', hm16_code', hm16_mem', hm16_cost, hm16_reg⟩ :=
                  mk_step_reg (by decide) (step_LD m15 .x30 .x30 8#12 (by rw [hm15_code, hm15_pc]; exact hcode78) hvalid_inb)
                have hm16_pc : m16.pc = CODE_BASE + 316#64 := by rw [hm16_pc', hm15_pc]; rfl
                have hm16_code : m16.code = loadWords CODE_BASE candidateWords := by rw [hm16_code', hm15_code]
                have hm16_mem : m16.mem = p10.mem := by
                  rw [hm16_mem', hm15_mem', hm14_mem', hm13_mem', hm12_mem', hm11_mem', hm10_mem', hm9_mem', hm8_mem]
                have hm16_x30 : m16.getReg .x30 = balAt b0 b1 b2 b3 a1 := by
                  rw [hm16_reg]; simp only [↓reduceIte, hm15_x30]
                  rw [hm15_mem', hm14_mem', hm13_mem', hm12_mem', hm11_mem', hm10_mem', hm9_mem', hm8_mem]
                  rcases hb_cases with rfl | rfl | rfl
                  · exact hp10_in1
                  · exact hp10_in3
                  · exact hp10_in4
                obtain ⟨m17, hm17, hm17_pc', hm17_code', hm17_mem', hm17_cost, hm17_reg⟩ :=
                  mk_step_reg (by decide) (step_ADD m16 .x7 .x30 .x31 (by rw [hm16_code, hm16_pc]; exact hcode79))
                have hm17_pc : m17.pc = CODE_BASE + 320#64 := by rw [hm17_pc', hm16_pc]; rfl
                have hm17_code : m17.code = loadWords CODE_BASE candidateWords := by rw [hm17_code', hm16_code]
                have hm17_x30 : m17.getReg .x30 = balAt b0 b1 b2 b3 a1 := by simp [hm17_reg, hm16_x30]
                have hm17_x7 : m17.getReg .x7 = balAt b0 b1 b2 b3 a1 + 10#64 := by
                  rw [hm17_reg]; simp only [↓reduceIte, hm16_x30]
                  have hx31' : m16.getReg .x31 = 10#64 := by simp [hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_x31]
                  rw [hx31']
                have hrun_m17 : stepN 27 s0 = some m17 :=
                  stepN_trans hrun_m8 (by
                    rw [stepN_cons 8 m8 m9 hm9, stepN_cons 7 m9 m10 hm10, stepN_cons 6 m10 m11 hm11,
                        stepN_cons 5 m11 m12 hm12, stepN_cons 4 m12 m13 hm13, stepN_cons 3 m13 m14 hm14,
                        stepN_cons 2 m14 m15 hm15, stepN_cons 1 m15 m16 hm16, stepN_cons 0 m16 m17 hm17, stepN_zero])
                have hm17_cost' : m17.cost = {{ alu := 9, mem := 11, branch := 7, mulDiv := 0 }} := by
                  rw [hm17_cost, hm16_cost, hm15_cost, hm14_cost, hm13_cost, hm12_cost, hm11_cost, hm10_cost, hm9_cost, hm8_cost']; rfl
                -- Word 80: BLTU x7, x30, reject (68)
                have hbr80_raw := step_BLTU m17 .x7 .x30 68#13 (by rw [hm17_code, hm17_pc]; exact hcode80) (by decide) (fun _ => by rw [hm17_pc]; rfl)
                cases hovf : BitVec.ult (balAt b0 b1 b2 b3 a1 + 10#64) (balAt b0 b1 b2 b3 a1) with
                | true =>
                  have hlt' : BitVec.ult (m17.getReg .x7) (m17.getReg .x30) = true := by rw [hm17_x7, hm17_x30, hovf]
                  rw [hlt'] at hbr80_raw; simp only [↓reduceIte] at hbr80_raw
                  obtain ⟨m18, hm18, hm18_pc', hm18_code', hm18_mem', hm18_cost, hm18_reg⟩ := mk_step_pc hbr80_raw
                  obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                    hrej m18 (by rw [hm18_code', hm17_code]) (by rw [hm18_pc', hm17_pc]; rfl)
                      (by simp [hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1])
                      (by rw [hm18_mem', hm17_mem', hm16_mem]; exact hp10_out)
                  refine ⟨(27 + 1) + 4, sf,
                    stepN_trans (stepN_trans hrun_m17 (by rw [stepN_cons 0 m17 m18 hm18, stepN_zero])) hrf,
                    hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
                  · rw [hsf_cost, hm18_cost, hm17_cost']
                    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
                  · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                    exact compose_cancel_reject_ledger_valid t b0 b1 b2 b3 a0 a1 a2 hs_lt64 hbit (Or.inr (Or.inr ⟨hb_cases, Or.inr hovf⟩))
                | false =>
                  have hlt' : BitVec.ult (m17.getReg .x7) (m17.getReg .x30) = false := by rw [hm17_x7, hm17_x30, hovf]
                  rw [hlt'] at hbr80_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr80_raw
                  obtain ⟨m18, hm18, hm18_pc', hm18_code', hm18_mem', hm18_cost, hm18_reg⟩ := mk_step_pc hbr80_raw
                  have hm18_pc : m18.pc = CODE_BASE + 324#64 := by rw [hm18_pc', hm17_pc]; rfl
                  have hm18_code : m18.code = loadWords CODE_BASE candidateWords := by rw [hm18_code', hm17_code]
                  have hm18_mem : m18.mem = p10.mem := by rw [hm18_mem', hm17_mem', hm16_mem]
                  -- Commit cancel (words 81..96, 16 steps)
                  obtain ⟨d1, hd1, hd1_pc', hd1_code', hd1_mem', hd1_cost, hd1_reg⟩ :=
                    mk_step_reg (by decide) (step_SLL m18 .x28 .x28 .x13 (by rw [hm18_code, hm18_pc]; exact hcode81))
                  have hd1_pc : d1.pc = CODE_BASE + 328#64 := by rw [hd1_pc', hm18_pc]; rfl
                  have hd1_x28 : d1.getReg .x28 = 1#64 <<< a0.toNat := by
                    rw [hd1_reg]; simp only [↓reduceIte]
                    have hx28' : m18.getReg .x28 = 1#64 := by simp [hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_x28]
                    have hx13' : m18.getReg .x13 = a0 := by simp [hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_x13]
                    rw [hx28', hx13', Nat.mod_eq_of_lt hs_lt64]
                  obtain ⟨d2, hd2, hd2_pc', hd2_code', hd2_mem', hd2_cost, hd2_reg⟩ :=
                    mk_step_reg (by decide) (step_XORI d1 .x28 .x28 0xfff#12 (by rw [hd1_code', hm18_code, hd1_pc]; exact hcode82))
                  have hd2_pc : d2.pc = CODE_BASE + 332#64 := by rw [hd2_pc', hd1_pc]; rfl
                  have hd2_x28 : d2.getReg .x28 = ~~~(1#64 <<< a0.toNat) := by
                    rw [hd2_reg]; simp only [↓reduceIte, hd1_x28]; exact xori_neg1 _
                  obtain ⟨d3, hd3, hd3_pc', hd3_code', hd3_mem', hd3_cost, hd3_reg⟩ :=
                    mk_step_reg (by decide) (step_AND d2 .x5 .x5 .x28 (by rw [hd2_code', hd1_code', hm18_code, hd2_pc]; exact hcode83))
                  have hd3_pc : d3.pc = CODE_BASE + 336#64 := by rw [hd3_pc', hd2_pc]; rfl
                  have hd3_x5 : d3.getReg .x5 = t &&& ~~~(1#64 <<< a0.toNat) := by
                    rw [hd3_reg]; simp only [↓reduceIte, hd2_x28]
                    have hx5' : d2.getReg .x5 = t := by simp [hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x5]
                    rw [hx5']
                  have hd3_x16 : d3.getReg .x16 = OUT_BASE := by simp [hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x16]
                  obtain ⟨d4, hd4, hd4_pc', hd4_code', hd4_mem', hd4_cost, hd4_reg⟩ :=
                    mk_step_mem (step_SD d3 .x16 .x5 0#12 (by rw [hd3_code', hd2_code', hd1_code', hm18_code, hd3_pc]; exact hcode84) (by rw [hd3_x16]; decide))
                  have hd4_pc : d4.pc = CODE_BASE + 340#64 := by rw [hd4_pc', hd3_pc]; rfl
                  obtain ⟨d5, hd5, hd5_pc', hd5_code', hd5_mem', hd5_cost, hd5_reg⟩ :=
                    mk_step_reg (by decide) (step_SUB d4 .x6 .x6 .x31 (by rw [hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd4_pc]; exact hcode85))
                  have hd5_pc : d5.pc = CODE_BASE + 344#64 := by rw [hd5_pc', hd4_pc]; rfl
                  have hd5_x6 : d5.getReg .x6 = b1 - 10#64 := by
                    rw [hd5_reg]; simp only [↓reduceIte]
                    have hx6' : d4.getReg .x6 = b1 := by simp [hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_x6]
                    have hx31' : d4.getReg .x31 = 10#64 := by simp [hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_x31]
                    rw [hx6', hx31']
                  have hd5_x16 : d5.getReg .x16 = OUT_BASE := by simp [hd5_reg, hd4_reg, hd3_x16]
                  obtain ⟨d6, hd6, hd6_pc', hd6_code', hd6_mem', hd6_cost, hd6_reg⟩ :=
                    mk_step_mem (step_SD d5 .x16 .x6 16#12 (by rw [hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd5_pc]; exact hcode86) (by rw [hd5_x16]; decide))
                  have hd6_pc : d6.pc = CODE_BASE + 348#64 := by rw [hd6_pc', hd5_pc]; rfl
                  obtain ⟨d7, hd7, hd7_pc', hd7_code', hd7_mem', hd7_cost, hd7_reg⟩ :=
                    mk_step_reg (by decide) (step_ADD d6 .x29 .x16 .x29 (by rw [hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd6_pc]; exact hcode87))
                  have hd7_pc : d7.pc = CODE_BASE + 352#64 := by rw [hd7_pc', hd6_pc]; rfl
                  have hd7_x29 : d7.getReg .x29 = OUT_BASE + (a1 <<< 3) := by
                    rw [hd7_reg]; simp only [↓reduceIte, hd6_reg, hd5_x16]
                    have hx29' : d5.getReg .x29 = a1 <<< 3 := by simp [hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_x29]
                    rw [hx29']
                  have hvalid_outb : isValidAlignedAddr (d7.getReg .x29 + BitVec.signExtend 64 8#12) 8 = true := by
                    rw [hd7_x29]; rcases hb_cases with rfl | rfl | rfl <;> decide
                  obtain ⟨d8, hd8, hd8_pc', hd8_code', hd8_mem', hd8_cost, hd8_reg⟩ :=
                    mk_step_mem (step_SD d7 .x29 .x7 8#12 (by rw [hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd7_pc]; exact hcode88) hvalid_outb)
                  have hd8_pc : d8.pc = CODE_BASE + 356#64 := by rw [hd8_pc', hd7_pc]; rfl
                  have hd8_x17 : d8.getReg .x17 = EFFECT_BASE := by simp [hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x17]
                  obtain ⟨d9, hd9, hd9_pc', hd9_code', hd9_mem', hd9_cost, hd9_reg⟩ :=
                    mk_step_mem (step_SD d8 .x17 .x0 0#12 (by rw [hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd8_pc]; exact hcode89) (by rw [hd8_x17]; decide))
                  have hd9_pc : d9.pc = CODE_BASE + 360#64 := by rw [hd9_pc', hd8_pc]; rfl
                  obtain ⟨d10, hd10, hd10_pc', hd10_code', hd10_mem', hd10_cost, hd10_reg⟩ :=
                    mk_step_mem (step_SD d9 .x17 .x14 8#12 (by rw [hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd9_pc]; exact hcode90) (by rw [hd9_reg, hd8_x17]; decide))
                  have hd10_pc : d10.pc = CODE_BASE + 364#64 := by rw [hd10_pc', hd9_pc]; rfl
                  obtain ⟨d11, hd11, hd11_pc', hd11_code', hd11_mem', hd11_cost, hd11_reg⟩ :=
                    mk_step_mem (step_SD d10 .x17 .x7 16#12 (by rw [hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd10_pc]; exact hcode91) (by rw [hd10_reg, hd9_reg, hd8_x17]; decide))
                  have hd11_pc : d11.pc = CODE_BASE + 368#64 := by rw [hd11_pc', hd10_pc]; rfl
                  obtain ⟨d12, hd12, hd12_pc', hd12_code', hd12_mem', hd12_cost, hd12_reg⟩ :=
                    mk_step_mem (step_SD d11 .x17 .x0 24#12 (by rw [hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd11_pc]; exact hcode92) (by rw [hd11_reg, hd10_reg, hd9_reg, hd8_x17]; decide))
                  have hd12_pc : d12.pc = CODE_BASE + 372#64 := by rw [hd12_pc', hd11_pc]; rfl
                  obtain ⟨d13, hd13, hd13_pc', hd13_code', hd13_mem', hd13_cost, hd13_reg⟩ :=
                    mk_step_reg (by decide) (step_ADDI d12 .x10 .x0 0#12 (by rw [hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd12_pc]; exact hcode93))
                  have hd13_pc : d13.pc = CODE_BASE + 376#64 := by rw [hd13_pc', hd12_pc]; rfl
                  obtain ⟨d14, hd14, hd14_pc', hd14_code', hd14_mem', hd14_cost, hd14_reg⟩ :=
                    mk_step_reg (by decide) (step_ADDI d13 .x11 .x0 0#12 (by rw [hd13_code', hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd13_pc]; exact hcode94))
                  have hd14_pc : d14.pc = CODE_BASE + 380#64 := by rw [hd14_pc', hd13_pc]; rfl
                  obtain ⟨d15, hd15, hd15_pc', hd15_code', hd15_mem', hd15_cost, hd15_reg⟩ :=
                    mk_step_reg (by decide) (step_ADDI d14 .x12 .x0 1#12 (by rw [hd14_code', hd13_code', hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd14_pc]; exact hcode95))
                  have hd15_pc : d15.pc = CODE_BASE + 384#64 := by rw [hd15_pc', hd14_pc]; rfl
                  have hd15_x1 : d15.getReg .x1 = HALT_ADDR := by
                    simp [hd15_reg, hd14_reg, hd13_reg, hd12_reg, hd11_reg, hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_reg, hm9_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hp10_x1]
                  have hd16_raw := step_JALR d15 .x0 .x1 0#12 (by rw [hd15_code', hd14_code', hd13_code', hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm18_code, hd15_pc]; exact hcode96) (by rw [hd15_x1]; rfl)
                  simp only [MachineState.setReg_x0] at hd16_raw
                  obtain ⟨d16, hd16, hd16_pc', _, hd16_mem', hd16_cost, hd16_reg⟩ := mk_step_pc hd16_raw
                  have hmem_fin : readOutWords d16.mem 5 = (t &&& ~~~(1#64 <<< a0.toNat)) :: setBal b0 b1 b2 b3 a1 (balAt b0 b1 b2 b3 a1 + 10#64) (b1 - 10#64) ∧
                      readEffects d16.mem 1 = [{{ tag := 0#64, arg0 := a1, arg1 := balAt b0 b1 b2 b3 a1 + 10#64, arg2 := 0#64 }}] := by
                    rw [hd16_mem', hd15_mem', hd14_mem', hd13_mem', hd12_mem', hd11_mem', hd10_mem', hd9_mem', hd8_mem', hd7_mem', hd6_mem', hd5_mem', hd4_mem', hd3_mem', hd2_mem', hd1_mem', hm18_mem]
                    have hx14_9 : d9.getReg .x14 = a1 := by simp [hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_reg, hm12_reg, hm11_reg, hm10_x14]
                    have hx7_10 : d10.getReg .x7 = balAt b0 b1 b2 b3 a1 + 10#64 := by simp [hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_x7]
                    have hx7_7 : d7.getReg .x7 = balAt b0 b1 b2 b3 a1 + 10#64 := by simp [hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm18_reg, hm17_x7]
                    have hx17_11 : d11.getReg .x17 = EFFECT_BASE := by simp [hd11_reg, hd10_reg, hd9_reg, hd8_x17]
                    have hx17_10 : d10.getReg .x17 = EFFECT_BASE := by simp [hd10_reg, hd9_reg, hd8_x17]
                    have hx17_9 : d9.getReg .x17 = EFFECT_BASE := by simp [hd9_reg, hd8_x17]
                    rw [hx17_11, hx17_10, hx17_9, hd8_x17, hd7_x29, hd5_x16, hd5_x6, hd3_x16, hd3_x5, hx14_9, hx7_10, hx7_7, MachineState.getReg_x0]
                    exact fused_commit_cancel_mem p10.mem t b0 b1 b2 b3 (t &&& ~~~(1#64 <<< a0.toNat)) a1 (balAt b0 b1 b2 b3 a1 + 10#64) (b1 - 10#64) hp10_out hb_cases
                  have hd16_x10 : d16.getReg .x10 = 0#64 := by simp only [hd16_reg, hd15_reg, hd14_reg, hd13_reg, reduceCtorEq, ↓reduceIte]; rfl
                  have hd16_x11 : d16.getReg .x11 = 0#64 := by simp only [hd16_reg, hd15_reg, hd14_reg, reduceCtorEq, ↓reduceIte]; rfl
                  have hd16_x12 : d16.getReg .x12 = 1#64 := by simp only [hd16_reg, hd15_reg, ↓reduceIte]; rfl
                  have hsuff : BitVec.ule 10#64 b1 = true := by
                    simp only [BitVec.ult, decide_eq_false_iff_not] at hinsuff
                    simp only [BitVec.ule, decide_eq_true_eq]; omega
                  have hnoovf : BitVec.ule (balAt b0 b1 b2 b3 a1) (balAt b0 b1 b2 b3 a1 + 10#64) = true := by
                    simp only [BitVec.ult, decide_eq_false_iff_not] at hovf
                    simp only [BitVec.ule, decide_eq_true_eq]; omega
                  have hinv_post : b1 - 10#64 = BitVec.ofNat 64 (popcountNat (t &&& ~~~(1#64 <<< a0.toNat))) * 10#64 :=
                    inv_preserved_cancel t b1 a0.toNat hs_lt64 hbit hinv
                  refine ⟨(27 + 1) + 16, d16,
                    stepN_trans (stepN_trans hrun_m17 (by rw [stepN_cons 0 m17 m18 hm18, stepN_zero])) (by
                      rw [stepN_cons 15 m18 d1 hd1, stepN_cons 14 d1 d2 hd2, stepN_cons 13 d2 d3 hd3,
                          stepN_cons 12 d3 d4 hd4, stepN_cons 11 d4 d5 hd5, stepN_cons 10 d5 d6 hd6,
                          stepN_cons 9 d6 d7 hd7, stepN_cons 8 d7 d8 hd8, stepN_cons 7 d8 d9 hd9,
                          stepN_cons 6 d9 d10 hd10, stepN_cons 5 d10 d11 hd11, stepN_cons 4 d11 d12 hd12,
                          stepN_cons 3 d12 d13 hd13, stepN_cons 2 d13 d14 hd14, stepN_cons 1 d14 d15 hd15,
                          stepN_cons 0 d15 d16 hd16, stepN_zero]),
                    by rw [hd16_pc', hd15_x1]; rfl, ?_, by rw [hd16_x12]; decide, ?_, ?_⟩
                  · rw [hd16_cost, hd15_cost, hd14_cost, hd13_cost, hd12_cost, hd11_cost, hd10_cost, hd9_cost, hd8_cost, hd7_cost, hd6_cost, hd5_cost, hd4_cost, hd3_cost, hd2_cost, hd1_cost, hm18_cost, hm17_cost']
                    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
                  · change composeDomain paymentGatewaySpec (readOutWords d16.mem 5)
                    rw [hmem_fin.1]
                    rcases hb_cases with rfl | rfl | rfl <;> exact composeDomain_five _ _ _ _ _ hinv_post
                  · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] 1#64 a0 a1 a2
                      {{ status := d16.getReg .x10, reply := d16.getReg .x11,
                        postState := readOutWords d16.mem 5, effects := readEffects d16.mem (d16.getReg .x12).toNat }}
                    rw [hd16_x10, hd16_x11, hd16_x12]
                    have h1to : (1#64 : Word).toNat = 1 := rfl
                    rw [h1to, hmem_fin.1, hmem_fin.2]
                    exact compose_cancel_accept_valid t b0 b1 b2 b3 a0 a1 a2 hs_lt64 hbit hb_cases hsuff hnoovf
    · -- === cmd >= 2: unknown command -> reject ===
      have hne1 : (m2.getReg .x12 != m2.getReg .x28) = true := by rw [hm2_x12, hm2_x28]; simp [hcmd1]
      rw [hne1] at hbr65_raw; simp only [↓reduceIte] at hbr65_raw
      obtain ⟨m3, hm3, hm3_pc', hm3_code', hm3_mem', hm3_cost, hm3_reg⟩ := mk_step_pc hbr65_raw
      obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
        hrej m3 (by rw [hm3_code', hm2_code]) (by rw [hm3_pc', hm2_pc]; rfl)
          (by simp [hm3_reg, hm2_reg, hm1_reg, hp10_x1])
          (by rw [hm3_mem', hm2_mem', hm1_mem']; exact hp10_out)
      refine ⟨(10 + 3) + 4, sf,
        stepN_trans (stepN_trans hrun_p10 (by rw [stepN_cons 2 p10 m1 hm1, stepN_cons 1 m1 m2 hm2, stepN_cons 0 m2 m3 hm3, stepN_zero])) hrf,
        hsf_pc, ?_, by rw [hsf_x12]; decide, by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
      · rw [hsf_cost, hm3_cost, hm2_cost, hm1_cost, hp10_cost']
        refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] _ a0 a1 a2 {{ status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }}; rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
        exact compose_unknown_reject_valid [t, b0, b1, b2, b3] cmd a0 a1 a2 hcmd0 hcmd1

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget {PAYMENT_GATEWAY_SPEC_EXACT} candidateCostBound := by
  change WithinBudget (.compose paymentGatewaySpec) candidateCostBound
  refine ⟨by decide, by decide, by decide⟩

theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous {PAYMENT_GATEWAY_SPEC_EXACT} :=
  paymentGateway_non_vacuous_init
"""


_MODULAR_PROOF_BODY_LEAN = r"""
-- Relocatable frames and child artifacts
private def gwSeatsWords : List (BitVec 32) := __SEATS_WORDS_LEAN__
private def gwSeatsBound : WrelaCore.Constitution.CostBound := __SEATS_BOUND_LEAN__
private def gwLedgerWords : List (BitVec 32) := __LEDGER_WORDS_LEAN__
private def gwLedgerBound : WrelaCore.Constitution.CostBound := __LEDGER_BOUND_LEAN__

__SEATS_ALLBASE_LEAN__

__LEDGER_ALLBASE_LEAN__

__MOD_ALLBASE_LEAN__

-- Base-ISA extension-state preservation and entropy-independence lifting for RelocatableContract
private def CodeAllBase (code : Word → Option InstWord) : Prop :=
  ∀ a w, code a = some w → (decode w).isSome = true

private theorem codeAllBase_loadWords (base : Word) (words : List InstWord)
    (h : ∀ w ∈ words, (decode w).isSome = true) :
    CodeAllBase (loadWords base words) := by
  intro a w hfetch
  unfold loadWords at hfetch
  dsimp only at hfetch
  split at hfetch
  · exact h w (List.mem_of_getElem? hfetch)
  · cases hfetch

private theorem codeNoSeed_of_codeAllBase {code : Word → Option InstWord} (h : CodeAllBase code) :
    CodeNoSeed code :=
  fun a w hf => isSeedWord_of_isBaseWord (h a w hf)

private theorem extStateClean_setReg {s : MachineState} (h : ExtStateClean s) (r : Reg) (v : Word) :
    ExtStateClean (s.setReg r v) := by
  unfold MachineState.setReg; split <;> exact h

private theorem extStateClean_setPC {s : MachineState} (h : ExtStateClean s) (p : Word) :
    ExtStateClean (s.setPC p) := h

private theorem extStateClean_setMem {s : MachineState} (h : ExtStateClean s) (m : Word → BitVec 8) :
    ExtStateClean (s.setMem m) := by
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := h
  exact ⟨h1, h2, h3, h4, rfl, rfl, h7⟩

private theorem extStateClean_addCost {s : MachineState} (h : ExtStateClean s) (c : CostVec) :
    ExtStateClean (s.addCost c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, rfl, h7⟩
  unfold MachineState.addCost; dsimp only; rw [h5, h6]; simp

private theorem execInstr_preserves_extStateClean {s s1 : MachineState} {i : Instr}
    (hc : ExtStateClean s) (he : execInstr s i = some s1) :
    ExtStateClean s1 := by
  cases i <;> simp only [execInstr] at he
  all_goals
    first
    | (cases he; first
        | exact extStateClean_setPC (extStateClean_setReg hc _ _) _
        | exact extStateClean_setPC hc _)
    | (repeat (any_goals split at he)
       all_goals (try cases he)
       all_goals (first
         | exact extStateClean_setPC (extStateClean_setReg hc _ _) _
         | exact extStateClean_setPC (extStateClean_setMem hc _) _
         | exact extStateClean_setPC hc _))

private theorem step_preserves_extStateClean {s s' : MachineState}
    (hbase : CodeAllBase s.code) (hc : ExtStateClean s) (hs : step s = some s') :
    ExtStateClean s' := by
  unfold step at hs
  cases hf : s.code s.pc with
  | none => simp [hf] at hs
  | some w =>
    simp only [hf] at hs
    have hbw := hbase s.pc w hf
    cases hd : decode w with
    | none => rw [hd] at hbw; cases hbw
    | some i =>
      simp only [hd] at hs
      cases he : execInstr s i with
      | none => simp [he] at hs
      | some s1 =>
        simp only [he, Option.some.injEq] at hs
        subst hs
        exact extStateClean_addCost (execInstr_preserves_extStateClean hc he) (instrCost i)

private theorem stepN_preserves_extStateClean {n : Nat} {s s' : MachineState}
    (hbase : CodeAllBase s.code) (hc : ExtStateClean s) (hrun : stepN n s = some s') :
    ExtStateClean s' := by
  induction n generalizing s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at hrun
    subst hrun; exact hc
  | succ m ih =>
    unfold stepN at hrun
    cases hs : step s with
    | none => simp [hs] at hrun
    | some s1 =>
      simp only [hs] at hrun
      exact ih (by rw [step_code hs]; exact hbase) (step_preserves_extStateClean hbase hc hs) hrun

private theorem instrReadFootprint_congr {s1 s2 : MachineState} (hr : s1.regs = s2.regs) (i : Instr) :
    instrReadFootprint s2 i = instrReadFootprint s1 i := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [hr]
  cases i <;> simp [instrReadFootprint, hget]

private theorem instrWriteFootprint_congr {s1 s2 : MachineState} (hr : s1.regs = s2.regs) (i : Instr) :
    instrWriteFootprint s2 i = instrWriteFootprint s1 i := by
  have hget : ∀ r, s2.getReg r = s1.getReg r := fun r => by unfold MachineState.getReg; rw [hr]
  cases i <;> simp [instrWriteFootprint, hget]

private theorem stepNConfined_independent_of_entropy
    {codeReg writeReg : Word → Bool} {n : Nat} {v0 v1 : Word → Bool} {s1 s1' s2 : MachineState}
    (hbase : CodeAllBase s1.code)
    (hsame : SameNonEntropyState s1 s2)
    (hconf : StepNConfined codeReg writeReg n v0 s1 v1 s1') :
    ∃ s2', StepNConfined codeReg writeReg n v0 s2 v1 s2' ∧ SameNonEntropyState s1' s2' := by
  induction hconf generalizing s2 with
  | zero _ _ => exact ⟨s2, StepNConfined.zero _ s2, hsame⟩
  | @step m valid valid' sa sb sc w i hcode hfetch hdec hread hwrite hstep hrest ih =>
    obtain ⟨tb, hstep2, htsame⟩ :=
      step_independent_of_entropy (codeNoSeed_of_codeAllBase hbase) hsame hstep
    have hbaseB : CodeAllBase sb.code := by rw [step_code hstep]; exact hbase
    obtain ⟨sc2, hrest2, hfin⟩ := ih hbaseB htsame
    have hrf := instrReadFootprint_congr hsame.1 i
    have hwf := instrWriteFootprint_congr hsame.1 i
    have hwb : (fun a => valid a || instrWritesByte s2 i a) =
        (fun a => valid a || instrWritesByte sa i a) := by
      funext a; unfold instrWritesByte; rw [hwf]
    refine ⟨sc2, StepNConfined.step
      (by rw [← hsame.2.2.2.1]; exact hcode)
      (by rw [← hsame.2.2.1, ← hsame.2.2.2.1]; exact hfetch)
      hdec
      (by unfold instrReadIn; rw [hrf]; exact hread)
      (by unfold instrWriteIn; rw [hwf]; exact hwrite)
      hstep2
      (by rw [hwb]; exact hrest2), hfin⟩
  | @stepExt _ _ _ sa _ _ w _ _ hfetch hbaseW _ _ _ _ _ _ =>
    have hbw := hbase sa.pc w hfetch
    rw [hbaseW] at hbw
    cases hbw

private theorem relocatableContract_of_allBase
    {frame : RelocatableFrame} {d : MachineSpecDef} {words : List InstWord}
    {bound : CostBound} {writeRegion : Word → Bool}
    (hvalid : bound.valid)
    (hlen : words.length ≤ frame.maxCodeWords)
    (hstLen : machineStateLen d ≤ frame.maxArrayLen)
    (hallBase : ∀ w ∈ words, (decode w).isSome = true)
    (hdef : ∀ (st : List Word) (cmd a0 a1 a2 : Word),
      machineDomain d st →
      let s0 := initMachineStateAtFrame frame words st cmd a0 a1 a2
      let inReg := inAddrRange frame.inBase (8 * st.length)
      let codeReg := inAddrRange frame.codeBase (4 * words.length)
      ∃ steps validFin s',
        StepNConfined codeReg writeRegion steps inReg s0 validFin s' ∧
        s'.pc = frame.haltAddr ∧
        s'.cost.le (bound.eval (machineStateLen d)) ∧
        (s'.getReg .x12).toNat ≤ d.maxEffects ∧
        (∀ k : Nat, k < 8 * machineStateLen d → validFin (frame.outBase + BitVec.ofNat 64 k) = true) ∧
        (∀ k : Nat, k < 32 * (s'.getReg .x12).toNat → validFin (frame.effectBase + BitVec.ofNat 64 k) = true) ∧
        machineDomain d (readOutWordsAt frame.outBase s'.mem (machineStateLen d)) ∧
        denoteMachineValid d st cmd a0 a1 a2
          { status    := s'.getReg .x10
            reply     := s'.getReg .x11
            postState := readOutWordsAt frame.outBase s'.mem (machineStateLen d)
            effects   := readEffectsAt frame.effectBase s'.mem (s'.getReg .x12).toNat }) :
    RelocatableContract frame d words bound writeRegion := by
  refine ⟨hvalid, hlen, hstLen, fun st cmd a0 a1 a2 entropyTape seedOpstTape hdom => ?_⟩
  obtain ⟨steps, validFin, s', hconf, hpc, hcost, heff, hvalOut, hvalEff, hpostDom, hsem⟩ :=
    hdef st cmd a0 a1 a2 hdom
  have hbase : CodeAllBase (initMachineStateAtFrame frame words st cmd a0 a1 a2).code :=
    codeAllBase_loadWords frame.codeBase words hallBase
  have hsame : SameNonEntropyState
      (initMachineStateAtFrame frame words st cmd a0 a1 a2)
      (initMachineStateAtFrame frame words st cmd a0 a1 a2 entropyTape seedOpstTape) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s2', hconf2, hfin⟩ := stepNConfined_independent_of_entropy hbase hsame hconf
  have hreg : ∀ r, s2'.getReg r = s'.getReg r := fun r => by unfold MachineState.getReg; rw [← hfin.1]
  refine ⟨steps, validFin, s2', hconf2, hfin.2.2.2.1.symm.trans hpc,
    by rw [← hfin.2.2.2.2.1]; exact hcost,
    by rw [hreg]; exact heff, hvalOut, by rw [hreg]; exact hvalEff,
    by rw [← hfin.2.1]; exact hpostDom, ?_⟩
  rw [hreg .x10, hreg .x11, hreg .x12, ← hfin.2.1]
  exact hsem

private def seatsFrame : RelocatableFrame :=
  { codeBase    := CODE_BASE + 424#64
    inBase      := 0x40008000#64
    outBase     := 0x40008100#64
    effectBase  := 0x40008200#64
    scratchBase := 0x40008800#64
    haltAddr    := CODE_BASE + 56#64
    spInit      := 0x40008ff0#64 }

private def ledgerFrame : RelocatableFrame :=
  { codeBase    := CODE_BASE + 696#64
    inBase      := 0x40009000#64
    outBase     := 0x40009100#64
    effectBase  := 0x40009200#64
    scratchBase := 0x40009800#64
    haltAddr    := CODE_BASE + 236#64
    spInit      := 0x40009ff0#64 }

private def seatsWriteRegion : Word → Bool := inAddrRange 0x40008100#64 0x300
private def ledgerWriteRegion : Word → Bool := inAddrRange 0x40009100#64 0x300

-- Confined single-step helpers
private theorem range8_any_true (addr : Word) (k : Nat) (hk : k < 8) :
    (List.range 8).any (fun j => (addr + BitVec.ofNat 64 k) == addr + BitVec.ofNat 64 j) = true := by
  rw [List.any_eq_true]
  exact ⟨k, List.mem_range.mpr hk, beq_self_eq_true _⟩

private theorem inAddrRange_dword (base : Word) (len : Nat) (addr : Word)
    (hlo : base.toNat ≤ addr.toNat) (hhi : addr.toNat + 8 ≤ base.toNat + len)
    (hnoovf : addr.toNat + 8 < 2 ^ 64) :
    ∀ k : Nat, k < 8 → inAddrRange base len (addr + BitVec.ofNat 64 k) = true := by
  intro k hk
  simp only [inAddrRange, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : addr.toNat + k < 2 ^ 64)]
  omega

private theorem valid_dword_shift (valid : Word → Bool) (base : Word) (off : Nat)
    (h : ∀ k : Nat, k < 8 → valid (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = true) :
    ∀ k : Nat, off ≤ k → k < off + 8 → valid (base + BitVec.ofNat 64 k) = true := by
  intro k hlo hhi
  have hk : k - off < 8 := by omega
  have h1 := h (k - off) hk
  have heq : base + BitVec.ofNat 64 off + BitVec.ofNat 64 (k - off) = base + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hsum : off + (k - off) = k := by omega
    rw [← Nat.add_mod, hsum]
  rw [heq] at h1
  exact h1

private theorem valid_four_dwords (valid : Word → Bool) (base : Word)
    (h0 : ∀ k : Nat, k < 8 → valid (base + BitVec.ofNat 64 k) = true)
    (h1 : ∀ k : Nat, k < 8 → valid (base + 8#64 + BitVec.ofNat 64 k) = true)
    (h2 : ∀ k : Nat, k < 8 → valid (base + 16#64 + BitVec.ofNat 64 k) = true)
    (h3 : ∀ k : Nat, k < 8 → valid (base + 24#64 + BitVec.ofNat 64 k) = true) :
    ∀ k : Nat, k < 32 → valid (base + BitVec.ofNat 64 k) = true := by
  intro k hk
  by_cases hlt8 : k < 8
  · exact h0 k hlt8
  · by_cases hlt16 : k < 16
    · exact valid_dword_shift valid base 8 h1 k (by omega) hlt16
    · by_cases hlt24 : k < 24
      · exact valid_dword_shift valid base 16 h2 k (by omega) hlt24
      · exact valid_dword_shift valid base 24 h3 k (by omega) hk

private theorem mk_cstep_reg
    (codeReg writeReg valid : Word → Bool) (i : Instr) {s : MachineState}
    {rd : Reg} {v pc' : Word} {c : CostVec}
    (hfetch : s.code s.pc = some (encode i))
    (hcode : codeReg s.pc = true)
    (hv : i.validEncoding)
    (hnoR : instrReadFootprint s i = none)
    (hnoW : instrWriteFootprint s i = none)
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', StepNConfined codeReg writeReg 1 valid s valid s' ∧
      s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs', hpc', hcode', hmem', hcost', hreg'⟩ := mk_step_reg hrd hstep
  have hnorm : (fun a => valid a || instrWritesByte s i a) = valid := by
    funext a; unfold instrWritesByte; rw [hnoW]; simp
  refine ⟨s', StepNConfined.step hcode hfetch (decode_encode i hv)
    (by unfold instrReadIn; rw [hnoR]; trivial)
    (by unfold instrWriteIn; rw [hnoW]; trivial)
    hs' (by rw [hnorm]; exact StepNConfined.zero valid s'),
    hpc', hcode', hmem', hcost', hreg'⟩

private theorem mk_cstep_pc
    (codeReg writeReg valid : Word → Bool) (i : Instr) {s : MachineState}
    {pc' : Word} {c : CostVec}
    (hfetch : s.code s.pc = some (encode i))
    (hcode : codeReg s.pc = true)
    (hv : i.validEncoding)
    (hnoR : instrReadFootprint s i = none)
    (hnoW : instrWriteFootprint s i = none)
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', StepNConfined codeReg writeReg 1 valid s valid s' ∧
      s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) := by
  obtain ⟨s', hs', hpc', hcode', hmem', hcost', hreg'⟩ := mk_step_pc hstep
  have hnorm : (fun a => valid a || instrWritesByte s i a) = valid := by
    funext a; unfold instrWritesByte; rw [hnoW]; simp
  refine ⟨s', StepNConfined.step hcode hfetch (decode_encode i hv)
    (by unfold instrReadIn; rw [hnoR]; trivial)
    (by unfold instrWriteIn; rw [hnoW]; trivial)
    hs' (by rw [hnorm]; exact StepNConfined.zero valid s'),
    hpc', hcode', hmem', hcost', hreg'⟩

private theorem mk_cstep_LD
    (codeReg writeReg valid : Word → Bool) {s : MachineState}
    {rd rs1 : Reg} {imm : BitVec 12} {v pc' : Word} {c : CostVec}
    (hfetch : s.code s.pc = some (encode (.LD rd rs1 imm)))
    (hcode : codeReg s.pc = true)
    (hread : ∀ k : Nat, k < 8 → valid (s.getReg rs1 + BitVec.signExtend 64 imm + BitVec.ofNat 64 k) = true)
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', StepNConfined codeReg writeReg 1 valid s valid s' ∧
      s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) := by
  obtain ⟨s', hs', hpc', hcode', hmem', hcost', hreg'⟩ := mk_step_reg hrd hstep
  have hnorm : (fun a => valid a || instrWritesByte s (.LD rd rs1 imm) a) = valid := by
    funext a; simp [instrWritesByte, instrWriteFootprint]
  refine ⟨s', StepNConfined.step hcode hfetch (decode_encode _ trivial)
    hread trivial hs' (by rw [hnorm]; exact StepNConfined.zero valid s'),
    hpc', hcode', hmem', hcost', hreg'⟩

private theorem mk_cstep_SD
    (codeReg writeReg valid : Word → Bool) {s : MachineState}
    {rs1 rs2 : Reg} {imm : BitVec 12} {addr : Word}
    {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hfetch : s.code s.pc = some (encode (.SD rs1 rs2 imm)))
    (hcode : codeReg s.pc = true)
    (haddr : s.getReg rs1 + BitVec.signExtend 64 imm = addr)
    (hwrite : ∀ k : Nat, k < 8 → writeReg (addr + BitVec.ofNat 64 k) = true)
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s' v', StepNConfined codeReg writeReg 1 valid s v' s' ∧
      s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ a, valid a = true → v' a = true) ∧
      (∀ k : Nat, k < 8 → v' (addr + BitVec.ofNat 64 k) = true) := by
  obtain ⟨s', hs', hpc', hcode', hmem', hcost', hreg'⟩ := mk_step_mem hstep
  refine ⟨s', fun a => valid a || instrWritesByte s (.SD rs1 rs2 imm) a,
    StepNConfined.step hcode hfetch (decode_encode _ trivial) trivial
      (by unfold instrWriteIn instrWriteFootprint; dsimp only; rw [haddr]; exact hwrite)
      hs' (StepNConfined.zero _ _),
    hpc', hcode', hmem', hcost', hreg',
    fun a ha => by simp [ha],
    fun k hk => ?_⟩
  simp only [Bool.or_eq_true, instrWritesByte, instrWriteFootprint, haddr]
  right
  exact range8_any_true addr k hk

-- Clean instruction-specialized confined step wrappers
private theorem cstep_ADDI (cr wr v : Word → Bool) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (encode (.ADDI rd rs1 imm))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 + BitVec.signExtend 64 imm else s.getReg r) :=
  mk_cstep_reg cr wr v (.ADDI rd rs1 imm) hf hc trivial rfl rfl hrd (step_ADDI s rd rs1 imm hf)

private theorem cstep_XORI (cr wr v : Word → Bool) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (encode (.XORI rd rs1 imm))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 ^^^ BitVec.signExtend 64 imm else s.getReg r) :=
  mk_cstep_reg cr wr v (.XORI rd rs1 imm) hf hc trivial rfl rfl hrd (step_XORI s rd rs1 imm hf)

private theorem cstep_ANDI (cr wr v : Word → Bool) (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (encode (.ANDI rd rs1 imm))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 &&& BitVec.signExtend 64 imm else s.getReg r) :=
  mk_cstep_reg cr wr v (.ANDI rd rs1 imm) hf hc trivial rfl rfl hrd (step_ANDI s rd rs1 imm hf)

private theorem cstep_SLLI (cr wr v : Word → Bool) (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6)
    (hf : s.code s.pc = some (encode (.SLLI rd rs1 sh))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 <<< sh.toNat else s.getReg r) :=
  mk_cstep_reg cr wr v (.SLLI rd rs1 sh) hf hc trivial rfl rfl hrd (step_SLLI s rd rs1 sh hf)

private theorem cstep_SRLI (cr wr v : Word → Bool) (s : MachineState) (rd rs1 : Reg) (sh : BitVec 6)
    (hf : s.code s.pc = some (encode (.SRLI rd rs1 sh))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then BitVec.ushiftRight (s.getReg rs1) sh.toNat else s.getReg r) :=
  mk_cstep_reg cr wr v (.SRLI rd rs1 sh) hf hc trivial rfl rfl hrd (step_SRLI s rd rs1 sh hf)

private theorem cstep_ADD (cr wr v : Word → Bool) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (encode (.ADD rd rs1 rs2))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 + s.getReg rs2 else s.getReg r) :=
  mk_cstep_reg cr wr v (.ADD rd rs1 rs2) hf hc trivial rfl rfl hrd (step_ADD s rd rs1 rs2 hf)

private theorem cstep_SUB (cr wr v : Word → Bool) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (encode (.SUB rd rs1 rs2))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 - s.getReg rs2 else s.getReg r) :=
  mk_cstep_reg cr wr v (.SUB rd rs1 rs2) hf hc trivial rfl rfl hrd (step_SUB s rd rs1 rs2 hf)

private theorem cstep_SLL (cr wr v : Word → Bool) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (encode (.SLL rd rs1 rs2))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 <<< ((s.getReg rs2).toNat % 64) else s.getReg r) :=
  mk_cstep_reg cr wr v (.SLL rd rs1 rs2) hf hc trivial rfl rfl hrd (step_SLL s rd rs1 rs2 hf)

private theorem cstep_SRL (cr wr v : Word → Bool) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (encode (.SRL rd rs1 rs2))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then BitVec.ushiftRight (s.getReg rs1) ((s.getReg rs2).toNat % 64) else s.getReg r) :=
  mk_cstep_reg cr wr v (.SRL rd rs1 rs2) hf hc trivial rfl rfl hrd (step_SRL s rd rs1 rs2 hf)

private theorem cstep_OR (cr wr v : Word → Bool) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (encode (.OR rd rs1 rs2))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 ||| s.getReg rs2 else s.getReg r) :=
  mk_cstep_reg cr wr v (.OR rd rs1 rs2) hf hc trivial rfl rfl hrd (step_OR s rd rs1 rs2 hf)

private theorem cstep_AND (cr wr v : Word → Bool) (s : MachineState) (rd rs1 rs2 : Reg)
    (hf : s.code s.pc = some (encode (.AND rd rs1 rs2))) (hc : cr s.pc = true) (hrd : rd ≠ .x0) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧ s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { alu := 1 } ∧
      (∀ r, s'.getReg r = if r = rd then s.getReg rs1 &&& s.getReg rs2 else s.getReg r) :=
  mk_cstep_reg cr wr v (.AND rd rs1 rs2) hf hc trivial rfl rfl hrd (step_AND s rd rs1 rs2 hf)

private theorem cstep_JALR_x0 (cr wr v : Word → Bool) (s : MachineState) (rs1 : Reg) (imm : BitVec 12)
    (hf : s.code s.pc = some (encode (.JALR .x0 rs1 imm))) (hc : cr s.pc = true)
    (halign : isAlignedPC ((s.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64) = true) :
    ∃ s', StepNConfined cr wr 1 v s v s' ∧
      s'.pc = (s.getReg rs1 + BitVec.signExtend 64 imm) &&& 0xfffffffffffffffe#64 ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + { branch := 1 } ∧ (∀ r, s'.getReg r = s.getReg r) :=
  mk_cstep_pc cr wr v (.JALR .x0 rs1 imm) hf hc trivial rfl rfl
    (by have h := step_JALR s .x0 rs1 imm hf halign; simp only [MachineState.setReg_x0] at h; exact h)

private theorem fetch_at_base (base : Word) (ws : List InstWord) (k : Nat) (w : InstWord) (i : Instr)
    (hk : ws[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords base ws (base + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at base ws k hbound, hk, hw]

private theorem rd_wd_step (m : Word → BitVec 8) (a b v : Word)
    (h : a.toNat + 8 ≤ 2 ^ 64 ∧ b.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)) :
    readDword (writeDword m a v) b = readDword m b :=
  readDword_writeDword_disjoint m a b v h.1 h.2.1 h.2.2

private theorem seats_eff_mem_read (m : Word → BitVec 8) (t' tag buyer amt : Word) :
    let m1 := writeDword m (0x40008100#64 + BitVec.signExtend 64 0#12) t'
    let m2 := writeDword m1 (0x40008200#64 + BitVec.signExtend 64 0#12) tag
    let m3 := writeDword m2 (0x40008200#64 + BitVec.signExtend 64 8#12) buyer
    let m4 := writeDword m3 (0x40008200#64 + BitVec.signExtend 64 16#12) amt
    let m5 := writeDword m4 (0x40008200#64 + BitVec.signExtend 64 24#12) 0#64
    readOutWordsAt 0x40008100#64 m5 1 = [t'] ∧
    readEffectsAt 0x40008200#64 m5 1 = [{ tag := tag, arg0 := buyer, arg1 := amt, arg2 := 0#64 }] := by
  dsimp only
  have ho0 : 0x40008100#64 + BitVec.signExtend 64 0#12 = 0x40008100#64 := rfl
  have he0 : 0x40008200#64 + BitVec.signExtend 64 0#12 = 0x40008200#64 := rfl
  have he8 : 0x40008200#64 + BitVec.signExtend 64 8#12 = 0x40008208#64 := rfl
  have he16 : 0x40008200#64 + BitVec.signExtend 64 16#12 = 0x40008210#64 := rfl
  have he24 : 0x40008200#64 + BitVec.signExtend 64 24#12 = 0x40008218#64 := rfl
  rw [ho0, he0, he8, he16, he24]
  constructor
  · change [readDword _ 0x40008100#64] = [t']
    congr 1
    rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        readDword_writeDword_same]
  · change [({ tag := readDword _ 0x40008200#64, arg0 := readDword _ 0x40008208#64,
               arg1 := readDword _ 0x40008210#64, arg2 := readDword _ 0x40008218#64 } : EffectRecord)] = _
    simp only [List.cons.injEq, EffectRecord.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _

private theorem gw_seats_contract :
    WrelaCore.Constitution.RelocatableContract seatsFrame gwSeatsSpec gwSeatsWords gwSeatsBound seatsWriteRegion := by
  refine relocatableContract_of_allBase (by decide) (by decide) (by decide) gwSeatsWords_allBase fun st cmd a0 a1 a2 hdom => ?_
  have hlen1 : st.length = 1 := hdom.1
  match st with
  | [] | _ :: _ :: _ => simp at hlen1
  | [t] =>
    dsimp only
    let codeReg := inAddrRange seatsFrame.codeBase (4 * gwSeatsWords.length)
    let inReg := inAddrRange seatsFrame.inBase 8
    let s0 := initMachineStateAtFrame seatsFrame gwSeatsWords [t] cmd a0 a1 a2
    have hcode0  := fetch_at_base seatsFrame.codeBase gwSeatsWords 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
    have hcode1  := fetch_at_base seatsFrame.codeBase gwSeatsWords 1  _ (.BNE  .x12 .x0  160#13) rfl rfl (by decide)
    have hcode2  := fetch_at_base seatsFrame.codeBase gwSeatsWords 2  _ (.XORI .x6  .x5  0xfff#12) rfl rfl (by decide)
    have hcode3  := fetch_at_base seatsFrame.codeBase gwSeatsWords 3  _ (.BEQ  .x6  .x0  240#13) rfl rfl (by decide)
    have hcode4  := fetch_at_base seatsFrame.codeBase gwSeatsWords 4  _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
    have hcode5  := fetch_at_base seatsFrame.codeBase gwSeatsWords 5  _ (.SLLI .x28 .x6  32#6) rfl rfl (by decide)
    have hcode6  := fetch_at_base seatsFrame.codeBase gwSeatsWords 6  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
    have hcode7  := fetch_at_base seatsFrame.codeBase gwSeatsWords 7  _ (.SRLI .x6  .x6  32#6) rfl rfl (by decide)
    have hcode8  := fetch_at_base seatsFrame.codeBase gwSeatsWords 8  _ (.ADDI .x11 .x11 32#12) rfl rfl (by decide)
    have hcode9  := fetch_at_base seatsFrame.codeBase gwSeatsWords 9  _ (.SLLI .x28 .x6  48#6) rfl rfl (by decide)
    have hcode10 := fetch_at_base seatsFrame.codeBase gwSeatsWords 10 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
    have hcode11 := fetch_at_base seatsFrame.codeBase gwSeatsWords 11 _ (.SRLI .x6  .x6  16#6) rfl rfl (by decide)
    have hcode12 := fetch_at_base seatsFrame.codeBase gwSeatsWords 12 _ (.ADDI .x11 .x11 16#12) rfl rfl (by decide)
    have hcode13 := fetch_at_base seatsFrame.codeBase gwSeatsWords 13 _ (.SLLI .x28 .x6  56#6) rfl rfl (by decide)
    have hcode14 := fetch_at_base seatsFrame.codeBase gwSeatsWords 14 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
    have hcode15 := fetch_at_base seatsFrame.codeBase gwSeatsWords 15 _ (.SRLI .x6  .x6  8#6) rfl rfl (by decide)
    have hcode16 := fetch_at_base seatsFrame.codeBase gwSeatsWords 16 _ (.ADDI .x11 .x11 8#12) rfl rfl (by decide)
    have hcode17 := fetch_at_base seatsFrame.codeBase gwSeatsWords 17 _ (.SLLI .x28 .x6  60#6) rfl rfl (by decide)
    have hcode18 := fetch_at_base seatsFrame.codeBase gwSeatsWords 18 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
    have hcode19 := fetch_at_base seatsFrame.codeBase gwSeatsWords 19 _ (.SRLI .x6  .x6  4#6) rfl rfl (by decide)
    have hcode20 := fetch_at_base seatsFrame.codeBase gwSeatsWords 20 _ (.ADDI .x11 .x11 4#12) rfl rfl (by decide)
    have hcode21 := fetch_at_base seatsFrame.codeBase gwSeatsWords 21 _ (.SLLI .x28 .x6  62#6) rfl rfl (by decide)
    have hcode22 := fetch_at_base seatsFrame.codeBase gwSeatsWords 22 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
    have hcode23 := fetch_at_base seatsFrame.codeBase gwSeatsWords 23 _ (.SRLI .x6  .x6  2#6) rfl rfl (by decide)
    have hcode24 := fetch_at_base seatsFrame.codeBase gwSeatsWords 24 _ (.ADDI .x11 .x11 2#12) rfl rfl (by decide)
    have hcode25 := fetch_at_base seatsFrame.codeBase gwSeatsWords 25 _ (.SLLI .x28 .x6  63#6) rfl rfl (by decide)
    have hcode26 := fetch_at_base seatsFrame.codeBase gwSeatsWords 26 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
    have hcode27 := fetch_at_base seatsFrame.codeBase gwSeatsWords 27 _ (.SRLI .x6  .x6  1#6) rfl rfl (by decide)
    have hcode28 := fetch_at_base seatsFrame.codeBase gwSeatsWords 28 _ (.ADDI .x11 .x11 1#12) rfl rfl (by decide)
    have hcode29 := fetch_at_base seatsFrame.codeBase gwSeatsWords 29 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
    have hcode30 := fetch_at_base seatsFrame.codeBase gwSeatsWords 30 _ (.SLL  .x28 .x28 .x11) rfl rfl (by decide)
    have hcode31 := fetch_at_base seatsFrame.codeBase gwSeatsWords 31 _ (.OR   .x5  .x5  .x28) rfl rfl (by decide)
    have hcode32 := fetch_at_base seatsFrame.codeBase gwSeatsWords 32 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
    have hcode33 := fetch_at_base seatsFrame.codeBase gwSeatsWords 33 _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
    have hcode34 := fetch_at_base seatsFrame.codeBase gwSeatsWords 34 _ (.SD   .x17 .x13 8#12) rfl rfl (by decide)
    have hcode35 := fetch_at_base seatsFrame.codeBase gwSeatsWords 35 _ (.ADDI .x7  .x0  10#12) rfl rfl (by decide)
    have hcode36 := fetch_at_base seatsFrame.codeBase gwSeatsWords 36 _ (.SD   .x17 .x7  16#12) rfl rfl (by decide)
    have hcode37 := fetch_at_base seatsFrame.codeBase gwSeatsWords 37 _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
    have hcode38 := fetch_at_base seatsFrame.codeBase gwSeatsWords 38 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
    have hcode39 := fetch_at_base seatsFrame.codeBase gwSeatsWords 39 _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
    have hcode40 := fetch_at_base seatsFrame.codeBase gwSeatsWords 40 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
    have hcode41 := fetch_at_base seatsFrame.codeBase gwSeatsWords 41 _ (.ADDI .x7  .x0  1#12) rfl rfl (by decide)
    have hcode42 := fetch_at_base seatsFrame.codeBase gwSeatsWords 42 _ (.BNE  .x12 .x7  84#13) rfl rfl (by decide)
    have hcode43 := fetch_at_base seatsFrame.codeBase gwSeatsWords 43 _ (.ADDI .x7  .x0  64#12) rfl rfl (by decide)
    have hcode44 := fetch_at_base seatsFrame.codeBase gwSeatsWords 44 _ (.BGEU .x13 .x7  76#13) rfl rfl (by decide)
    have hcode45 := fetch_at_base seatsFrame.codeBase gwSeatsWords 45 _ (.SRL  .x28 .x5  .x13) rfl rfl (by decide)
    have hcode46 := fetch_at_base seatsFrame.codeBase gwSeatsWords 46 _ (.ANDI .x28 .x28 1#12) rfl rfl (by decide)
    have hcode47 := fetch_at_base seatsFrame.codeBase gwSeatsWords 47 _ (.BEQ  .x28 .x0  64#13) rfl rfl (by decide)
    have hcode48 := fetch_at_base seatsFrame.codeBase gwSeatsWords 48 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
    have hcode49 := fetch_at_base seatsFrame.codeBase gwSeatsWords 49 _ (.SLL  .x28 .x28 .x13) rfl rfl (by decide)
    have hcode50 := fetch_at_base seatsFrame.codeBase gwSeatsWords 50 _ (.XORI .x28 .x28 0xfff#12) rfl rfl (by decide)
    have hcode51 := fetch_at_base seatsFrame.codeBase gwSeatsWords 51 _ (.AND  .x5  .x5  .x28) rfl rfl (by decide)
    have hcode52 := fetch_at_base seatsFrame.codeBase gwSeatsWords 52 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
    have hcode53 := fetch_at_base seatsFrame.codeBase gwSeatsWords 53 _ (.ADDI .x7  .x0  1#12) rfl rfl (by decide)
    have hcode54 := fetch_at_base seatsFrame.codeBase gwSeatsWords 54 _ (.SD   .x17 .x7  0#12) rfl rfl (by decide)
    have hcode55 := fetch_at_base seatsFrame.codeBase gwSeatsWords 55 _ (.SD   .x17 .x14 8#12) rfl rfl (by decide)
    have hcode56 := fetch_at_base seatsFrame.codeBase gwSeatsWords 56 _ (.ADDI .x7  .x0  10#12) rfl rfl (by decide)
    have hcode57 := fetch_at_base seatsFrame.codeBase gwSeatsWords 57 _ (.SD   .x17 .x7  16#12) rfl rfl (by decide)
    have hcode58 := fetch_at_base seatsFrame.codeBase gwSeatsWords 58 _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
    have hcode59 := fetch_at_base seatsFrame.codeBase gwSeatsWords 59 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
    have hcode60 := fetch_at_base seatsFrame.codeBase gwSeatsWords 60 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
    have hcode61 := fetch_at_base seatsFrame.codeBase gwSeatsWords 61 _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
    have hcode62 := fetch_at_base seatsFrame.codeBase gwSeatsWords 62 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
    have hcode63 := fetch_at_base seatsFrame.codeBase gwSeatsWords 63 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
    have hcode64 := fetch_at_base seatsFrame.codeBase gwSeatsWords 64 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
    have hcode65 := fetch_at_base seatsFrame.codeBase gwSeatsWords 65 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
    have hcode66 := fetch_at_base seatsFrame.codeBase gwSeatsWords 66 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
    have hcode67 := fetch_at_base seatsFrame.codeBase gwSeatsWords 67 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)

    -- Confined reject helper (words 63..67, pc = seatsFrame.codeBase + 252#64)
    have hrej : ∀ (s : MachineState) (v : Word → Bool),
        s.code = loadWords seatsFrame.codeBase gwSeatsWords →
        s.pc = seatsFrame.codeBase + 252#64 →
        s.getReg .x1 = seatsFrame.haltAddr →
        s.getReg .x5 = t →
        s.getReg .x16 = seatsFrame.outBase →
        ∃ v' s', StepNConfined codeReg seatsWriteRegion 5 v s v' s' ∧
          s'.pc = seatsFrame.haltAddr ∧
          s'.getReg .x10 = 1#64 ∧
          s'.getReg .x11 = 0#64 ∧
          s'.getReg .x12 = 0#64 ∧
          (∀ k : Nat, k < 8 → v' (seatsFrame.outBase + BitVec.ofNat 64 k) = true) ∧
          readOutWordsAt seatsFrame.outBase s'.mem 1 = [t] ∧
          s'.cost = s.cost + { alu := 3, mem := 1, branch := 1, mulDiv := 0 } := by
      intro s v hsc hpc hx1 hx5 hx16
      have haddr63 : s.getReg .x16 + BitVec.signExtend 64 0#12 = seatsFrame.outBase := by rw [hx16]; rfl
      obtain ⟨r1, v1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg, _, hv1_out⟩ :=
        mk_cstep_SD codeReg seatsWriteRegion v (by rw [hsc, hpc]; exact hcode63) (by rw [hpc]; decide) haddr63
          (inAddrRange_dword 0x40008100#64 0x300 seatsFrame.outBase (by decide) (by decide) (by decide))
          (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hcode63) (by rw [hx16]; decide))
      have hr1_pc : r1.pc = seatsFrame.codeBase + 256#64 := by rw [hr1_pc', hpc]; rfl
      obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
        cstep_ADDI codeReg seatsWriteRegion v1 r1 .x10 .x0 1#12 (by rw [hr1_code', hsc, hr1_pc]; exact hcode64) (by rw [hr1_pc]; decide) (by decide)
      have hr2_pc : r2.pc = seatsFrame.codeBase + 260#64 := by rw [hr2_pc', hr1_pc]; rfl
      obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
        cstep_ADDI codeReg seatsWriteRegion v1 r2 .x11 .x0 0#12 (by rw [hr2_code', hr1_code', hsc, hr2_pc]; exact hcode65) (by rw [hr2_pc]; decide) (by decide)
      have hr3_pc : r3.pc = seatsFrame.codeBase + 264#64 := by rw [hr3_pc', hr2_pc]; rfl
      obtain ⟨r4, hr4, hr4_pc', hr4_code', hr4_mem', hr4_cost, hr4_reg⟩ :=
        cstep_ADDI codeReg seatsWriteRegion v1 r3 .x12 .x0 0#12 (by rw [hr3_code', hr2_code', hr1_code', hsc, hr3_pc]; exact hcode66) (by rw [hr3_pc]; decide) (by decide)
      have hr4_pc : r4.pc = seatsFrame.codeBase + 268#64 := by rw [hr4_pc', hr3_pc]; rfl
      have hr4_x1 : r4.getReg .x1 = seatsFrame.haltAddr := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hx1]
      obtain ⟨r5, hr5, hr5_pc', _, hr5_mem', hr5_cost, hr5_reg⟩ :=
        cstep_JALR_x0 codeReg seatsWriteRegion v1 r4 .x1 0#12 (by rw [hr4_code', hr3_code', hr2_code', hr1_code', hsc, hr4_pc]; exact hcode67) (by rw [hr4_pc]; decide) (by rw [hr4_x1]; rfl)
      refine ⟨v1, r5,
        stepNConfined_trans hr1 (stepNConfined_trans hr2 (stepNConfined_trans hr3 (stepNConfined_trans hr4 hr5))),
        by rw [hr5_pc', hr4_x1]; rfl,
        by simp only [hr5_reg, hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr5_reg, hr4_reg, hr3_reg, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr5_reg, hr4_reg, ↓reduceIte]; rfl,
        hv1_out, ?_, ?_⟩
      · rw [hr5_mem', hr4_mem', hr3_mem', hr2_mem', hr1_mem', haddr63, hx5]
        change [readDword (writeDword s.mem seatsFrame.outBase t) seatsFrame.outBase] = [t]
        rw [readDword_writeDword_same]
      · rw [hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl

    -- Confined 6-stage binary-search ctz stage helper (x6 = inv >>> pos, x11 = pos)
    have hctz_stage : ∀ (base_pc : Word) (k : Nat) (sh_hi sh_lo : BitVec 6) (imm_k : BitVec 12)
        (hk1 : 1 ≤ k) (hk64 : k < 64)
        (hhi : sh_hi.toNat = 64 - k) (hlo : sh_lo.toNat = k)
        (himm : (BitVec.signExtend 64 imm_k).toNat = k)
        (hc0_in : codeReg base_pc = true)
        (hc1_in : codeReg (base_pc + 4#64) = true)
        (hc2_in : codeReg (base_pc + 4#64 + 4#64) = true)
        (hc3_in : codeReg (base_pc + 4#64 + 4#64 + 4#64) = true)
        (halign : isAlignedPC (base_pc + 4#64 + BitVec.signExtend 64 12#13) = true)
        (hskip_pc : base_pc + 4#64 + BitVec.signExtend 64 12#13 = base_pc + 16#64)
        (hfall_pc : base_pc + 4#64 + 4#64 + 4#64 + 4#64 = base_pc + 16#64)
        (s : MachineState) (pos : Nat) (inv : Word),
        s.code = loadWords seatsFrame.codeBase gwSeatsWords →
        s.code base_pc = some (encode (.SLLI .x28 .x6 sh_hi)) →
        s.code (base_pc + 4#64) = some (encode (.BNE .x28 .x0 12#13)) →
        s.code (base_pc + 4#64 + 4#64) = some (encode (.SRLI .x6 .x6 sh_lo)) →
        s.code (base_pc + 4#64 + 4#64 + 4#64) = some (encode (.ADDI .x11 .x11 imm_k)) →
        s.pc = base_pc →
        s.getReg .x1 = seatsFrame.haltAddr →
        s.getReg .x5 = t →
        s.getReg .x13 = a0 →
        s.getReg .x16 = seatsFrame.outBase →
        s.getReg .x17 = seatsFrame.effectBase →
        pos + 2 * k ≤ 64 →
        s.getReg .x6 = inv >>> pos →
        s.getReg .x11 = BitVec.ofNat 64 pos →
        (∃ j : Nat, j < 2 * k ∧ inv.getLsbD (pos + j) = true) →
        (∀ j : Nat, j < pos → inv.getLsbD j = false) →
        ∃ st_n s' pos', StepNConfined codeReg seatsWriteRegion st_n inReg s inReg s' ∧
          s'.pc = base_pc + 16#64 ∧
          s'.code = loadWords seatsFrame.codeBase gwSeatsWords ∧
          s'.getReg .x1 = seatsFrame.haltAddr ∧
          s'.getReg .x5 = t ∧
          s'.getReg .x13 = a0 ∧
          s'.getReg .x16 = seatsFrame.outBase ∧
          s'.getReg .x17 = seatsFrame.effectBase ∧
          pos' + k ≤ 64 ∧
          s'.getReg .x6 = inv >>> pos' ∧
          s'.getReg .x11 = BitVec.ofNat 64 pos' ∧
          (∃ j : Nat, j < k ∧ inv.getLsbD (pos' + j) = true) ∧
          (∀ j : Nat, j < pos' → inv.getLsbD j = false) ∧
          s'.cost.le (s.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 }) := by
      intro base_pc k sh_hi sh_lo imm_k hk1 hk64 hhi hlo himm hc0_in hc1_in hc2_in hc3_in
        halign hskip_pc hfall_pc s pos inv hsc hc0 hc1 hc2 hc3 hpc hx1 hx5 hx13 hx16 hx17
        hbound hx6 hx11 hex hbef
      obtain ⟨s1, hs1, hs1_pc', hs1_code', _, hs1_cost, hs1_reg⟩ :=
        cstep_SLLI codeReg seatsWriteRegion inReg s .x28 .x6 sh_hi (by rw [hpc]; exact hc0) (by rw [hpc]; exact hc0_in) (by decide)
      have hs1_pc : s1.pc = base_pc + 4#64 := by rw [hs1_pc', hpc]
      have hs1_x28 : s1.getReg .x28 = (inv >>> pos) <<< (64 - k) := by
        rw [hs1_reg]; simp [hx6, hhi]
      have hs2_raw := step_BNE s1 .x28 .x0 12#13 (by rw [hs1_code', hs1_pc]; exact hc1) (by decide) (fun _ => by rw [hs1_pc]; exact halign)
      by_cases hz : (inv >>> pos) <<< (64 - k) = 0#64
      · have hne_f : (s1.getReg .x28 != s1.getReg .x0) = false := by rw [hs1_x28, hz]; rfl
        rw [hne_f] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
        obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ :=
          mk_cstep_pc codeReg seatsWriteRegion inReg (.BNE .x28 .x0 12#13) (by rw [hs1_code', hs1_pc]; exact hc1) (by rw [hs1_pc]; exact hc1_in) rfl rfl rfl hs2_raw
        have hs2_pc : s2.pc = base_pc + 4#64 + 4#64 := by rw [hs2_pc', hs1_pc]
        obtain ⟨s3, hs3, hs3_pc', hs3_code', _, hs3_cost, hs3_reg⟩ :=
          cstep_SRLI codeReg seatsWriteRegion inReg s2 .x6 .x6 sh_lo (by rw [hs2_code', hs1_code', hs2_pc]; exact hc2) (by rw [hs2_pc]; exact hc2_in) (by decide)
        have hs3_pc : s3.pc = base_pc + 4#64 + 4#64 + 4#64 := by rw [hs3_pc', hs2_pc]
        obtain ⟨s4, hs4, hs4_pc', hs4_code', _, hs4_cost, hs4_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion inReg s3 .x11 .x11 imm_k (by rw [hs3_code', hs2_code', hs1_code', hs3_pc]; exact hc3) (by rw [hs3_pc]; exact hc3_in) (by decide)
        have hlow_zero : ∀ j : Nat, j < k → inv.getLsbD (pos + j) = false := by
          intro j hj
          have h := (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mp hz j hj
          rw [BitVec.getLsbD_ushiftRight] at h; exact h
        obtain ⟨j0, hj0_lt, hj0_t⟩ := hex
        have hj0_ge : k ≤ j0 := Classical.byContradiction fun hlt => by
          have hf := hlow_zero j0 (by omega)
          rw [hf] at hj0_t; exact Bool.noConfusion hj0_t
        refine ⟨4, s4, pos + k,
          stepNConfined_trans hs1 (stepNConfined_trans hs2 (stepNConfined_trans hs3 hs4)),
          by rw [hs4_pc', hs3_pc, hfall_pc],
          by rw [hs4_code', hs3_code', hs2_code', hs1_code', hsc],
          by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1],
          by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx5],
          by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13],
          by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16],
          by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx17],
          by omega, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]
          simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx6, hlo]
          exact ushiftRight_ushiftRight inv pos k
        · rw [hs4_reg]; simp only [↓reduceIte]
          simp only [hs3_reg, hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx11]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, himm]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        · refine ⟨j0 - k, by omega, ?_⟩
          have heq : pos + k + (j0 - k) = pos + j0 := by omega
          rw [heq]; exact hj0_t
        · intro j hj
          by_cases hjp : j < pos
          · exact hbef j hjp
          · have heq : pos + (j - pos) = j := by omega
            rw [← heq]; exact hlow_zero (j - pos) (by omega)
        · rw [hs4_cost, hs3_cost, hs2_cost, hs1_cost]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      · have hne_t : (s1.getReg .x28 != s1.getReg .x0) = true := by
          rw [hs1_x28]; simp only [MachineState.getReg_x0, bne_iff_ne]; exact hz
        rw [hne_t] at hs2_raw; simp only [↓reduceIte] at hs2_raw
        obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ :=
          mk_cstep_pc codeReg seatsWriteRegion inReg (.BNE .x28 .x0 12#13) (by rw [hs1_code', hs1_pc]; exact hc1) (by rw [hs1_pc]; exact hc1_in) rfl rfl rfl hs2_raw
        have hex_lo : ∃ j : Nat, j < k ∧ inv.getLsbD (pos + j) = true :=
          Classical.byContradiction fun hno => hz <| (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mpr fun j hj => by
            rw [BitVec.getLsbD_ushiftRight]
            cases hv : inv.getLsbD (pos + j) with
            | false => rfl
            | true => exact False.elim (hno ⟨j, hj, hv⟩)
        refine ⟨2, s2, pos,
          stepNConfined_trans hs1 hs2,
          by rw [hs2_pc', hs1_pc, hskip_pc],
          by rw [hs2_code', hs1_code', hsc],
          by simp [hs2_reg, hs1_reg, hx1],
          by simp [hs2_reg, hs1_reg, hx5],
          by simp [hs2_reg, hs1_reg, hx13],
          by simp [hs2_reg, hs1_reg, hx16],
          by simp [hs2_reg, hs1_reg, hx17],
          by omega,
          by simp [hs2_reg, hs1_reg, hx6],
          by simp [hs2_reg, hs1_reg, hx11],
          hex_lo, hbef, ?_⟩
        rw [hs2_cost, hs1_cost]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega

    -- Word 0: LD x5, x10, 0
    have hs0_pc : s0.pc = seatsFrame.codeBase := rfl
    have hs0_cost : s0.cost = CostVec.zero := rfl
    have hread0 : ∀ k : Nat, k < 8 → inReg (s0.getReg .x10 + BitVec.signExtend 64 0#12 + BitVec.ofNat 64 k) = true := by
      have ha : s0.getReg .x10 + BitVec.signExtend 64 0#12 = seatsFrame.inBase := rfl
      rw [ha]
      exact inAddrRange_dword seatsFrame.inBase 8 seatsFrame.inBase (by decide) (by decide) (by decide)
    obtain ⟨s1, hs1, hs1_pc', hs1_code', _, hs1_cost, hs1_reg⟩ :=
      mk_cstep_LD codeReg seatsWriteRegion inReg (by simp only [s0, initMachineStateAtFrame_code, initMachineStateAtFrame_pc]; exact hcode0) (by rw [hs0_pc]; decide)
        hread0 (by decide)
        (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineStateAtFrame_code, initMachineStateAtFrame_pc]; exact hcode0) (by rw [show s0.getReg .x10 = seatsFrame.inBase from rfl]; decide))
    have hs1_pc : s1.pc = seatsFrame.codeBase + 4#64 := by rw [hs1_pc']; rfl
    have hs1_code : s1.code = loadWords seatsFrame.codeBase gwSeatsWords := hs1_code'
    have hs1_x5 : s1.getReg .x5 = t := by
      rw [hs1_reg]; simp only [↓reduceIte, s0, initMachineStateAtFrame_mem, initMachineStateAtFrame_x10]
      exact readDword_initMemWords seatsFrame.inBase [t] 0 (by simp) (by simp)
    have hs1_x1 : s1.getReg .x1 = seatsFrame.haltAddr := by simp [hs1_reg, s0]
    have hs1_x12 : s1.getReg .x12 = cmd := by simp [hs1_reg, s0]
    have hs1_x13 : s1.getReg .x13 = a0 := by simp [hs1_reg, s0]
    have hs1_x14 : s1.getReg .x14 = a1 := by simp [hs1_reg, s0]
    have hs1_x16 : s1.getReg .x16 = seatsFrame.outBase := by simp [hs1_reg, s0]
    have hs1_x17 : s1.getReg .x17 = seatsFrame.effectBase := by simp [hs1_reg, s0]
    -- Word 1: BNE x12, x0, chk_rel (160)
    have hbr1_raw := step_BNE s1 .x12 .x0 160#13 (by rw [hs1_code, hs1_pc]; exact hcode1) (by decide) (fun _ => by rw [hs1_pc]; rfl)
    by_cases hcmd0 : cmd = 0#64
    · -- === reserve (cmd == 0) ===
      subst hcmd0
      have hne0 : (s1.getReg .x12 != s1.getReg .x0) = false := by rw [hs1_x12]; rfl
      rw [hne0] at hbr1_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr1_raw
      obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ :=
        mk_cstep_pc codeReg seatsWriteRegion inReg (.BNE .x12 .x0 160#13) (by rw [hs1_code, hs1_pc]; exact hcode1) (by rw [hs1_pc]; decide) rfl rfl rfl hbr1_raw
      have hs2_pc : s2.pc = seatsFrame.codeBase + 8#64 := by rw [hs2_pc', hs1_pc]; rfl
      have hs2_code : s2.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hs2_code', hs1_code]
      -- Word 2: XORI x6, x5, -1
      obtain ⟨s3, hs3, hs3_pc', hs3_code', _, hs3_cost, hs3_reg⟩ :=
        cstep_XORI codeReg seatsWriteRegion inReg s2 .x6 .x5 0xfff#12 (by rw [hs2_code, hs2_pc]; exact hcode2) (by rw [hs2_pc]; decide) (by decide)
      have hs3_pc : s3.pc = seatsFrame.codeBase + 12#64 := by rw [hs3_pc', hs2_pc]; rfl
      have hs3_code : s3.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hs3_code', hs2_code]
      have hs3_x6 : s3.getReg .x6 = ~~~t := by rw [hs3_reg]; simp only [↓reduceIte, hs2_reg, hs1_x5]; exact xori_neg1 t
      -- Word 3: BEQ x6, x0, reject (240)
      have hbr3_raw := step_BEQ s3 .x6 .x0 240#13 (by rw [hs3_code, hs3_pc]; exact hcode3) (by decide) (fun _ => by rw [hs3_pc]; rfl)
      by_cases hfull : ~~~t = 0#64
      · have heq0 : (s3.getReg .x6 == s3.getReg .x0) = true := by rw [hs3_x6, hfull]; rfl
        rw [heq0] at hbr3_raw; simp only [↓reduceIte] at hbr3_raw
        obtain ⟨s4, hs4, hs4_pc', hs4_code', _, hs4_cost, hs4_reg⟩ :=
          mk_cstep_pc codeReg seatsWriteRegion inReg (.BEQ .x6 .x0 240#13) (by rw [hs3_code, hs3_pc]; exact hcode3) (by rw [hs3_pc]; decide) rfl rfl rfl hbr3_raw
        obtain ⟨vf, sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hvf_out, hsf_out, hsf_cost⟩ :=
          hrej s4 inReg (by rw [hs4_code', hs3_code]) (by rw [hs4_pc', hs3_pc]; rfl)
            (by simp [hs4_reg, hs3_reg, hs2_reg, hs1_x1])
            (by simp [hs4_reg, hs3_reg, hs2_reg, hs1_x5])
            (by simp [hs4_reg, hs3_reg, hs2_reg, hs1_x16])
        refine ⟨_, vf, sf,
          stepNConfined_trans hs1 (stepNConfined_trans hs2 (stepNConfined_trans hs3 (stepNConfined_trans hs4 hrf))),
          hsf_pc, ?_, by rw [hsf_x12]; decide, hvf_out,
          fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
          by change machineDomain gwSeatsSpec (readOutWordsAt seatsFrame.outBase sf.mem 1); rw [hsf_out]; exact gwSeats_domain_of_one t, ?_⟩
        · rw [hsf_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost, hs0_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        · change denoteMachineValid gwSeatsSpec [t] 0#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt seatsFrame.outBase sf.mem 1, effects := readEffectsAt seatsFrame.effectBase sf.mem (sf.getReg .x12).toNat }
          rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
          exact seats_reserve_reject_valid t a0 a1 a2 hfull
      · have heq0 : (s3.getReg .x6 == s3.getReg .x0) = false := by rw [hs3_x6]; simp [hfull]
        rw [heq0] at hbr3_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr3_raw
        obtain ⟨s4, hs4, hs4_pc', hs4_code', _, hs4_cost, hs4_reg⟩ :=
          mk_cstep_pc codeReg seatsWriteRegion inReg (.BEQ .x6 .x0 240#13) (by rw [hs3_code, hs3_pc]; exact hcode3) (by rw [hs3_pc]; decide) rfl rfl rfl hbr3_raw
        have hs4_pc : s4.pc = seatsFrame.codeBase + 16#64 := by rw [hs4_pc', hs3_pc]; rfl
        have hs4_code : s4.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hs4_code', hs3_code]
        -- Word 4: ADDI x11, x0, 0
        obtain ⟨s5, hs5, hs5_pc', hs5_code', _, hs5_cost, hs5_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion inReg s4 .x11 .x0 0#12 (by rw [hs4_code, hs4_pc]; exact hcode4) (by rw [hs4_pc]; decide) (by decide)
        have hs5_pc : s5.pc = seatsFrame.codeBase + 20#64 := by rw [hs5_pc', hs4_pc]; rfl
        have hs5_code : s5.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hs5_code', hs4_code]
        have hs5_cost' : s5.cost = { alu := 2, mem := 1, branch := 2, mulDiv := 0 } := by
          rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost, hs0_cost]; rfl
        have hex0 : ∃ j : Nat, j < 64 ∧ (~~~t).getLsbD (0 + j) = true := by
          simpa using nonzero_exists_bit (~~~t) hfull
        -- 6-stage binary-search ctz (words 5..28)
        obtain ⟨st1, q1, pos1, hq1_run, hq1_pc, hq1_code, hq1_x1, hq1_x5, hq1_x13, hq1_x16, hq1_x17, hq1_b, hq1_x6, hq1_x11, hq1_ex, hq1_bef, hq1_cost⟩ :=
          hctz_stage (seatsFrame.codeBase + 20#64) 32 32#6 32#6 32#12 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
            s5 0 (~~~t) hs5_code
            (by rw [hs5_code]; exact hcode5) (by rw [hs5_code]; exact hcode6)
            (by rw [hs5_code]; exact hcode7) (by rw [hs5_code]; exact hcode8)
            hs5_pc
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_x1])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_x5])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_x13])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_x16])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_x17])
            (by decide)
            (by simp [hs5_reg, hs4_reg, hs3_x6])
            (by rw [hs5_reg]; rfl) hex0 (fun j hj => by omega)
        obtain ⟨st2, q2, pos2, hq2_run, hq2_pc, hq2_code, hq2_x1, hq2_x5, hq2_x13, hq2_x16, hq2_x17, hq2_b, hq2_x6, hq2_x11, hq2_ex, hq2_bef, hq2_cost⟩ :=
          hctz_stage (seatsFrame.codeBase + 36#64) 16 48#6 16#6 16#12 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
            q1 pos1 (~~~t) hq1_code
            (by rw [hq1_code]; exact hcode9) (by rw [hq1_code]; exact hcode10)
            (by rw [hq1_code]; exact hcode11) (by rw [hq1_code]; exact hcode12)
            (by rw [hq1_pc]; rfl) hq1_x1 hq1_x5 hq1_x13 hq1_x16 hq1_x17 hq1_b hq1_x6 hq1_x11 hq1_ex hq1_bef
        obtain ⟨st3, q3, pos3, hq3_run, hq3_pc, hq3_code, hq3_x1, hq3_x5, hq3_x13, hq3_x16, hq3_x17, hq3_b, hq3_x6, hq3_x11, hq3_ex, hq3_bef, hq3_cost⟩ :=
          hctz_stage (seatsFrame.codeBase + 52#64) 8 56#6 8#6 8#12 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
            q2 pos2 (~~~t) hq2_code
            (by rw [hq2_code]; exact hcode13) (by rw [hq2_code]; exact hcode14)
            (by rw [hq2_code]; exact hcode15) (by rw [hq2_code]; exact hcode16)
            (by rw [hq2_pc]; rfl) hq2_x1 hq2_x5 hq2_x13 hq2_x16 hq2_x17 hq2_b hq2_x6 hq2_x11 hq2_ex hq2_bef
        obtain ⟨st4, q4, pos4, hq4_run, hq4_pc, hq4_code, hq4_x1, hq4_x5, hq4_x13, hq4_x16, hq4_x17, hq4_b, hq4_x6, hq4_x11, hq4_ex, hq4_bef, hq4_cost⟩ :=
          hctz_stage (seatsFrame.codeBase + 68#64) 4 60#6 4#6 4#12 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
            q3 pos3 (~~~t) hq3_code
            (by rw [hq3_code]; exact hcode17) (by rw [hq3_code]; exact hcode18)
            (by rw [hq3_code]; exact hcode19) (by rw [hq3_code]; exact hcode20)
            (by rw [hq3_pc]; rfl) hq3_x1 hq3_x5 hq3_x13 hq3_x16 hq3_x17 hq3_b hq3_x6 hq3_x11 hq3_ex hq3_bef
        obtain ⟨st5, q5, pos5, hq5_run, hq5_pc, hq5_code, hq5_x1, hq5_x5, hq5_x13, hq5_x16, hq5_x17, hq5_b, hq5_x6, hq5_x11, hq5_ex, hq5_bef, hq5_cost⟩ :=
          hctz_stage (seatsFrame.codeBase + 84#64) 2 62#6 2#6 2#12 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
            q4 pos4 (~~~t) hq4_code
            (by rw [hq4_code]; exact hcode21) (by rw [hq4_code]; exact hcode22)
            (by rw [hq4_code]; exact hcode23) (by rw [hq4_code]; exact hcode24)
            (by rw [hq4_pc]; rfl) hq4_x1 hq4_x5 hq4_x13 hq4_x16 hq4_x17 hq4_b hq4_x6 hq4_x11 hq4_ex hq4_bef
        obtain ⟨st6, q6, pos6, hq6_run, hq6_pc, hq6_code, hq6_x1, hq6_x5, hq6_x13, hq6_x16, hq6_x17, hq6_b, hq6_x6, hq6_x11, hq6_ex, hq6_bef, hq6_cost⟩ :=
          hctz_stage (seatsFrame.codeBase + 100#64) 1 63#6 1#6 1#12 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
            q5 pos5 (~~~t) hq5_code
            (by rw [hq5_code]; exact hcode25) (by rw [hq5_code]; exact hcode26)
            (by rw [hq5_code]; exact hcode27) (by rw [hq5_code]; exact hcode28)
            (by rw [hq5_pc]; rfl) hq5_x1 hq5_x5 hq5_x13 hq5_x16 hq5_x17 hq5_b hq5_x6 hq5_x11 hq5_ex hq5_bef
        have hq6_cost_tot : q6.cost.le { alu := 20, mem := 1, branch := 8, mulDiv := 0 } := by
          rw [hs5_cost'] at hq1_cost
          obtain ⟨a1, m1, b1', d1⟩ := hq1_cost; obtain ⟨a2', m2, b2', d2⟩ := hq2_cost
          obtain ⟨a3, m3, b3', d3⟩ := hq3_cost; obtain ⟨a4, m4, b4, d4⟩ := hq4_cost
          obtain ⟨a5, m5, b5, d5⟩ := hq5_cost; obtain ⟨a6, m6, b6, d6⟩ := hq6_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at a1 m1 b1' d1 a2' m2 b2' d2 a3 m3 b3' d3 a4 m4 b4 d4 a5 m5 b5 d5 a6 m6 b6 d6 ⊢ <;> omega
        have hpos6_lt : pos6 < 64 := by omega
        have hpos6_unset : t.getLsbD pos6 = false := by
          obtain ⟨j0, hj0, hbit⟩ := hq6_ex
          have hj00 : j0 = 0 := by omega
          subst hj00; rw [Nat.add_zero, BitVec.getLsbD_not] at hbit; simp [hpos6_lt] at hbit; exact hbit
        have hpos6_min : ∀ k : Nat, k < pos6 → t.getLsbD k = true := by
          intro k hk; have h := hq6_bef k hk; rw [BitVec.getLsbD_not] at h
          have hk64 : k < 64 := by omega
          simp [hk64] at h; exact h
        have hq6_pc' : q6.pc = seatsFrame.codeBase + 116#64 := by rw [hq6_pc]; rfl
        -- Commit reserve (words 29..40)
        obtain ⟨c1, hc1, hc1_pc', hc1_code', hc1_mem', hc1_cost, hc1_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion inReg q6 .x28 .x0 1#12 (by rw [hq6_code, hq6_pc']; exact hcode29) (by rw [hq6_pc']; decide) (by decide)
        have hc1_pc : c1.pc = seatsFrame.codeBase + 120#64 := by rw [hc1_pc', hq6_pc']; rfl
        obtain ⟨c2, hc2, hc2_pc', hc2_code', hc2_mem', hc2_cost, hc2_reg⟩ :=
          cstep_SLL codeReg seatsWriteRegion inReg c1 .x28 .x28 .x11 (by rw [hc1_code', hq6_code, hc1_pc]; exact hcode30) (by rw [hc1_pc]; decide) (by decide)
        have hc2_pc : c2.pc = seatsFrame.codeBase + 124#64 := by rw [hc2_pc', hc1_pc]; rfl
        have hc2_x28 : c2.getReg .x28 = 1#64 <<< pos6 := by
          rw [hc2_reg]; simp only [↓reduceIte, hc1_reg, reduceCtorEq, hq6_x11]
          have hmod : (BitVec.ofNat 64 pos6).toNat % 64 = pos6 := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos6 < 2 ^ 64), Nat.mod_eq_of_lt hpos6_lt]
          rw [hmod]; rfl
        obtain ⟨c3, hc3, hc3_pc', hc3_code', hc3_mem', hc3_cost, hc3_reg⟩ :=
          cstep_OR codeReg seatsWriteRegion inReg c2 .x5 .x5 .x28 (by rw [hc2_code', hc1_code', hq6_code, hc2_pc]; exact hcode31) (by rw [hc2_pc]; decide) (by decide)
        have hc3_pc : c3.pc = seatsFrame.codeBase + 128#64 := by rw [hc3_pc', hc2_pc]; rfl
        have hc3_x5 : c3.getReg .x5 = t ||| (1#64 <<< pos6) := by
          rw [hc3_reg]; simp only [↓reduceIte, hc2_x28, hc2_reg, hc1_reg, reduceCtorEq, hq6_x5]
        have hc3_x16 : c3.getReg .x16 = seatsFrame.outBase := by simp [hc3_reg, hc2_reg, hc1_reg, hq6_x16]
        have hc3_x17 : c3.getReg .x17 = seatsFrame.effectBase := by simp [hc3_reg, hc2_reg, hc1_reg, hq6_x17]
        obtain ⟨c4, v4, hc4, hc4_pc', hc4_code', hc4_mem', hc4_cost, hc4_reg, _, hv4_out⟩ :=
          mk_cstep_SD codeReg seatsWriteRegion inReg (by rw [hc3_code', hc2_code', hc1_code', hq6_code, hc3_pc]; exact hcode32) (by rw [hc3_pc]; decide)
            (by rw [hc3_x16]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008100#64 (by decide) (by decide) (by decide))
            (step_SD c3 .x16 .x5 0#12 (by rw [hc3_code', hc2_code', hc1_code', hq6_code, hc3_pc]; exact hcode32) (by rw [hc3_x16]; decide))
        have hc4_pc : c4.pc = seatsFrame.codeBase + 132#64 := by rw [hc4_pc', hc3_pc]; rfl
        obtain ⟨c5, v5, hc5, hc5_pc', hc5_code', hc5_mem', hc5_cost, hc5_reg, hv5_m, hv5_e0⟩ :=
          mk_cstep_SD codeReg seatsWriteRegion v4 (by rw [hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc4_pc]; exact hcode33) (by rw [hc4_pc]; decide)
            (by rw [hc4_reg, hc3_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008200#64 (by decide) (by decide) (by decide))
            (step_SD c4 .x17 .x0 0#12 (by rw [hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc4_pc]; exact hcode33) (by rw [hc4_reg, hc3_x17]; decide))
        have hc5_pc : c5.pc = seatsFrame.codeBase + 136#64 := by rw [hc5_pc', hc4_pc]; rfl
        obtain ⟨c6, v6, hc6, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg, hv6_m, hv6_e1⟩ :=
          mk_cstep_SD codeReg seatsWriteRegion v5 (by rw [hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc5_pc]; exact hcode34) (by rw [hc5_pc]; decide)
            (by rw [hc5_reg, hc4_reg, hc3_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008208#64 (by decide) (by decide) (by decide))
            (step_SD c5 .x17 .x13 8#12 (by rw [hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc5_pc]; exact hcode34) (by rw [hc5_reg, hc4_reg, hc3_x17]; decide))
        have hc6_pc : c6.pc = seatsFrame.codeBase + 140#64 := by rw [hc6_pc', hc5_pc]; rfl
        obtain ⟨c7, hc7, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion v6 c6 .x7 .x0 10#12 (by rw [hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc6_pc]; exact hcode35) (by rw [hc6_pc]; decide) (by decide)
        have hc7_pc : c7.pc = seatsFrame.codeBase + 144#64 := by rw [hc7_pc', hc6_pc]; rfl
        have hc7_x17 : c7.getReg .x17 = seatsFrame.effectBase := by simp [hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_x17]
        have hc7_x7 : c7.getReg .x7 = 10#64 := by rw [hc7_reg]; rfl
        obtain ⟨c8, v8, hc8, hc8_pc', hc8_code', hc8_mem', hc8_cost, hc8_reg, hv8_m, hv8_e2⟩ :=
          mk_cstep_SD codeReg seatsWriteRegion v6 (by rw [hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc7_pc]; exact hcode36) (by rw [hc7_pc]; decide)
            (by rw [hc7_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008210#64 (by decide) (by decide) (by decide))
            (step_SD c7 .x17 .x7 16#12 (by rw [hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc7_pc]; exact hcode36) (by rw [hc7_x17]; decide))
        have hc8_pc : c8.pc = seatsFrame.codeBase + 148#64 := by rw [hc8_pc', hc7_pc]; rfl
        obtain ⟨c9, v9, hc9, hc9_pc', hc9_code', hc9_mem', hc9_cost, hc9_reg, hv9_m, hv9_e3⟩ :=
          mk_cstep_SD codeReg seatsWriteRegion v8 (by rw [hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc8_pc]; exact hcode37) (by rw [hc8_pc]; decide)
            (by rw [hc8_reg, hc7_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008218#64 (by decide) (by decide) (by decide))
            (step_SD c8 .x17 .x0 24#12 (by rw [hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc8_pc]; exact hcode37) (by rw [hc8_reg, hc7_x17]; decide))
        have hc9_pc : c9.pc = seatsFrame.codeBase + 152#64 := by rw [hc9_pc', hc8_pc]; rfl
        obtain ⟨c10, hc10, hc10_pc', hc10_code', hc10_mem', hc10_cost, hc10_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion v9 c9 .x10 .x0 0#12 (by rw [hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc9_pc]; exact hcode38) (by rw [hc9_pc]; decide) (by decide)
        have hc10_pc : c10.pc = seatsFrame.codeBase + 156#64 := by rw [hc10_pc', hc9_pc]; rfl
        obtain ⟨c11, hc11, hc11_pc', hc11_code', hc11_mem', hc11_cost, hc11_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion v9 c10 .x12 .x0 1#12 (by rw [hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc10_pc]; exact hcode39) (by rw [hc10_pc]; decide) (by decide)
        have hc11_pc : c11.pc = seatsFrame.codeBase + 160#64 := by rw [hc11_pc', hc10_pc]; rfl
        have hc11_x1 : c11.getReg .x1 = seatsFrame.haltAddr := by
          simp [hc11_reg, hc10_reg, hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x1]
        obtain ⟨c12, hc12, hc12_pc', _, hc12_mem', hc12_cost, hc12_reg⟩ :=
          cstep_JALR_x0 codeReg seatsWriteRegion v9 c11 .x1 0#12 (by rw [hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hq6_code, hc11_pc]; exact hcode40) (by rw [hc11_pc]; decide) (by rw [hc11_x1]; rfl)
        have hrun_tot :=
          stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
            (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
              (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                  (stepNConfined_trans (stepNConfined_trans hs1 hs2) hs3) hs4) hs5) hq1_run) hq2_run) hq3_run) hq4_run) hq5_run) hq6_run)
                  hc1) hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9) hc10) hc11) hc12
        have hc12_x10 : c12.getReg .x10 = 0#64 := by simp only [hc12_reg, hc11_reg, hc10_reg, reduceCtorEq, ↓reduceIte]; rfl
        have hc12_x11 : c12.getReg .x11 = BitVec.ofNat 64 pos6 := by
          simp only [hc12_reg, hc11_reg, hc10_reg, hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, reduceCtorEq, ↓reduceIte, hq6_x11]
        have hc12_x12 : c12.getReg .x12 = 1#64 := by simp only [hc12_reg, hc11_reg, ↓reduceIte]; rfl
        have hmem_res : readOutWordsAt seatsFrame.outBase c12.mem 1 = [t ||| (1#64 <<< pos6)] ∧
            readEffectsAt seatsFrame.effectBase c12.mem 1 = [{ tag := 0#64, arg0 := a0, arg1 := 10#64, arg2 := 0#64 }] := by
          rw [hc12_mem', hc11_mem', hc10_mem', hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_mem', hc4_mem']
          have hx17_8 : c8.getReg .x17 = 0x40008200#64 := by rw [hc8_reg, hc7_x17]; rfl
          have hx17_5 : c5.getReg .x17 = 0x40008200#64 := by rw [hc5_reg, hc4_reg, hc3_x17]; rfl
          have hx17_4 : c4.getReg .x17 = 0x40008200#64 := by rw [hc4_reg, hc3_x17]; rfl
          have hx13_5 : c5.getReg .x13 = a0 := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x13]
          rw [hx17_8, hc7_x17, hx17_5, hx17_4, hc3_x16, hc3_x5, hx13_5, hc7_x7, MachineState.getReg_x0]
          exact seats_eff_mem_read c3.mem (t ||| (1#64 <<< pos6)) 0#64 a0 10#64
        refine ⟨_, v9, c12, hrun_tot, by rw [hc12_pc', hc11_x1]; rfl, ?_, by rw [hc12_x12]; decide,
          fun k hk => hv9_m _ (hv8_m _ (hv6_m _ (hv5_m _ (hv4_out k hk)))),
          fun k hk => by
            rw [hc12_x12] at hk
            exact valid_four_dwords v9 0x40008200#64
              (fun j hj => hv9_m _ (hv8_m _ (hv6_m _ (hv5_e0 j hj))))
              (fun j hj => hv9_m _ (hv8_m _ (hv6_e1 j hj)))
              (fun j hj => hv9_m _ (hv8_e2 j hj))
              hv9_e3 k hk,
          by change machineDomain gwSeatsSpec (readOutWordsAt seatsFrame.outBase c12.mem 1); rw [hmem_res.1]; exact gwSeats_domain_of_one _, ?_⟩
        · rw [hc12_cost, hc11_cost, hc10_cost, hc9_cost, hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost]
          obtain ⟨ha, hm, hb', hd⟩ := hq6_cost_tot
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gwSeatsBound, AxisBound.eval, ceilDiv, natLog2] at ha hm hb' hd ⊢ <;> omega
        · change denoteMachineValid gwSeatsSpec [t] 0#64 a0 a1 a2
            { status := c12.getReg .x10, reply := c12.getReg .x11,
              postState := readOutWordsAt seatsFrame.outBase c12.mem 1,
              effects := readEffectsAt seatsFrame.effectBase c12.mem (c12.getReg .x12).toNat }
          rw [hc12_x10, hc12_x11, hc12_x12]
          have h1to : (1#64 : Word).toNat = 1 := rfl
          rw [h1to, hmem_res.1, hmem_res.2]
          exact seats_reserve_accept_valid t a0 a1 a2 pos6 hpos6_lt hpos6_unset hpos6_min
    · -- === cmd != 0: chk_rel (word 41, seatsFrame.codeBase + 164#64) ===
      have hne0 : (s1.getReg .x12 != s1.getReg .x0) = true := by rw [hs1_x12]; simp [hcmd0]
      rw [hne0] at hbr1_raw; simp only [↓reduceIte] at hbr1_raw
      obtain ⟨m1, hm1, hm1_pc', hm1_code', _, hm1_cost, hm1_reg⟩ :=
        mk_cstep_pc codeReg seatsWriteRegion inReg (.BNE .x12 .x0 160#13) (by rw [hs1_code, hs1_pc]; exact hcode1) (by rw [hs1_pc]; decide) rfl rfl rfl hbr1_raw
      have hm1_pc : m1.pc = seatsFrame.codeBase + 164#64 := by rw [hm1_pc', hs1_pc]; rfl
      have hm1_code : m1.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm1_code', hs1_code]
      -- Word 41: ADDI x7, x0, 1
      obtain ⟨m2, hm2, hm2_pc', hm2_code', _, hm2_cost, hm2_reg⟩ :=
        cstep_ADDI codeReg seatsWriteRegion inReg m1 .x7 .x0 1#12 (by rw [hm1_code, hm1_pc]; exact hcode41) (by rw [hm1_pc]; decide) (by decide)
      have hm2_pc : m2.pc = seatsFrame.codeBase + 168#64 := by rw [hm2_pc', hm1_pc]; rfl
      have hm2_code : m2.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm2_code', hm1_code]
      have hm2_x12 : m2.getReg .x12 = cmd := by simp [hm2_reg, hm1_reg, hs1_x12]
      have hm2_x7 : m2.getReg .x7 = 1#64 := by rw [hm2_reg]; rfl
      -- Word 42: BNE x12, x7, reject (84)
      have hbr42_raw := step_BNE m2 .x12 .x7 84#13 (by rw [hm2_code, hm2_pc]; exact hcode42) (by decide) (fun _ => by rw [hm2_pc]; rfl)
      by_cases hcmd1 : cmd = 1#64
      · -- === release (cmd == 1) ===
        subst hcmd1
        have hne1 : (m2.getReg .x12 != m2.getReg .x7) = false := by rw [hm2_x12, hm2_x7]; rfl
        rw [hne1] at hbr42_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr42_raw
        obtain ⟨m3, hm3, hm3_pc', hm3_code', _, hm3_cost, hm3_reg⟩ :=
          mk_cstep_pc codeReg seatsWriteRegion inReg (.BNE .x12 .x7 84#13) (by rw [hm2_code, hm2_pc]; exact hcode42) (by rw [hm2_pc]; decide) rfl rfl rfl hbr42_raw
        have hm3_pc : m3.pc = seatsFrame.codeBase + 172#64 := by rw [hm3_pc', hm2_pc]; rfl
        have hm3_code : m3.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm3_code', hm2_code]
        -- Word 43: ADDI x7, x0, 64
        obtain ⟨m4, hm4, hm4_pc', hm4_code', _, hm4_cost, hm4_reg⟩ :=
          cstep_ADDI codeReg seatsWriteRegion inReg m3 .x7 .x0 64#12 (by rw [hm3_code, hm3_pc]; exact hcode43) (by rw [hm3_pc]; decide) (by decide)
        have hm4_pc : m4.pc = seatsFrame.codeBase + 176#64 := by rw [hm4_pc', hm3_pc]; rfl
        have hm4_code : m4.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm4_code', hm3_code]
        have hm4_x13 : m4.getReg .x13 = a0 := by simp [hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x13]
        have hm4_x7 : m4.getReg .x7 = 64#64 := by rw [hm4_reg]; rfl
        -- Word 44: BGEU x13, x7, reject (76)
        have hbr44_raw := step_BGEU m4 .x13 .x7 76#13 (by rw [hm4_code, hm4_pc]; exact hcode44) (by decide) (fun _ => by rw [hm4_pc]; rfl)
        cases hlt64 : BitVec.ult a0 64#64 with
        | false =>
          have hge : (!BitVec.ult (m4.getReg .x13) (m4.getReg .x7)) = true := by rw [hm4_x13, hm4_x7, hlt64]; rfl
          rw [hge] at hbr44_raw; simp only [↓reduceIte] at hbr44_raw
          obtain ⟨m5, hm5, hm5_pc', hm5_code', _, hm5_cost, hm5_reg⟩ :=
            mk_cstep_pc codeReg seatsWriteRegion inReg (.BGEU .x13 .x7 76#13) (by rw [hm4_code, hm4_pc]; exact hcode44) (by rw [hm4_pc]; decide) rfl rfl rfl hbr44_raw
          obtain ⟨vf, sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hvf_out, hsf_out, hsf_cost⟩ :=
            hrej m5 inReg (by rw [hm5_code', hm4_code]) (by rw [hm5_pc', hm4_pc]; rfl)
              (by simp [hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x1])
              (by simp [hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x5])
              (by simp [hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x16])
          have hfail : ¬ (a0.toNat < 64 ∧ t.getLsbD a0.toNat = true) := by
            intro ⟨h, _⟩; simp only [BitVec.ult, decide_eq_false_iff_not] at hlt64; exact hlt64 h
          refine ⟨_, vf, sf,
            stepNConfined_trans hs1 (stepNConfined_trans hm1 (stepNConfined_trans hm2 (stepNConfined_trans hm3 (stepNConfined_trans hm4 (stepNConfined_trans hm5 hrf))))),
            hsf_pc, ?_, by rw [hsf_x12]; decide, hvf_out,
            fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
            by change machineDomain gwSeatsSpec (readOutWordsAt seatsFrame.outBase sf.mem 1); rw [hsf_out]; exact gwSeats_domain_of_one t, ?_⟩
          · rw [hsf_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost, hs1_cost, hs0_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
          · change denoteMachineValid gwSeatsSpec [t] 1#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt seatsFrame.outBase sf.mem 1, effects := readEffectsAt seatsFrame.effectBase sf.mem (sf.getReg .x12).toNat }
            rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
            exact seats_release_reject_valid t a0 a1 a2 hfail
        | true =>
          have hs_lt64 : a0.toNat < 64 := by simp only [BitVec.ult, decide_eq_true_eq] at hlt64; exact hlt64
          have hge : (!BitVec.ult (m4.getReg .x13) (m4.getReg .x7)) = false := by rw [hm4_x13, hm4_x7, hlt64]; rfl
          rw [hge] at hbr44_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr44_raw
          obtain ⟨m5, hm5, hm5_pc', hm5_code', _, hm5_cost, hm5_reg⟩ :=
            mk_cstep_pc codeReg seatsWriteRegion inReg (.BGEU .x13 .x7 76#13) (by rw [hm4_code, hm4_pc]; exact hcode44) (by rw [hm4_pc]; decide) rfl rfl rfl hbr44_raw
          have hm5_pc : m5.pc = seatsFrame.codeBase + 180#64 := by rw [hm5_pc', hm4_pc]; rfl
          have hm5_code : m5.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm5_code', hm4_code]
          -- Word 45: SRL x28, x5, x13
          obtain ⟨m6, hm6, hm6_pc', hm6_code', _, hm6_cost, hm6_reg⟩ :=
            cstep_SRL codeReg seatsWriteRegion inReg m5 .x28 .x5 .x13 (by rw [hm5_code, hm5_pc]; exact hcode45) (by rw [hm5_pc]; decide) (by decide)
          have hm6_pc : m6.pc = seatsFrame.codeBase + 184#64 := by rw [hm6_pc', hm5_pc]; rfl
          have hm6_code : m6.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm6_code', hm5_code]
          have hm6_x28 : m6.getReg .x28 = BitVec.ushiftRight t a0.toNat := by
            rw [hm6_reg]; simp only [↓reduceIte, hm5_reg, hm4_x13, Nat.mod_eq_of_lt hs_lt64]
            simp [hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x5]
          -- Word 46: ANDI x28, x28, 1
          obtain ⟨m7, hm7, hm7_pc', hm7_code', _, hm7_cost, hm7_reg⟩ :=
            cstep_ANDI codeReg seatsWriteRegion inReg m6 .x28 .x28 1#12 (by rw [hm6_code, hm6_pc]; exact hcode46) (by rw [hm6_pc]; decide) (by decide)
          have hm7_pc : m7.pc = seatsFrame.codeBase + 188#64 := by rw [hm7_pc', hm6_pc]; rfl
          have hm7_code : m7.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm7_code', hm6_code]
          have hm7_x28 : m7.getReg .x28 = BitVec.ushiftRight t a0.toNat &&& BitVec.signExtend 64 1#12 := by
            rw [hm7_reg]; simp only [↓reduceIte, hm6_x28]
          -- Word 47: BEQ x28, x0, reject (64)
          have hbr47_raw := step_BEQ m7 .x28 .x0 64#13 (by rw [hm7_code, hm7_pc]; exact hcode47) (by decide) (fun _ => by rw [hm7_pc]; rfl)
          cases hbit : t.getLsbD a0.toNat with
          | false =>
            have heq0 : (m7.getReg .x28 == m7.getReg .x0) = true := by
              rw [hm7_x28]; exact (srl_and1_eq_zero_iff t a0.toNat hs_lt64).mpr hbit
            rw [heq0] at hbr47_raw; simp only [↓reduceIte] at hbr47_raw
            obtain ⟨m8, hm8, hm8_pc', hm8_code', _, hm8_cost, hm8_reg⟩ :=
              mk_cstep_pc codeReg seatsWriteRegion inReg (.BEQ .x28 .x0 64#13) (by rw [hm7_code, hm7_pc]; exact hcode47) (by rw [hm7_pc]; decide) rfl rfl rfl hbr47_raw
            obtain ⟨vf, sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hvf_out, hsf_out, hsf_cost⟩ :=
              hrej m8 inReg (by rw [hm8_code', hm7_code]) (by rw [hm8_pc', hm7_pc]; rfl)
                (by simp [hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x1])
                (by simp [hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x5])
                (by simp [hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x16])
            refine ⟨_, vf, sf,
              stepNConfined_trans hs1 (stepNConfined_trans hm1 (stepNConfined_trans hm2 (stepNConfined_trans hm3
                (stepNConfined_trans hm4 (stepNConfined_trans hm5 (stepNConfined_trans hm6 (stepNConfined_trans hm7 (stepNConfined_trans hm8 hrf)))))))),
              hsf_pc, ?_, by rw [hsf_x12]; decide, hvf_out,
              fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
              by change machineDomain gwSeatsSpec (readOutWordsAt seatsFrame.outBase sf.mem 1); rw [hsf_out]; exact gwSeats_domain_of_one t, ?_⟩
            · rw [hsf_cost, hm8_cost, hm7_cost, hm6_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost, hs1_cost, hs0_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · change denoteMachineValid gwSeatsSpec [t] 1#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt seatsFrame.outBase sf.mem 1, effects := readEffectsAt seatsFrame.effectBase sf.mem (sf.getReg .x12).toNat }
              rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
              exact seats_release_reject_valid t a0 a1 a2 (fun ⟨_, h⟩ => by rw [hbit] at h; exact Bool.noConfusion h)
          | true =>
            have heq0 : (m7.getReg .x28 == m7.getReg .x0) = false := by
              cases h : (m7.getReg .x28 == m7.getReg .x0) with
              | false => rfl
              | true =>
                rw [hm7_x28] at h
                have hf := (srl_and1_eq_zero_iff t a0.toNat hs_lt64).mp h
                rw [hbit] at hf; exact Bool.noConfusion hf
            rw [heq0] at hbr47_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr47_raw
            obtain ⟨m8, hm8, hm8_pc', hm8_code', _, hm8_cost, hm8_reg⟩ :=
              mk_cstep_pc codeReg seatsWriteRegion inReg (.BEQ .x28 .x0 64#13) (by rw [hm7_code, hm7_pc]; exact hcode47) (by rw [hm7_pc]; decide) rfl rfl rfl hbr47_raw
            have hm8_pc : m8.pc = seatsFrame.codeBase + 192#64 := by rw [hm8_pc', hm7_pc]; rfl
            have hm8_code : m8.code = loadWords seatsFrame.codeBase gwSeatsWords := by rw [hm8_code', hm7_code]
            -- Commit release (words 48..62)
            obtain ⟨d1, hd1, hd1_pc', hd1_code', hd1_mem', hd1_cost, hd1_reg⟩ :=
              cstep_ADDI codeReg seatsWriteRegion inReg m8 .x28 .x0 1#12 (by rw [hm8_code, hm8_pc]; exact hcode48) (by rw [hm8_pc]; decide) (by decide)
            have hd1_pc : d1.pc = seatsFrame.codeBase + 196#64 := by rw [hd1_pc', hm8_pc]; rfl
            obtain ⟨d2, hd2, hd2_pc', hd2_code', hd2_mem', hd2_cost, hd2_reg⟩ :=
              cstep_SLL codeReg seatsWriteRegion inReg d1 .x28 .x28 .x13 (by rw [hd1_code', hm8_code, hd1_pc]; exact hcode49) (by rw [hd1_pc]; decide) (by decide)
            have hd2_pc : d2.pc = seatsFrame.codeBase + 200#64 := by rw [hd2_pc', hd1_pc]; rfl
            have hd2_x28 : d2.getReg .x28 = 1#64 <<< a0.toNat := by
              rw [hd2_reg]; simp only [↓reduceIte, hd1_reg, reduceCtorEq, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_x13, Nat.mod_eq_of_lt hs_lt64]; rfl
            obtain ⟨d3, hd3, hd3_pc', hd3_code', hd3_mem', hd3_cost, hd3_reg⟩ :=
              cstep_XORI codeReg seatsWriteRegion inReg d2 .x28 .x28 0xfff#12 (by rw [hd2_code', hd1_code', hm8_code, hd2_pc]; exact hcode50) (by rw [hd2_pc]; decide) (by decide)
            have hd3_pc : d3.pc = seatsFrame.codeBase + 204#64 := by rw [hd3_pc', hd2_pc]; rfl
            have hd3_x28 : d3.getReg .x28 = ~~~(1#64 <<< a0.toNat) := by
              rw [hd3_reg]; simp only [↓reduceIte, hd2_x28]; exact xori_neg1 _
            obtain ⟨d4, hd4, hd4_pc', hd4_code', hd4_mem', hd4_cost, hd4_reg⟩ :=
              cstep_AND codeReg seatsWriteRegion inReg d3 .x5 .x5 .x28 (by rw [hd3_code', hd2_code', hd1_code', hm8_code, hd3_pc]; exact hcode51) (by rw [hd3_pc]; decide) (by decide)
            have hd4_pc : d4.pc = seatsFrame.codeBase + 208#64 := by rw [hd4_pc', hd3_pc]; rfl
            have hd4_x5 : d4.getReg .x5 = t &&& ~~~(1#64 <<< a0.toNat) := by
              rw [hd4_reg]; simp only [↓reduceIte, hd3_x28]
              simp [hd3_reg, hd2_reg, hd1_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x5]
            have hd4_x16 : d4.getReg .x16 = seatsFrame.outBase := by
              simp [hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x16]
            have hd4_x17 : d4.getReg .x17 = seatsFrame.effectBase := by
              simp [hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x17]
            obtain ⟨d5, vd5, hd5, hd5_pc', hd5_code', hd5_mem', hd5_cost, hd5_reg, _, hvd5_out⟩ :=
              mk_cstep_SD codeReg seatsWriteRegion inReg (by rw [hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd4_pc]; exact hcode52) (by rw [hd4_pc]; decide)
                (by rw [hd4_x16]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008100#64 (by decide) (by decide) (by decide))
                (step_SD d4 .x16 .x5 0#12 (by rw [hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd4_pc]; exact hcode52) (by rw [hd4_x16]; decide))
            have hd5_pc : d5.pc = seatsFrame.codeBase + 212#64 := by rw [hd5_pc', hd4_pc]; rfl
            obtain ⟨d6, hd6, hd6_pc', hd6_code', hd6_mem', hd6_cost, hd6_reg⟩ :=
              cstep_ADDI codeReg seatsWriteRegion vd5 d5 .x7 .x0 1#12 (by rw [hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd5_pc]; exact hcode53) (by rw [hd5_pc]; decide) (by decide)
            have hd6_pc : d6.pc = seatsFrame.codeBase + 216#64 := by rw [hd6_pc', hd5_pc]; rfl
            have hd6_x17 : d6.getReg .x17 = seatsFrame.effectBase := by simp [hd6_reg, hd5_reg, hd4_x17]
            have hd6_x7 : d6.getReg .x7 = 1#64 := by rw [hd6_reg]; rfl
            obtain ⟨d7, vd7, hd7, hd7_pc', hd7_code', hd7_mem', hd7_cost, hd7_reg, hvd7_m, hvd7_e0⟩ :=
              mk_cstep_SD codeReg seatsWriteRegion vd5 (by rw [hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd6_pc]; exact hcode54) (by rw [hd6_pc]; decide)
                (by rw [hd6_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008200#64 (by decide) (by decide) (by decide))
                (step_SD d6 .x17 .x7 0#12 (by rw [hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd6_pc]; exact hcode54) (by rw [hd6_x17]; decide))
            have hd7_pc : d7.pc = seatsFrame.codeBase + 220#64 := by rw [hd7_pc', hd6_pc]; rfl
            obtain ⟨d8, vd8, hd8, hd8_pc', hd8_code', hd8_mem', hd8_cost, hd8_reg, hvd8_m, hvd8_e1⟩ :=
              mk_cstep_SD codeReg seatsWriteRegion vd7 (by rw [hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd7_pc]; exact hcode55) (by rw [hd7_pc]; decide)
                (by rw [hd7_reg, hd6_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008208#64 (by decide) (by decide) (by decide))
                (step_SD d7 .x17 .x14 8#12 (by rw [hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd7_pc]; exact hcode55) (by rw [hd7_reg, hd6_x17]; decide))
            have hd8_pc : d8.pc = seatsFrame.codeBase + 224#64 := by rw [hd8_pc', hd7_pc]; rfl
            obtain ⟨d9, hd9, hd9_pc', hd9_code', hd9_mem', hd9_cost, hd9_reg⟩ :=
              cstep_ADDI codeReg seatsWriteRegion vd8 d8 .x7 .x0 10#12 (by rw [hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd8_pc]; exact hcode56) (by rw [hd8_pc]; decide) (by decide)
            have hd9_pc : d9.pc = seatsFrame.codeBase + 228#64 := by rw [hd9_pc', hd8_pc]; rfl
            have hd9_x17 : d9.getReg .x17 = seatsFrame.effectBase := by simp [hd9_reg, hd8_reg, hd7_reg, hd6_x17]
            have hd9_x7 : d9.getReg .x7 = 10#64 := by rw [hd9_reg]; rfl
            obtain ⟨d10, vd10, hd10, hd10_pc', hd10_code', hd10_mem', hd10_cost, hd10_reg, hvd10_m, hvd10_e2⟩ :=
              mk_cstep_SD codeReg seatsWriteRegion vd8 (by rw [hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd9_pc]; exact hcode57) (by rw [hd9_pc]; decide)
                (by rw [hd9_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008210#64 (by decide) (by decide) (by decide))
                (step_SD d9 .x17 .x7 16#12 (by rw [hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd9_pc]; exact hcode57) (by rw [hd9_x17]; decide))
            have hd10_pc : d10.pc = seatsFrame.codeBase + 232#64 := by rw [hd10_pc', hd9_pc]; rfl
            obtain ⟨d11, vd11, hd11, hd11_pc', hd11_code', hd11_mem', hd11_cost, hd11_reg, hvd11_m, hvd11_e3⟩ :=
              mk_cstep_SD codeReg seatsWriteRegion vd10 (by rw [hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd10_pc]; exact hcode58) (by rw [hd10_pc]; decide)
                (by rw [hd10_reg, hd9_x17]; rfl) (inAddrRange_dword 0x40008100#64 0x300 0x40008218#64 (by decide) (by decide) (by decide))
                (step_SD d10 .x17 .x0 24#12 (by rw [hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd10_pc]; exact hcode58) (by rw [hd10_reg, hd9_x17]; decide))
            have hd11_pc : d11.pc = seatsFrame.codeBase + 236#64 := by rw [hd11_pc', hd10_pc]; rfl
            obtain ⟨d12, hd12, hd12_pc', hd12_code', hd12_mem', hd12_cost, hd12_reg⟩ :=
              cstep_ADDI codeReg seatsWriteRegion vd11 d11 .x10 .x0 0#12 (by rw [hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd11_pc]; exact hcode59) (by rw [hd11_pc]; decide) (by decide)
            have hd12_pc : d12.pc = seatsFrame.codeBase + 240#64 := by rw [hd12_pc', hd11_pc]; rfl
            obtain ⟨d13, hd13, hd13_pc', hd13_code', hd13_mem', hd13_cost, hd13_reg⟩ :=
              cstep_ADDI codeReg seatsWriteRegion vd11 d12 .x11 .x0 0#12 (by rw [hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd12_pc]; exact hcode60) (by rw [hd12_pc]; decide) (by decide)
            have hd13_pc : d13.pc = seatsFrame.codeBase + 244#64 := by rw [hd13_pc', hd12_pc]; rfl
            obtain ⟨d14, hd14, hd14_pc', hd14_code', hd14_mem', hd14_cost, hd14_reg⟩ :=
              cstep_ADDI codeReg seatsWriteRegion vd11 d13 .x12 .x0 1#12 (by rw [hd13_code', hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd13_pc]; exact hcode61) (by rw [hd13_pc]; decide) (by decide)
            have hd14_pc : d14.pc = seatsFrame.codeBase + 248#64 := by rw [hd14_pc', hd13_pc]; rfl
            have hd14_x1 : d14.getReg .x1 = seatsFrame.haltAddr := by
              simp [hd14_reg, hd13_reg, hd12_reg, hd11_reg, hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x1]
            obtain ⟨d15, hd15, hd15_pc', _, hd15_mem', hd15_cost, hd15_reg⟩ :=
              cstep_JALR_x0 codeReg seatsWriteRegion vd11 d14 .x1 0#12 (by rw [hd14_code', hd13_code', hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code', hd3_code', hd2_code', hd1_code', hm8_code, hd14_pc]; exact hcode62) (by rw [hd14_pc]; decide) (by rw [hd14_x1]; rfl)
            have hrun_tot :=
              stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                  (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                    (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                      (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans hs1 hm1) hm2) hm3) hm4) hm5) hm6) hm7) hm8)
                      hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14) hd15
            have hd15_x10 : d15.getReg .x10 = 0#64 := by simp only [hd15_reg, hd14_reg, hd13_reg, hd12_reg, reduceCtorEq, ↓reduceIte]; rfl
            have hd15_x11 : d15.getReg .x11 = 0#64 := by simp only [hd15_reg, hd14_reg, hd13_reg, reduceCtorEq, ↓reduceIte]; rfl
            have hd15_x12 : d15.getReg .x12 = 1#64 := by simp only [hd15_reg, hd14_reg, ↓reduceIte]; rfl
            have hmem_rel : readOutWordsAt seatsFrame.outBase d15.mem 1 = [t &&& ~~~(1#64 <<< a0.toNat)] ∧
                readEffectsAt seatsFrame.effectBase d15.mem 1 = [{ tag := 1#64, arg0 := a1, arg1 := 10#64, arg2 := 0#64 }] := by
              rw [hd15_mem', hd14_mem', hd13_mem', hd12_mem', hd11_mem', hd10_mem', hd9_mem', hd8_mem', hd7_mem', hd6_mem', hd5_mem']
              have hx17_10 : d10.getReg .x17 = 0x40008200#64 := by rw [hd10_reg, hd9_x17]; rfl
              have hx17_7 : d7.getReg .x17 = 0x40008200#64 := by rw [hd7_reg, hd6_x17]; rfl
              have hx14_7 : d7.getReg .x14 = a1 := by
                simp [hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hm8_reg, hm7_reg, hm6_reg, hm5_reg, hm4_reg, hm3_reg, hm2_reg, hm1_reg, hs1_x14]
              rw [hx17_10, hd9_x17, hx17_7, hd6_x17, hd4_x16, hd4_x5, hd6_x7, hx14_7, hd9_x7, MachineState.getReg_x0]
              exact seats_eff_mem_read d4.mem (t &&& ~~~(1#64 <<< a0.toNat)) 1#64 a1 10#64
            refine ⟨_, vd11, d15, hrun_tot, by rw [hd15_pc', hd14_x1]; rfl, ?_, by rw [hd15_x12]; decide,
              fun k hk => hvd11_m _ (hvd10_m _ (hvd8_m _ (hvd7_m _ (hvd5_out k hk)))),
              fun k hk => by
                rw [hd15_x12] at hk
                exact valid_four_dwords vd11 0x40008200#64
                  (fun j hj => hvd11_m _ (hvd10_m _ (hvd8_m _ (hvd7_e0 j hj))))
                  (fun j hj => hvd11_m _ (hvd10_m _ (hvd8_e1 j hj)))
                  (fun j hj => hvd11_m _ (hvd10_e2 j hj))
                  hvd11_e3 k hk,
              by change machineDomain gwSeatsSpec (readOutWordsAt seatsFrame.outBase d15.mem 1); rw [hmem_rel.1]; exact gwSeats_domain_of_one _, ?_⟩
            · rw [hd15_cost, hd14_cost, hd13_cost, hd12_cost, hd11_cost, hd10_cost, hd9_cost, hd8_cost, hd7_cost, hd6_cost, hd5_cost, hd4_cost, hd3_cost, hd2_cost, hd1_cost,
                  hm8_cost, hm7_cost, hm6_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost, hs1_cost, hs0_cost]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · change denoteMachineValid gwSeatsSpec [t] 1#64 a0 a1 a2
                { status := d15.getReg .x10, reply := d15.getReg .x11,
                  postState := readOutWordsAt seatsFrame.outBase d15.mem 1,
                  effects := readEffectsAt seatsFrame.effectBase d15.mem (d15.getReg .x12).toNat }
              rw [hd15_x10, hd15_x11, hd15_x12]
              have h1to : (1#64 : Word).toNat = 1 := rfl
              rw [h1to, hmem_rel.1, hmem_rel.2]
              exact seats_release_accept_valid t a0 a1 a2 hs_lt64 hbit
      · -- === unknown cmd (>= 2) -> reject ===
        have hne1 : (m2.getReg .x12 != m2.getReg .x7) = true := by rw [hm2_x12, hm2_x7]; simp [hcmd1]
        rw [hne1] at hbr42_raw; simp only [↓reduceIte] at hbr42_raw
        obtain ⟨m3, hm3, hm3_pc', hm3_code', _, hm3_cost, hm3_reg⟩ :=
          mk_cstep_pc codeReg seatsWriteRegion inReg (.BNE .x12 .x7 84#13) (by rw [hm2_code, hm2_pc]; exact hcode42) (by rw [hm2_pc]; decide) rfl rfl rfl hbr42_raw
        obtain ⟨vf, sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hvf_out, hsf_out, hsf_cost⟩ :=
          hrej m3 inReg (by rw [hm3_code', hm2_code]) (by rw [hm3_pc', hm2_pc]; rfl)
            (by simp [hm3_reg, hm2_reg, hm1_reg, hs1_x1])
            (by simp [hm3_reg, hm2_reg, hm1_reg, hs1_x5])
            (by simp [hm3_reg, hm2_reg, hm1_reg, hs1_x16])
        refine ⟨_, vf, sf,
          stepNConfined_trans hs1 (stepNConfined_trans hm1 (stepNConfined_trans hm2 (stepNConfined_trans hm3 hrf))),
          hsf_pc, ?_, by rw [hsf_x12]; decide, hvf_out,
          fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
          by change machineDomain gwSeatsSpec (readOutWordsAt seatsFrame.outBase sf.mem 1); rw [hsf_out]; exact gwSeats_domain_of_one t, ?_⟩
        · rw [hsf_cost, hm3_cost, hm2_cost, hm1_cost, hs1_cost, hs0_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        · change denoteMachineValid gwSeatsSpec [t] cmd a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt seatsFrame.outBase sf.mem 1, effects := readEffectsAt seatsFrame.effectBase sf.mem (sf.getReg .x12).toNat }
          rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
          exact seats_unknown_reject_valid t cmd a0 a1 a2 hcmd0 hcmd1

-- Memory helpers for gw_ledger (inBase = 0x40009000, outBase = 0x40009100, effectBase = 0x40009200)
private theorem readOutWordsAt_ledger (m : Word → BitVec 8) :
    readOutWordsAt 0x40009100#64 m 4 =
      [readDword m 0x40009100#64,
       readDword m 0x40009108#64,
       readDword m 0x40009110#64,
       readDword m 0x40009118#64] := rfl

private theorem readEffectsAt_ledger (m : Word → BitVec 8) :
    readEffectsAt 0x40009200#64 m 1 =
      [({ tag := readDword m 0x40009200#64,
          arg0 := readDword m 0x40009208#64,
          arg1 := readDword m 0x40009210#64,
          arg2 := readDword m 0x40009218#64 } : EffectRecord)] := rfl

private theorem ledger_copy_in_to_out (b0 b1 b2 b3 : Word) :
    let m0 := initMemWords 0x40009000#64 [b0, b1, b2, b3]
    let m1 := writeDword m0 (0x40009100#64 + BitVec.signExtend 64 0#12) b0
    let m2 := writeDword m1 (0x40009100#64 + BitVec.signExtend 64 8#12) b1
    let m3 := writeDword m2 (0x40009100#64 + BitVec.signExtend 64 16#12) b2
    let m4 := writeDword m3 (0x40009100#64 + BitVec.signExtend 64 24#12) b3
    readOutWordsAt 0x40009100#64 m4 4 = [b0, b1, b2, b3] ∧
    readDword m4 0x40009000#64 = b0 ∧
    readDword m4 0x40009010#64 = b2 ∧
    readDword m4 0x40009018#64 = b3 := by
  dsimp only
  have h0 : 0x40009100#64 + BitVec.signExtend 64 0#12 = 0x40009100#64 := rfl
  have h8 : 0x40009100#64 + BitVec.signExtend 64 8#12 = 0x40009108#64 := rfl
  have h16 : 0x40009100#64 + BitVec.signExtend 64 16#12 = 0x40009110#64 := rfl
  have h24 : 0x40009100#64 + BitVec.signExtend 64 24#12 = 0x40009118#64 := rfl
  rw [h0, h8, h16, h24]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readOutWordsAt_ledger]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 0 (by simp) (by simp)
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 2 (by simp) (by simp)
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 3 (by simp) (by simp)

private theorem ledger_eff_read (m : Word → BitVec 8) (buyer newB : Word) :
    let m1 := writeDword m 0x40009200#64 0#64
    let m2 := writeDword m1 0x40009208#64 buyer
    let m3 := writeDword m2 0x40009210#64 newB
    let m4 := writeDword m3 0x40009218#64 0#64
    readEffectsAt 0x40009200#64 m4 1 = [({ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 } : EffectRecord)] := by
  dsimp only
  rw [readEffectsAt_ledger]
  simp only [List.cons.injEq, EffectRecord.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        readDword_writeDword_same]
  · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
  · exact readDword_writeDword_same _ _ _

private theorem ledger_peel_eff (m : Word → BitVec 8) (buyer newB a : Word)
    (ha : a = 0x40009100#64 ∨ a = 0x40009108#64 ∨ a = 0x40009110#64 ∨ a = 0x40009118#64) :
    readDword (writeDword (writeDword (writeDword (writeDword m 0x40009200#64 0#64)
      0x40009208#64 buyer) 0x40009210#64 newB) 0x40009218#64 0#64) a = readDword m a := by
  rcases ha with rfl | rfl | rfl | rfl <;> (
    rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)])

private theorem ledger_commit_debit_mem_aux (m : Word → BitVec 8)
    (b0 b1 b2 b3 buyer newB newB1 addrB : Word)
    (hout : readOutWordsAt 0x40009100#64 m 4 = [b0, b1, b2, b3])
    (haddr : 0x40009100#64 + (buyer <<< 3) + BitVec.signExtend 64 0#12 = addrB)
    (hcases : (buyer = 0#64 ∧ addrB = 0x40009100#64) ∨
              (buyer = 2#64 ∧ addrB = 0x40009110#64) ∨
              (buyer = 3#64 ∧ addrB = 0x40009118#64)) :
    let m1 := writeDword m (0x40009100#64 + (buyer <<< 3) + BitVec.signExtend 64 0#12) newB
    let m2 := writeDword m1 (0x40009100#64 + BitVec.signExtend 64 8#12) newB1
    let m3 := writeDword m2 (0x40009200#64 + BitVec.signExtend 64 0#12) 0#64
    let m4 := writeDword m3 (0x40009200#64 + BitVec.signExtend 64 8#12) buyer
    let m5 := writeDword m4 (0x40009200#64 + BitVec.signExtend 64 16#12) newB
    let m6 := writeDword m5 (0x40009200#64 + BitVec.signExtend 64 24#12) 0#64
    readOutWordsAt 0x40009100#64 m6 4 = setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffectsAt 0x40009200#64 m6 1 = [{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }] := by
  dsimp only
  rw [readOutWordsAt_ledger] at hout
  simp only [List.cons.injEq, and_true] at hout
  obtain ⟨hmb0, _, hmb2, hmb3⟩ := hout
  have ho8 : 0x40009100#64 + BitVec.signExtend 64 8#12 = 0x40009108#64 := rfl
  have he0 : 0x40009200#64 + BitVec.signExtend 64 0#12 = 0x40009200#64 := rfl
  have he8 : 0x40009200#64 + BitVec.signExtend 64 8#12 = 0x40009208#64 := rfl
  have he16 : 0x40009200#64 + BitVec.signExtend 64 16#12 = 0x40009210#64 := rfl
  have he24 : 0x40009200#64 + BitVec.signExtend 64 24#12 = 0x40009218#64 := rfl
  rw [haddr, ho8, he0, he8, he16, he24]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ledger_eff_read _ _ _⟩
    rw [readOutWordsAt_ledger]
    simp only [setBal, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ledger_peel_eff _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inl rfl)), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, ledger_eff_read _ _ _⟩
    rw [readOutWordsAt_ledger]
    simp only [setBal, h20_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ledger_peel_eff _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inl rfl)), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, ledger_eff_read _ _ _⟩
    rw [readOutWordsAt_ledger]
    simp only [setBal, h30_ne, h32_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ledger_peel_eff _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inl rfl)), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]

private theorem ledger_commit_debit_mem (m : Word → BitVec 8)
    (b0 b1 b2 b3 buyer newB newB1 : Word)
    (hout : readOutWordsAt 0x40009100#64 m 4 = [b0, b1, b2, b3])
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) :
    let m1 := writeDword m (0x40009100#64 + (buyer <<< 3) + BitVec.signExtend 64 0#12) newB
    let m2 := writeDword m1 (0x40009100#64 + BitVec.signExtend 64 8#12) newB1
    let m3 := writeDword m2 (0x40009200#64 + BitVec.signExtend 64 0#12) 0#64
    let m4 := writeDword m3 (0x40009200#64 + BitVec.signExtend 64 8#12) buyer
    let m5 := writeDword m4 (0x40009200#64 + BitVec.signExtend 64 16#12) newB
    let m6 := writeDword m5 (0x40009200#64 + BitVec.signExtend 64 24#12) 0#64
    readOutWordsAt 0x40009100#64 m6 4 = setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffectsAt 0x40009200#64 m6 1 = [{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }] := by
  rcases hb with rfl | rfl | rfl
  · exact ledger_commit_debit_mem_aux m b0 b1 b2 b3 0#64 newB newB1 0x40009100#64 hout rfl (Or.inl ⟨rfl, rfl⟩)
  · exact ledger_commit_debit_mem_aux m b0 b1 b2 b3 2#64 newB newB1 0x40009110#64 hout rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact ledger_commit_debit_mem_aux m b0 b1 b2 b3 3#64 newB newB1 0x40009118#64 hout rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem ledger_commit_refund_mem_aux (m : Word → BitVec 8)
    (b0 b1 b2 b3 buyer newB newB1 addrB : Word)
    (hout : readOutWordsAt 0x40009100#64 m 4 = [b0, b1, b2, b3])
    (haddr : 0x40009100#64 + (buyer <<< 3) + BitVec.signExtend 64 0#12 = addrB)
    (hcases : (buyer = 0#64 ∧ addrB = 0x40009100#64) ∨
              (buyer = 2#64 ∧ addrB = 0x40009110#64) ∨
              (buyer = 3#64 ∧ addrB = 0x40009118#64)) :
    let m1 := writeDword m (0x40009100#64 + BitVec.signExtend 64 8#12) newB1
    let m2 := writeDword m1 (0x40009100#64 + (buyer <<< 3) + BitVec.signExtend 64 0#12) newB
    let m3 := writeDword m2 (0x40009200#64 + BitVec.signExtend 64 0#12) 0#64
    let m4 := writeDword m3 (0x40009200#64 + BitVec.signExtend 64 8#12) buyer
    let m5 := writeDword m4 (0x40009200#64 + BitVec.signExtend 64 16#12) newB
    let m6 := writeDword m5 (0x40009200#64 + BitVec.signExtend 64 24#12) 0#64
    readOutWordsAt 0x40009100#64 m6 4 = setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffectsAt 0x40009200#64 m6 1 = [{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }] := by
  dsimp only
  rw [readOutWordsAt_ledger] at hout
  simp only [List.cons.injEq, and_true] at hout
  obtain ⟨hmb0, _, hmb2, hmb3⟩ := hout
  have ho8 : 0x40009100#64 + BitVec.signExtend 64 8#12 = 0x40009108#64 := rfl
  have he0 : 0x40009200#64 + BitVec.signExtend 64 0#12 = 0x40009200#64 := rfl
  have he8 : 0x40009200#64 + BitVec.signExtend 64 8#12 = 0x40009208#64 := rfl
  have he16 : 0x40009200#64 + BitVec.signExtend 64 16#12 = 0x40009210#64 := rfl
  have he24 : 0x40009200#64 + BitVec.signExtend 64 24#12 = 0x40009218#64 := rfl
  rw [haddr, ho8, he0, he8, he16, he24]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ledger_eff_read _ _ _⟩
    rw [readOutWordsAt_ledger]
    simp only [setBal, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ledger_peel_eff _ _ _ _ (Or.inl rfl), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, ledger_eff_read _ _ _⟩
    rw [readOutWordsAt_ledger]
    simp only [setBal, h20_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ledger_peel_eff _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb3
  · refine ⟨?_, ledger_eff_read _ _ _⟩
    rw [readOutWordsAt_ledger]
    simp only [setBal, h30_ne, h32_ne, ↓reduceIte, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ledger_peel_eff _ _ _ _ (Or.inl rfl), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb0
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inl rfl)), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hmb2
    · rw [ledger_peel_eff _ _ _ _ (Or.inr (Or.inr (Or.inr rfl))), readDword_writeDword_same]

private theorem ledger_commit_refund_mem (m : Word → BitVec 8)
    (b0 b1 b2 b3 buyer newB newB1 : Word)
    (hout : readOutWordsAt 0x40009100#64 m 4 = [b0, b1, b2, b3])
    (hb : buyer = 0#64 ∨ buyer = 2#64 ∨ buyer = 3#64) :
    let m1 := writeDword m (0x40009100#64 + BitVec.signExtend 64 8#12) newB1
    let m2 := writeDword m1 (0x40009100#64 + (buyer <<< 3) + BitVec.signExtend 64 0#12) newB
    let m3 := writeDword m2 (0x40009200#64 + BitVec.signExtend 64 0#12) 0#64
    let m4 := writeDword m3 (0x40009200#64 + BitVec.signExtend 64 8#12) buyer
    let m5 := writeDword m4 (0x40009200#64 + BitVec.signExtend 64 16#12) newB
    let m6 := writeDword m5 (0x40009200#64 + BitVec.signExtend 64 24#12) 0#64
    readOutWordsAt 0x40009100#64 m6 4 = setBal b0 b1 b2 b3 buyer newB newB1 ∧
    readEffectsAt 0x40009200#64 m6 1 = [{ tag := 0#64, arg0 := buyer, arg1 := newB, arg2 := 0#64 }] := by
  rcases hb with rfl | rfl | rfl
  · exact ledger_commit_refund_mem_aux m b0 b1 b2 b3 0#64 newB newB1 0x40009100#64 hout rfl (Or.inl ⟨rfl, rfl⟩)
  · exact ledger_commit_refund_mem_aux m b0 b1 b2 b3 2#64 newB newB1 0x40009110#64 hout rfl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact ledger_commit_refund_mem_aux m b0 b1 b2 b3 3#64 newB newB1 0x40009118#64 hout rfl (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem gw_ledger_contract :
    WrelaCore.Constitution.RelocatableContract ledgerFrame gwLedgerSpec gwLedgerWords gwLedgerBound ledgerWriteRegion := by
  refine relocatableContract_of_allBase (by decide) (by decide) (by decide) gwLedgerWords_allBase fun st cmd a0 a1 a2 hdom => ?_
  have hlen4 : st.length = 4 := hdom.1
  match st with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen4
  | [b0, b1, b2, b3] =>
    dsimp only
    let codeReg := inAddrRange ledgerFrame.codeBase (4 * gwLedgerWords.length)
    let inReg := inAddrRange ledgerFrame.inBase 32
    let s0 := initMachineStateAtFrame ledgerFrame gwLedgerWords [b0, b1, b2, b3] cmd a0 a1 a2
    have hcode0  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
    have hcode1  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 1  _ (.LD   .x6  .x10 8#12) rfl rfl (by decide)
    have hcode2  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 2  _ (.LD   .x7  .x10 16#12) rfl rfl (by decide)
    have hcode3  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 3  _ (.LD   .x28 .x10 24#12) rfl rfl (by decide)
    have hcode4  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 4  _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
    have hcode5  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 5  _ (.SD   .x16 .x6  8#12) rfl rfl (by decide)
    have hcode6  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 6  _ (.SD   .x16 .x7  16#12) rfl rfl (by decide)
    have hcode7  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 7  _ (.SD   .x16 .x28 24#12) rfl rfl (by decide)
    have hcode8  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 8  _ (.ADDI .x29 .x0  4#12) rfl rfl (by decide)
    have hcode9  := fetch_at_base ledgerFrame.codeBase gwLedgerWords 9  _ (.BGEU .x13 .x29 140#13) rfl rfl (by decide)
    have hcode10 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 10 _ (.ADDI .x29 .x0  1#12) rfl rfl (by decide)
    have hcode11 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 11 _ (.BEQ  .x13 .x29 132#13) rfl rfl (by decide)
    have hcode12 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 12 _ (.SLLI .x28 .x13 3#6) rfl rfl (by decide)
    have hcode13 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 13 _ (.ADD  .x30 .x10 .x28) rfl rfl (by decide)
    have hcode14 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 14 _ (.LD   .x5  .x30 0#12) rfl rfl (by decide)
    have hcode15 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 15 _ (.ADD  .x31 .x16 .x28) rfl rfl (by decide)
    have hcode16 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 16 _ (.BNE  .x12 .x0  56#13) rfl rfl (by decide)
    have hcode17 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 17 _ (.BLTU .x5  .x14 108#13) rfl rfl (by decide)
    have hcode18 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 18 _ (.ADD  .x7  .x6  .x14) rfl rfl (by decide)
    have hcode19 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 19 _ (.BLTU .x7  .x6  100#13) rfl rfl (by decide)
    have hcode20 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 20 _ (.SUB  .x11 .x5  .x14) rfl rfl (by decide)
    have hcode21 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 21 _ (.SD   .x31 .x11 0#12) rfl rfl (by decide)
    have hcode22 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 22 _ (.SD   .x16 .x7  8#12) rfl rfl (by decide)
    have hcode23 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 23 _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
    have hcode24 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 24 _ (.SD   .x17 .x13 8#12) rfl rfl (by decide)
    have hcode25 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 25 _ (.SD   .x17 .x11 16#12) rfl rfl (by decide)
    have hcode26 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 26 _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
    have hcode27 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 27 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
    have hcode28 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 28 _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
    have hcode29 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 29 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
    have hcode30 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 30 _ (.BNE  .x12 .x29 56#13) rfl rfl (by decide)
    have hcode31 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 31 _ (.BLTU .x6  .x14 52#13) rfl rfl (by decide)
    have hcode32 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 32 _ (.ADD  .x11 .x5  .x14) rfl rfl (by decide)
    have hcode33 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 33 _ (.BLTU .x11 .x5  44#13) rfl rfl (by decide)
    have hcode34 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 34 _ (.SUB  .x7  .x6  .x14) rfl rfl (by decide)
    have hcode35 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 35 _ (.SD   .x16 .x7  8#12) rfl rfl (by decide)
    have hcode36 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 36 _ (.SD   .x31 .x11 0#12) rfl rfl (by decide)
    have hcode37 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 37 _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
    have hcode38 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 38 _ (.SD   .x17 .x13 8#12) rfl rfl (by decide)
    have hcode39 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 39 _ (.SD   .x17 .x11 16#12) rfl rfl (by decide)
    have hcode40 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 40 _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
    have hcode41 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 41 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
    have hcode42 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 42 _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
    have hcode43 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 43 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
    have hcode44 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 44 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
    have hcode45 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 45 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
    have hcode46 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 46 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
    have hcode47 := fetch_at_base ledgerFrame.codeBase gwLedgerWords 47 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)

    -- Confined reject helper (words 44..47, pc = ledgerFrame.codeBase + 176#64)
    have hrej : ∀ (s : MachineState) (v : Word → Bool),
        s.code = loadWords ledgerFrame.codeBase gwLedgerWords →
        s.pc = ledgerFrame.codeBase + 176#64 →
        s.getReg .x1 = ledgerFrame.haltAddr →
        readOutWordsAt ledgerFrame.outBase s.mem 4 = [b0, b1, b2, b3] →
        ∃ s', StepNConfined codeReg ledgerWriteRegion 4 v s v s' ∧
          s'.pc = ledgerFrame.haltAddr ∧
          s'.getReg .x10 = 1#64 ∧
          s'.getReg .x11 = 0#64 ∧
          s'.getReg .x12 = 0#64 ∧
          readOutWordsAt ledgerFrame.outBase s'.mem 4 = [b0, b1, b2, b3] ∧
          s'.cost = s.cost + { alu := 3, mem := 0, branch := 1, mulDiv := 0 } := by
      intro s v hsc hpc hx1 hout
      obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
        cstep_ADDI codeReg ledgerWriteRegion v s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hcode44) (by rw [hpc]; decide) (by decide)
      have hr1_pc : r1.pc = ledgerFrame.codeBase + 180#64 := by rw [hr1_pc', hpc]; rfl
      obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
        cstep_ADDI codeReg ledgerWriteRegion v r1 .x11 .x0 0#12 (by rw [hr1_code', hsc, hr1_pc]; exact hcode45) (by rw [hr1_pc]; decide) (by decide)
      have hr2_pc : r2.pc = ledgerFrame.codeBase + 184#64 := by rw [hr2_pc', hr1_pc]; rfl
      obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
        cstep_ADDI codeReg ledgerWriteRegion v r2 .x12 .x0 0#12 (by rw [hr2_code', hr1_code', hsc, hr2_pc]; exact hcode46) (by rw [hr2_pc]; decide) (by decide)
      have hr3_pc : r3.pc = ledgerFrame.codeBase + 188#64 := by rw [hr3_pc', hr2_pc]; rfl
      have hr3_x1 : r3.getReg .x1 = ledgerFrame.haltAddr := by simp [hr3_reg, hr2_reg, hr1_reg, hx1]
      obtain ⟨r4, hr4, hr4_pc', _, hr4_mem', hr4_cost, hr4_reg⟩ :=
        cstep_JALR_x0 codeReg ledgerWriteRegion v r3 .x1 0#12 (by rw [hr3_code', hr2_code', hr1_code', hsc, hr3_pc]; exact hcode47) (by rw [hr3_pc]; decide) (by rw [hr3_x1]; rfl)
      refine ⟨r4,
        stepNConfined_trans hr1 (stepNConfined_trans hr2 (stepNConfined_trans hr3 hr4)),
        by rw [hr4_pc', hr3_x1]; rfl,
        by simp only [hr4_reg, hr3_reg, hr2_reg, hr1_reg, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
        by simp only [hr4_reg, hr3_reg, ↓reduceIte]; rfl,
        by rw [hr4_mem', hr3_mem', hr2_mem', hr1_mem']; exact hout,
        by rw [hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩

    -- === Words 0..7: copy in[0..3] -> out[0..3] ===
    have hs0_pc : s0.pc = ledgerFrame.codeBase := rfl
    have hs0_cost : s0.cost = CostVec.zero := rfl
    obtain ⟨p1, hp1, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
      mk_cstep_LD codeReg ledgerWriteRegion inReg
        (by simp only [s0, initMachineStateAtFrame_code, initMachineStateAtFrame_pc]; exact hcode0)
        (by rw [hs0_pc]; decide)
        (by rw [show s0.getReg .x10 + BitVec.signExtend 64 0#12 = 0x40009000#64 from rfl]; exact inAddrRange_dword 0x40009000#64 32 0x40009000#64 (by decide) (by decide) (by decide))
        (by decide)
        (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineStateAtFrame_code, initMachineStateAtFrame_pc]; exact hcode0) (by rw [show s0.getReg .x10 = 0x40009000#64 from rfl]; decide))
    have hp1_pc : p1.pc = ledgerFrame.codeBase + 4#64 := by rw [hp1_pc']; rfl
    have hp1_x10 : p1.getReg .x10 = 0x40009000#64 := by rw [hp1_reg]; rfl
    have hp1_x5 : p1.getReg .x5 = b0 := by
      rw [hp1_reg]; simp only [↓reduceIte, s0, initMachineStateAtFrame_mem, initMachineStateAtFrame_x10]
      exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 0 (by simp) (by simp)
    obtain ⟨p2, hp2, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
      mk_cstep_LD codeReg ledgerWriteRegion inReg
        (by rw [hp1_code', hp1_pc]; exact hcode1) (by rw [hp1_pc]; decide)
        (by rw [show p1.getReg .x10 + BitVec.signExtend 64 8#12 = 0x40009008#64 by rw [hp1_x10]; rfl]; exact inAddrRange_dword 0x40009000#64 32 0x40009008#64 (by decide) (by decide) (by decide))
        (by decide)
        (step_LD p1 .x6 .x10 8#12 (by rw [hp1_code', hp1_pc]; exact hcode1) (by rw [hp1_x10]; decide))
    have hp2_pc : p2.pc = ledgerFrame.codeBase + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
    have hp2_x10 : p2.getReg .x10 = 0x40009000#64 := by simp [hp2_reg, hp1_x10]
    have hp2_x6 : p2.getReg .x6 = b1 := by
      rw [hp2_reg]; simp only [↓reduceIte, hp1_mem', hp1_x10, s0, initMachineStateAtFrame_mem]
      exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 1 (by simp) (by simp)
    obtain ⟨p3, hp3, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
      mk_cstep_LD codeReg ledgerWriteRegion inReg
        (by rw [hp2_code', hp1_code', hp2_pc]; exact hcode2) (by rw [hp2_pc]; decide)
        (by rw [show p2.getReg .x10 + BitVec.signExtend 64 16#12 = 0x40009010#64 by rw [hp2_x10]; rfl]; exact inAddrRange_dword 0x40009000#64 32 0x40009010#64 (by decide) (by decide) (by decide))
        (by decide)
        (step_LD p2 .x7 .x10 16#12 (by rw [hp2_code', hp1_code', hp2_pc]; exact hcode2) (by rw [hp2_x10]; decide))
    have hp3_pc : p3.pc = ledgerFrame.codeBase + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
    have hp3_x10 : p3.getReg .x10 = 0x40009000#64 := by simp [hp3_reg, hp2_x10]
    have hp3_x7 : p3.getReg .x7 = b2 := by
      rw [hp3_reg]; simp only [↓reduceIte, hp2_mem', hp1_mem', hp2_x10, s0, initMachineStateAtFrame_mem]
      exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 2 (by simp) (by simp)
    obtain ⟨p4, hp4, hp4_pc', hp4_code', hp4_mem', hp4_cost, hp4_reg⟩ :=
      mk_cstep_LD codeReg ledgerWriteRegion inReg
        (by rw [hp3_code', hp2_code', hp1_code', hp3_pc]; exact hcode3) (by rw [hp3_pc]; decide)
        (by rw [show p3.getReg .x10 + BitVec.signExtend 64 24#12 = 0x40009018#64 by rw [hp3_x10]; rfl]; exact inAddrRange_dword 0x40009000#64 32 0x40009018#64 (by decide) (by decide) (by decide))
        (by decide)
        (step_LD p3 .x28 .x10 24#12 (by rw [hp3_code', hp2_code', hp1_code', hp3_pc]; exact hcode3) (by rw [hp3_x10]; decide))
    have hp4_pc : p4.pc = ledgerFrame.codeBase + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
    have hp4_x16 : p4.getReg .x16 = 0x40009100#64 := by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
    have hp4_x28 : p4.getReg .x28 = b3 := by
      rw [hp4_reg]; simp only [↓reduceIte, hp3_mem', hp2_mem', hp1_mem', hp3_x10, s0, initMachineStateAtFrame_mem]
      exact readDword_initMemWords 0x40009000#64 [b0, b1, b2, b3] 3 (by simp) (by simp)
    obtain ⟨p5, vp5, hp5, hp5_pc', hp5_code', hp5_mem', hp5_cost, hp5_reg, hvp5_m, hvp5_o0⟩ :=
      mk_cstep_SD codeReg ledgerWriteRegion inReg
        (by rw [hp4_code', hp3_code', hp2_code', hp1_code', hp4_pc]; exact hcode4) (by rw [hp4_pc]; decide)
        (by rw [hp4_x16]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009100#64 (by decide) (by decide) (by decide))
        (step_SD p4 .x16 .x5 0#12 (by rw [hp4_code', hp3_code', hp2_code', hp1_code', hp4_pc]; exact hcode4) (by rw [hp4_x16]; decide))
    have hp5_pc : p5.pc = ledgerFrame.codeBase + 20#64 := by rw [hp5_pc', hp4_pc]; rfl
    obtain ⟨p6, vp6, hp6, hp6_pc', hp6_code', hp6_mem', hp6_cost, hp6_reg, hvp6_m, hvp6_o1⟩ :=
      mk_cstep_SD codeReg ledgerWriteRegion vp5
        (by rw [hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp5_pc]; exact hcode5) (by rw [hp5_pc]; decide)
        (by rw [hp5_reg, hp4_x16]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009108#64 (by decide) (by decide) (by decide))
        (step_SD p5 .x16 .x6 8#12 (by rw [hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp5_pc]; exact hcode5) (by rw [hp5_reg, hp4_x16]; decide))
    have hp6_pc : p6.pc = ledgerFrame.codeBase + 24#64 := by rw [hp6_pc', hp5_pc]; rfl
    obtain ⟨p7, vp7, hp7, hp7_pc', hp7_code', hp7_mem', hp7_cost, hp7_reg, hvp7_m, hvp7_o2⟩ :=
      mk_cstep_SD codeReg ledgerWriteRegion vp6
        (by rw [hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp6_pc]; exact hcode6) (by rw [hp6_pc]; decide)
        (by rw [hp6_reg, hp5_reg, hp4_x16]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009110#64 (by decide) (by decide) (by decide))
        (step_SD p6 .x16 .x7 16#12 (by rw [hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp6_pc]; exact hcode6) (by rw [hp6_reg, hp5_reg, hp4_x16]; decide))
    have hp7_pc : p7.pc = ledgerFrame.codeBase + 28#64 := by rw [hp7_pc', hp6_pc]; rfl
    obtain ⟨p8, vp8, hp8, hp8_pc', hp8_code', hp8_mem', hp8_cost, hp8_reg, hvp8_m, hvp8_o3⟩ :=
      mk_cstep_SD codeReg ledgerWriteRegion vp7
        (by rw [hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp7_pc]; exact hcode7) (by rw [hp7_pc]; decide)
        (by rw [hp7_reg, hp6_reg, hp5_reg, hp4_x16]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009118#64 (by decide) (by decide) (by decide))
        (step_SD p7 .x16 .x28 24#12 (by rw [hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp7_pc]; exact hcode7) (by rw [hp7_reg, hp6_reg, hp5_reg, hp4_x16]; decide))
    have hp8_pc : p8.pc = ledgerFrame.codeBase + 32#64 := by rw [hp8_pc', hp7_pc]; rfl
    have hp8_code : p8.code = loadWords ledgerFrame.codeBase gwLedgerWords := by
      rw [hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code']; rfl
    have hp8_cost' : p8.cost = { alu := 0, mem := 8, branch := 0, mulDiv := 0 } := by
      rw [hp8_cost, hp7_cost, hp6_cost, hp5_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost, hs0_cost]; rfl
    have hvp8_in : ∀ a, inReg a = true → vp8 a = true := fun a ha => hvp8_m _ (hvp7_m _ (hvp6_m _ (hvp5_m _ ha)))
    have hvp8_out : ∀ k : Nat, k < 32 → vp8 (ledgerFrame.outBase + BitVec.ofNat 64 k) = true :=
      valid_four_dwords vp8 0x40009100#64
        (fun j hj => hvp8_m _ (hvp7_m _ (hvp6_m _ (hvp5_o0 j hj))))
        (fun j hj => hvp8_m _ (hvp7_m _ (hvp6_o1 j hj)))
        (fun j hj => hvp8_m _ (hvp7_o2 j hj))
        hvp8_o3
    have hrun_p8 : StepNConfined codeReg ledgerWriteRegion 8 inReg s0 vp8 p8 :=
      stepNConfined_trans hp1 (stepNConfined_trans hp2 (stepNConfined_trans hp3 (stepNConfined_trans hp4
        (stepNConfined_trans hp5 (stepNConfined_trans hp6 (stepNConfined_trans hp7 hp8))))))
    have hp8_mem_props : readOutWordsAt 0x40009100#64 p8.mem 4 = [b0, b1, b2, b3] ∧
        readDword p8.mem 0x40009000#64 = b0 ∧ readDword p8.mem 0x40009010#64 = b2 ∧ readDword p8.mem 0x40009018#64 = b3 := by
      rw [hp8_mem', hp7_mem', hp6_mem', hp5_mem', hp4_mem', hp3_mem', hp2_mem', hp1_mem']
      have hx16_7 : p7.getReg .x16 = 0x40009100#64 := by rw [hp7_reg, hp6_reg, hp5_reg, hp4_x16]
      have hx16_6 : p6.getReg .x16 = 0x40009100#64 := by rw [hp6_reg, hp5_reg, hp4_x16]
      have hx16_5 : p5.getReg .x16 = 0x40009100#64 := by rw [hp5_reg, hp4_x16]
      have hx5_4 : p4.getReg .x5 = b0 := by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x5]
      have hx6_5 : p5.getReg .x6 = b1 := by simp [hp5_reg, hp4_reg, hp3_reg, hp2_x6]
      have hx7_6 : p6.getReg .x7 = b2 := by simp [hp6_reg, hp5_reg, hp4_reg, hp3_x7]
      have hx28_7 : p7.getReg .x28 = b3 := by simp [hp7_reg, hp6_reg, hp5_reg, hp4_x28]
      rw [hx16_7, hx16_6, hx16_5, hp4_x16, hx5_4, hx6_5, hx7_6, hx28_7]
      exact ledger_copy_in_to_out b0 b1 b2 b3
    have hp8_x1 : p8.getReg .x1 = ledgerFrame.haltAddr := by simp [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
    have hp8_x6 : p8.getReg .x6 = b1 := by simp [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_x6]
    have hp8_x10 : p8.getReg .x10 = 0x40009000#64 := by simp [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_x10]
    have hp8_x12 : p8.getReg .x12 = cmd := by simp [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
    have hp8_x13 : p8.getReg .x13 = a0 := by simp [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
    have hp8_x14 : p8.getReg .x14 = a1 := by simp [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, s0]
    have hp8_x16 : p8.getReg .x16 = 0x40009100#64 := by rw [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_x16]
    have hp8_x17 : p8.getReg .x17 = 0x40009200#64 := by simp only [hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl

    -- Helper for any early rejection (buyer >= 4 or buyer == 1) valid across all cmd
    have h_bad_buyer_valid : ∀ (hbad : BitVec.ult a0 4#64 = false ∨ a0 = 1#64),
        denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] cmd a0 a1 a2 (machineReject [b0, b1, b2, b3]) := by
      intro hbad
      by_cases hc0 : cmd = 0#64
      · subst hc0; exact ledger_debit_reject_valid b0 b1 b2 b3 a0 a1 a2 (by rcases hbad with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
      · by_cases hc1 : cmd = 1#64
        · subst hc1; exact ledger_refund_reject_valid b0 b1 b2 b3 a0 a1 a2 (by rcases hbad with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        · exact ledger_unknown_reject_valid b0 b1 b2 b3 cmd a0 a1 a2 hc0 hc1

    -- Word 8: ADDI x29, x0, 4
    obtain ⟨k1, hk1, hk1_pc', hk1_code', hk1_mem', hk1_cost, hk1_reg⟩ :=
      cstep_ADDI codeReg ledgerWriteRegion vp8 p8 .x29 .x0 4#12 (by rw [hp8_code, hp8_pc]; exact hcode8) (by rw [hp8_pc]; decide) (by decide)
    have hk1_pc : k1.pc = ledgerFrame.codeBase + 36#64 := by rw [hk1_pc', hp8_pc]; rfl
    have hk1_code : k1.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk1_code', hp8_code]
    have hk1_x13 : k1.getReg .x13 = a0 := by simp [hk1_reg, hp8_x13]
    have hk1_x29 : k1.getReg .x29 = 4#64 := by rw [hk1_reg]; rfl
    -- Word 9: BGEU x13, x29, reject (140)
    have hbr9_raw := step_BGEU k1 .x13 .x29 140#13 (by rw [hk1_code, hk1_pc]; exact hcode9) (by decide) (fun _ => by rw [hk1_pc]; rfl)
    cases hlt4 : BitVec.ult a0 4#64 with
    | false =>
      have hge : (!BitVec.ult (k1.getReg .x13) (k1.getReg .x29)) = true := by rw [hk1_x13, hk1_x29, hlt4]; rfl
      rw [hge] at hbr9_raw; simp only [↓reduceIte] at hbr9_raw
      obtain ⟨k2, hk2, hk2_pc', hk2_code', hk2_mem', hk2_cost, hk2_reg⟩ :=
        mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BGEU .x13 .x29 140#13) (by rw [hk1_code, hk1_pc]; exact hcode9) (by rw [hk1_pc]; decide) rfl rfl rfl hbr9_raw
      obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
        hrej k2 vp8 (by rw [hk2_code', hk1_code]) (by rw [hk2_pc', hk1_pc]; rfl)
          (by simp [hk2_reg, hk1_reg, hp8_x1]) (by rw [hk2_mem', hk1_mem']; exact hp8_mem_props.1)
      refine ⟨_, vp8, sf,
        stepNConfined_trans hrun_p8 (stepNConfined_trans hk1 (stepNConfined_trans hk2 hrf)),
        hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
        fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
        by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
      · rw [hsf_cost, hk2_cost, hk1_cost, hp8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] cmd a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
        rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
        exact h_bad_buyer_valid (Or.inl hlt4)
    | true =>
      have hge : (!BitVec.ult (k1.getReg .x13) (k1.getReg .x29)) = false := by rw [hk1_x13, hk1_x29, hlt4]; rfl
      rw [hge] at hbr9_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr9_raw
      obtain ⟨k2, hk2, hk2_pc', hk2_code', hk2_mem', hk2_cost, hk2_reg⟩ :=
        mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BGEU .x13 .x29 140#13) (by rw [hk1_code, hk1_pc]; exact hcode9) (by rw [hk1_pc]; decide) rfl rfl rfl hbr9_raw
      have hk2_pc : k2.pc = ledgerFrame.codeBase + 40#64 := by rw [hk2_pc', hk1_pc]; rfl
      have hk2_code : k2.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk2_code', hk1_code]
      -- Word 10: ADDI x29, x0, 1
      obtain ⟨k3, hk3, hk3_pc', hk3_code', hk3_mem', hk3_cost, hk3_reg⟩ :=
        cstep_ADDI codeReg ledgerWriteRegion vp8 k2 .x29 .x0 1#12 (by rw [hk2_code, hk2_pc]; exact hcode10) (by rw [hk2_pc]; decide) (by decide)
      have hk3_pc : k3.pc = ledgerFrame.codeBase + 44#64 := by rw [hk3_pc', hk2_pc]; rfl
      have hk3_code : k3.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk3_code', hk2_code]
      have hk3_x13 : k3.getReg .x13 = a0 := by simp [hk3_reg, hk2_reg, hk1_x13]
      have hk3_x29 : k3.getReg .x29 = 1#64 := by rw [hk3_reg]; rfl
      -- Word 11: BEQ x13, x29, reject (132)
      have hbr11_raw := step_BEQ k3 .x13 .x29 132#13 (by rw [hk3_code, hk3_pc]; exact hcode11) (by decide) (fun _ => by rw [hk3_pc]; rfl)
      by_cases ha01 : a0 = 1#64
      · have heq1 : (k3.getReg .x13 == k3.getReg .x29) = true := by rw [hk3_x13, hk3_x29, ha01]; rfl
        rw [heq1] at hbr11_raw; simp only [↓reduceIte] at hbr11_raw
        obtain ⟨k4, hk4, hk4_pc', hk4_code', hk4_mem', hk4_cost, hk4_reg⟩ :=
          mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BEQ .x13 .x29 132#13) (by rw [hk3_code, hk3_pc]; exact hcode11) (by rw [hk3_pc]; decide) rfl rfl rfl hbr11_raw
        obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
          hrej k4 vp8 (by rw [hk4_code', hk3_code]) (by rw [hk4_pc', hk3_pc]; rfl)
            (by simp [hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x1]) (by rw [hk4_mem', hk3_mem', hk2_mem', hk1_mem']; exact hp8_mem_props.1)
        refine ⟨_, vp8, sf,
          stepNConfined_trans hrun_p8 (stepNConfined_trans hk1 (stepNConfined_trans hk2 (stepNConfined_trans hk3 (stepNConfined_trans hk4 hrf)))),
          hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
          fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
          by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
        · rw [hsf_cost, hk4_cost, hk3_cost, hk2_cost, hk1_cost, hp8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] cmd a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
          rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
          exact h_bad_buyer_valid (Or.inr ha01)
      · have heq1 : (k3.getReg .x13 == k3.getReg .x29) = false := by rw [hk3_x13, hk3_x29]; simp [ha01]
        rw [heq1] at hbr11_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr11_raw
        obtain ⟨k4, hk4, hk4_pc', hk4_code', hk4_mem', hk4_cost, hk4_reg⟩ :=
          mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BEQ .x13 .x29 132#13) (by rw [hk3_code, hk3_pc]; exact hcode11) (by rw [hk3_pc]; decide) rfl rfl rfl hbr11_raw
        have hk4_pc : k4.pc = ledgerFrame.codeBase + 48#64 := by rw [hk4_pc', hk3_pc]; rfl
        have hk4_code : k4.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk4_code', hk3_code]
        have hb_cases : a0 = 0#64 ∨ a0 = 2#64 ∨ a0 = 3#64 := buyer_cases a0 hlt4 ha01
        -- Words 12..15: SLLI x28, ADD x30, LD x5, ADD x31
        obtain ⟨k5, hk5, hk5_pc', hk5_code', hk5_mem', hk5_cost, hk5_reg⟩ :=
          cstep_SLLI codeReg ledgerWriteRegion vp8 k4 .x28 .x13 3#6 (by rw [hk4_code, hk4_pc]; exact hcode12) (by rw [hk4_pc]; decide) (by decide)
        have hk5_pc : k5.pc = ledgerFrame.codeBase + 52#64 := by rw [hk5_pc', hk4_pc]; rfl
        have hk5_code : k5.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk5_code', hk4_code]
        have hk5_x28 : k5.getReg .x28 = a0 <<< 3 := by rw [hk5_reg]; simp [hk4_reg, hk3_x13]
        obtain ⟨k6, hk6, hk6_pc', hk6_code', hk6_mem', hk6_cost, hk6_reg⟩ :=
          cstep_ADD codeReg ledgerWriteRegion vp8 k5 .x30 .x10 .x28 (by rw [hk5_code, hk5_pc]; exact hcode13) (by rw [hk5_pc]; decide) (by decide)
        have hk6_pc : k6.pc = ledgerFrame.codeBase + 56#64 := by rw [hk6_pc', hk5_pc]; rfl
        have hk6_code : k6.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk6_code', hk5_code]
        have hk6_x30 : k6.getReg .x30 = 0x40009000#64 + (a0 <<< 3) := by
          rw [hk6_reg]; simp only [↓reduceIte, hk5_x28]
          simp [hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x10]
        have hvalid_inb : isValidAlignedAddr (k6.getReg .x30 + BitVec.signExtend 64 0#12) 8 = true := by
          rw [hk6_x30]; rcases hb_cases with rfl | rfl | rfl <;> decide
        have hread_inb : ∀ k : Nat, k < 8 → vp8 (k6.getReg .x30 + BitVec.signExtend 64 0#12 + BitVec.ofNat 64 k) = true := by
          intro k hk; apply hvp8_in; rw [hk6_x30]
          rcases hb_cases with rfl | rfl | rfl
          · exact inAddrRange_dword 0x40009000#64 32 0x40009000#64 (by decide) (by decide) (by decide) k hk
          · exact inAddrRange_dword 0x40009000#64 32 0x40009010#64 (by decide) (by decide) (by decide) k hk
          · exact inAddrRange_dword 0x40009000#64 32 0x40009018#64 (by decide) (by decide) (by decide) k hk
        obtain ⟨k7, hk7, hk7_pc', hk7_code', hk7_mem', hk7_cost, hk7_reg⟩ :=
          mk_cstep_LD codeReg ledgerWriteRegion vp8 (by rw [hk6_code, hk6_pc]; exact hcode14) (by rw [hk6_pc]; decide) hread_inb (by decide)
            (step_LD k6 .x5 .x30 0#12 (by rw [hk6_code, hk6_pc]; exact hcode14) hvalid_inb)
        have hk7_pc : k7.pc = ledgerFrame.codeBase + 60#64 := by rw [hk7_pc', hk6_pc]; rfl
        have hk7_code : k7.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk7_code', hk6_code]
        have hk7_x5 : k7.getReg .x5 = balAt b0 b1 b2 b3 a0 := by
          rw [hk7_reg]; simp only [↓reduceIte, hk6_x30, hk6_mem', hk5_mem', hk4_mem', hk3_mem', hk2_mem', hk1_mem']
          rcases hb_cases with rfl | rfl | rfl
          · exact hp8_mem_props.2.1
          · exact hp8_mem_props.2.2.1
          · exact hp8_mem_props.2.2.2
        obtain ⟨k8, hk8, hk8_pc', hk8_code', hk8_mem', hk8_cost, hk8_reg⟩ :=
          cstep_ADD codeReg ledgerWriteRegion vp8 k7 .x31 .x16 .x28 (by rw [hk7_code, hk7_pc]; exact hcode15) (by rw [hk7_pc]; decide) (by decide)
        have hk8_pc : k8.pc = ledgerFrame.codeBase + 64#64 := by rw [hk8_pc', hk7_pc]; rfl
        have hk8_code : k8.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hk8_code', hk7_code]
        have hk8_mem : k8.mem = p8.mem := by rw [hk8_mem', hk7_mem', hk6_mem', hk5_mem', hk4_mem', hk3_mem', hk2_mem', hk1_mem']
        have hk8_cost' : k8.cost = { alu := 5, mem := 9, branch := 2, mulDiv := 0 } := by
          rw [hk8_cost, hk7_cost, hk6_cost, hk5_cost, hk4_cost, hk3_cost, hk2_cost, hk1_cost, hp8_cost']; rfl
        have hrun_k8 : StepNConfined codeReg ledgerWriteRegion 16 inReg s0 vp8 k8 :=
          stepNConfined_trans hrun_p8 (stepNConfined_trans hk1 (stepNConfined_trans hk2 (stepNConfined_trans hk3
            (stepNConfined_trans hk4 (stepNConfined_trans hk5 (stepNConfined_trans hk6 (stepNConfined_trans hk7 hk8)))))))
        have hk8_x1 : k8.getReg .x1 = ledgerFrame.haltAddr := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x1]
        have hk8_x5 : k8.getReg .x5 = balAt b0 b1 b2 b3 a0 := by simp [hk8_reg, hk7_x5]
        have hk8_x6 : k8.getReg .x6 = b1 := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x6]
        have hk8_x12 : k8.getReg .x12 = cmd := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x12]
        have hk8_x13 : k8.getReg .x13 = a0 := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_x13]
        have hk8_x14 : k8.getReg .x14 = a1 := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x14]
        have hk8_x16 : k8.getReg .x16 = 0x40009100#64 := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x16]
        have hk8_x17 : k8.getReg .x17 = 0x40009200#64 := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x17]
        have hk8_x29 : k8.getReg .x29 = 1#64 := by simp [hk8_reg, hk7_reg, hk6_reg, hk5_reg, hk4_reg, hk3_x29]
        have hk8_x31 : k8.getReg .x31 = 0x40009100#64 + (a0 <<< 3) := by
          rw [hk8_reg]; simp only [↓reduceIte, hk7_reg, hk6_reg, reduceCtorEq, hk5_x28]
          simp [hk5_reg, hk4_reg, hk3_reg, hk2_reg, hk1_reg, hp8_x16]
        have hvalid_outb : isValidAlignedAddr (0x40009100#64 + (a0 <<< 3) + BitVec.signExtend 64 0#12) 8 = true := by
          rcases hb_cases with rfl | rfl | rfl <;> decide
        have hwrite_outb : ∀ k : Nat, k < 8 → ledgerWriteRegion (0x40009100#64 + (a0 <<< 3) + BitVec.signExtend 64 0#12 + BitVec.ofNat 64 k) = true := by
          rcases hb_cases with rfl | rfl | rfl
          · exact inAddrRange_dword 0x40009100#64 0x300 0x40009100#64 (by decide) (by decide) (by decide)
          · exact inAddrRange_dword 0x40009100#64 0x300 0x40009110#64 (by decide) (by decide) (by decide)
          · exact inAddrRange_dword 0x40009100#64 0x300 0x40009118#64 (by decide) (by decide) (by decide)
        -- Word 16: BNE x12, x0, chk_ref (56)
        have hbr16_raw := step_BNE k8 .x12 .x0 56#13 (by rw [hk8_code, hk8_pc]; exact hcode16) (by decide) (fun _ => by rw [hk8_pc]; rfl)
        by_cases hcmd0 : cmd = 0#64
        · -- === debit_to_treasury (cmd == 0) ===
          subst hcmd0
          have hne0 : (k8.getReg .x12 != k8.getReg .x0) = false := by rw [hk8_x12]; rfl
          rw [hne0] at hbr16_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr16_raw
          obtain ⟨d1, hd1, hd1_pc', hd1_code', hd1_mem', hd1_cost, hd1_reg⟩ :=
            mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BNE .x12 .x0 56#13) (by rw [hk8_code, hk8_pc]; exact hcode16) (by rw [hk8_pc]; decide) rfl rfl rfl hbr16_raw
          have hd1_pc : d1.pc = ledgerFrame.codeBase + 68#64 := by rw [hd1_pc', hk8_pc]; rfl
          have hd1_code : d1.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hd1_code', hk8_code]
          -- Word 17: BLTU x5, x14, reject (108)
          have hbr17_raw := step_BLTU d1 .x5 .x14 108#13 (by rw [hd1_code, hd1_pc]; exact hcode17) (by decide) (fun _ => by rw [hd1_pc]; rfl)
          cases hinsuff : BitVec.ult (balAt b0 b1 b2 b3 a0) a1 with
          | true =>
            have hlt : BitVec.ult (d1.getReg .x5) (d1.getReg .x14) = true := by rw [hd1_reg, hd1_reg, hk8_x5, hk8_x14, hinsuff]
            rw [hlt] at hbr17_raw; simp only [↓reduceIte] at hbr17_raw
            obtain ⟨d2, hd2, hd2_pc', hd2_code', hd2_mem', hd2_cost, hd2_reg⟩ :=
              mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x5 .x14 108#13) (by rw [hd1_code, hd1_pc]; exact hcode17) (by rw [hd1_pc]; decide) rfl rfl rfl hbr17_raw
            obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
              hrej d2 vp8 (by rw [hd2_code', hd1_code]) (by rw [hd2_pc', hd1_pc]; rfl)
                (by simp [hd2_reg, hd1_reg, hk8_x1]) (by rw [hd2_mem', hd1_mem', hk8_mem]; exact hp8_mem_props.1)
            refine ⟨_, vp8, sf,
              stepNConfined_trans hrun_k8 (stepNConfined_trans hd1 (stepNConfined_trans hd2 hrf)),
              hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
              fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
              by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
            · rw [hsf_cost, hd2_cost, hd1_cost, hk8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 0#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
              rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
              exact ledger_debit_reject_valid b0 b1 b2 b3 a0 a1 a2 (Or.inr (Or.inr ⟨hb_cases, Or.inl hinsuff⟩))
          | false =>
            have hlt : BitVec.ult (d1.getReg .x5) (d1.getReg .x14) = false := by rw [hd1_reg, hd1_reg, hk8_x5, hk8_x14, hinsuff]
            rw [hlt] at hbr17_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr17_raw
            obtain ⟨d2, hd2, hd2_pc', hd2_code', hd2_mem', hd2_cost, hd2_reg⟩ :=
              mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x5 .x14 108#13) (by rw [hd1_code, hd1_pc]; exact hcode17) (by rw [hd1_pc]; decide) rfl rfl rfl hbr17_raw
            have hd2_pc : d2.pc = ledgerFrame.codeBase + 72#64 := by rw [hd2_pc', hd1_pc]; rfl
            have hd2_code : d2.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hd2_code', hd1_code]
            -- Word 18: ADD x7, x6, x14
            obtain ⟨d3, hd3, hd3_pc', hd3_code', hd3_mem', hd3_cost, hd3_reg⟩ :=
              cstep_ADD codeReg ledgerWriteRegion vp8 d2 .x7 .x6 .x14 (by rw [hd2_code, hd2_pc]; exact hcode18) (by rw [hd2_pc]; decide) (by decide)
            have hd3_pc : d3.pc = ledgerFrame.codeBase + 76#64 := by rw [hd3_pc', hd2_pc]; rfl
            have hd3_code : d3.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hd3_code', hd2_code]
            have hd3_x6 : d3.getReg .x6 = b1 := by simp [hd3_reg, hd2_reg, hd1_reg, hk8_x6]
            have hd3_x7 : d3.getReg .x7 = b1 + a1 := by rw [hd3_reg]; simp [hd2_reg, hd1_reg, hk8_x6, hk8_x14]
            -- Word 19: BLTU x7, x6, reject (100)
            have hbr19_raw := step_BLTU d3 .x7 .x6 100#13 (by rw [hd3_code, hd3_pc]; exact hcode19) (by decide) (fun _ => by rw [hd3_pc]; rfl)
            cases hovf : BitVec.ult (b1 + a1) b1 with
            | true =>
              have hlt' : BitVec.ult (d3.getReg .x7) (d3.getReg .x6) = true := by rw [hd3_x7, hd3_x6, hovf]
              rw [hlt'] at hbr19_raw; simp only [↓reduceIte] at hbr19_raw
              obtain ⟨d4, hd4, hd4_pc', hd4_code', hd4_mem', hd4_cost, hd4_reg⟩ :=
                mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x7 .x6 100#13) (by rw [hd3_code, hd3_pc]; exact hcode19) (by rw [hd3_pc]; decide) rfl rfl rfl hbr19_raw
              obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                hrej d4 vp8 (by rw [hd4_code', hd3_code]) (by rw [hd4_pc', hd3_pc]; rfl)
                  (by simp [hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x1]) (by rw [hd4_mem', hd3_mem', hd2_mem', hd1_mem', hk8_mem]; exact hp8_mem_props.1)
              refine ⟨_, vp8, sf,
                stepNConfined_trans hrun_k8 (stepNConfined_trans hd1 (stepNConfined_trans hd2 (stepNConfined_trans hd3 (stepNConfined_trans hd4 hrf)))),
                hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
                fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
                by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
              · rw [hsf_cost, hd4_cost, hd3_cost, hd2_cost, hd1_cost, hk8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
              · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 0#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
                rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                exact ledger_debit_reject_valid b0 b1 b2 b3 a0 a1 a2 (Or.inr (Or.inr ⟨hb_cases, Or.inr hovf⟩))
            | false =>
              have hlt' : BitVec.ult (d3.getReg .x7) (d3.getReg .x6) = false := by rw [hd3_x7, hd3_x6, hovf]
              rw [hlt'] at hbr19_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr19_raw
              obtain ⟨d4, hd4, hd4_pc', hd4_code', hd4_mem', hd4_cost, hd4_reg⟩ :=
                mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x7 .x6 100#13) (by rw [hd3_code, hd3_pc]; exact hcode19) (by rw [hd3_pc]; decide) rfl rfl rfl hbr19_raw
              have hd4_pc : d4.pc = ledgerFrame.codeBase + 80#64 := by rw [hd4_pc', hd3_pc]; rfl
              have hd4_code : d4.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hd4_code', hd3_code]
              -- Commit debit (words 20..29)
              obtain ⟨d5, hd5, hd5_pc', hd5_code', hd5_mem', hd5_cost, hd5_reg⟩ :=
                cstep_SUB codeReg ledgerWriteRegion vp8 d4 .x11 .x5 .x14 (by rw [hd4_code, hd4_pc]; exact hcode20) (by rw [hd4_pc]; decide) (by decide)
              have hd5_pc : d5.pc = ledgerFrame.codeBase + 84#64 := by rw [hd5_pc', hd4_pc]; rfl
              have hd5_x11 : d5.getReg .x11 = balAt b0 b1 b2 b3 a0 - a1 := by
                rw [hd5_reg]; simp [hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x5, hk8_x14]
              have hd5_x31 : d5.getReg .x31 = 0x40009100#64 + (a0 <<< 3) := by
                simp [hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x31]
              have hd5_x16 : d5.getReg .x16 = 0x40009100#64 := by
                simp [hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x16]
              have hd5_x17 : d5.getReg .x17 = 0x40009200#64 := by
                simp [hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x17]
              obtain ⟨d6, vd6, hd6, hd6_pc', hd6_code', hd6_mem', hd6_cost, hd6_reg, hvd6_m, _⟩ :=
                mk_cstep_SD codeReg ledgerWriteRegion vp8 (by rw [hd5_code', hd4_code, hd5_pc]; exact hcode21) (by rw [hd5_pc]; decide)
                  (by rw [hd5_x31]) hwrite_outb
                  (step_SD d5 .x31 .x11 0#12 (by rw [hd5_code', hd4_code, hd5_pc]; exact hcode21) (by rw [hd5_x31]; exact hvalid_outb))
              have hd6_pc : d6.pc = ledgerFrame.codeBase + 88#64 := by rw [hd6_pc', hd5_pc]; rfl
              obtain ⟨d7, vd7, hd7, hd7_pc', hd7_code', hd7_mem', hd7_cost, hd7_reg, hvd7_m, _⟩ :=
                mk_cstep_SD codeReg ledgerWriteRegion vd6 (by rw [hd6_code', hd5_code', hd4_code, hd6_pc]; exact hcode22) (by rw [hd6_pc]; decide)
                  (by rw [hd6_reg, hd5_x16]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009108#64 (by decide) (by decide) (by decide))
                  (step_SD d6 .x16 .x7 8#12 (by rw [hd6_code', hd5_code', hd4_code, hd6_pc]; exact hcode22) (by rw [hd6_reg, hd5_x16]; decide))
              have hd7_pc : d7.pc = ledgerFrame.codeBase + 92#64 := by rw [hd7_pc', hd6_pc]; rfl
              obtain ⟨d8, vd8, hd8, hd8_pc', hd8_code', hd8_mem', hd8_cost, hd8_reg, hvd8_m, hvd8_e0⟩ :=
                mk_cstep_SD codeReg ledgerWriteRegion vd7 (by rw [hd7_code', hd6_code', hd5_code', hd4_code, hd7_pc]; exact hcode23) (by rw [hd7_pc]; decide)
                  (by rw [hd7_reg, hd6_reg, hd5_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009200#64 (by decide) (by decide) (by decide))
                  (step_SD d7 .x17 .x0 0#12 (by rw [hd7_code', hd6_code', hd5_code', hd4_code, hd7_pc]; exact hcode23) (by rw [hd7_reg, hd6_reg, hd5_x17]; decide))
              have hd8_pc : d8.pc = ledgerFrame.codeBase + 96#64 := by rw [hd8_pc', hd7_pc]; rfl
              obtain ⟨d9, vd9, hd9, hd9_pc', hd9_code', hd9_mem', hd9_cost, hd9_reg, hvd9_m, hvd9_e1⟩ :=
                mk_cstep_SD codeReg ledgerWriteRegion vd8 (by rw [hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd8_pc]; exact hcode24) (by rw [hd8_pc]; decide)
                  (by rw [hd8_reg, hd7_reg, hd6_reg, hd5_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009208#64 (by decide) (by decide) (by decide))
                  (step_SD d8 .x17 .x13 8#12 (by rw [hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd8_pc]; exact hcode24) (by rw [hd8_reg, hd7_reg, hd6_reg, hd5_x17]; decide))
              have hd9_pc : d9.pc = ledgerFrame.codeBase + 100#64 := by rw [hd9_pc', hd8_pc]; rfl
              obtain ⟨d10, vd10, hd10, hd10_pc', hd10_code', hd10_mem', hd10_cost, hd10_reg, hvd10_m, hvd10_e2⟩ :=
                mk_cstep_SD codeReg ledgerWriteRegion vd9 (by rw [hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd9_pc]; exact hcode25) (by rw [hd9_pc]; decide)
                  (by rw [hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009210#64 (by decide) (by decide) (by decide))
                  (step_SD d9 .x17 .x11 16#12 (by rw [hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd9_pc]; exact hcode25) (by rw [hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x17]; decide))
              have hd10_pc : d10.pc = ledgerFrame.codeBase + 104#64 := by rw [hd10_pc', hd9_pc]; rfl
              obtain ⟨d11, vd11, hd11, hd11_pc', hd11_code', hd11_mem', hd11_cost, hd11_reg, hvd11_m, hvd11_e3⟩ :=
                mk_cstep_SD codeReg ledgerWriteRegion vd10 (by rw [hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd10_pc]; exact hcode26) (by rw [hd10_pc]; decide)
                  (by rw [hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009218#64 (by decide) (by decide) (by decide))
                  (step_SD d10 .x17 .x0 24#12 (by rw [hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd10_pc]; exact hcode26) (by rw [hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x17]; decide))
              have hd11_pc : d11.pc = ledgerFrame.codeBase + 108#64 := by rw [hd11_pc', hd10_pc]; rfl
              obtain ⟨d12, hd12, hd12_pc', hd12_code', hd12_mem', hd12_cost, hd12_reg⟩ :=
                cstep_ADDI codeReg ledgerWriteRegion vd11 d11 .x10 .x0 0#12 (by rw [hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd11_pc]; exact hcode27) (by rw [hd11_pc]; decide) (by decide)
              have hd12_pc : d12.pc = ledgerFrame.codeBase + 112#64 := by rw [hd12_pc', hd11_pc]; rfl
              obtain ⟨d13, hd13, hd13_pc', hd13_code', hd13_mem', hd13_cost, hd13_reg⟩ :=
                cstep_ADDI codeReg ledgerWriteRegion vd11 d12 .x12 .x0 1#12 (by rw [hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd12_pc]; exact hcode28) (by rw [hd12_pc]; decide) (by decide)
              have hd13_pc : d13.pc = ledgerFrame.codeBase + 116#64 := by rw [hd13_pc', hd12_pc]; rfl
              have hd13_x1 : d13.getReg .x1 = ledgerFrame.haltAddr := by
                simp [hd13_reg, hd12_reg, hd11_reg, hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x1]
              obtain ⟨d14, hd14, hd14_pc', _, hd14_mem', hd14_cost, hd14_reg⟩ :=
                cstep_JALR_x0 codeReg ledgerWriteRegion vd11 d13 .x1 0#12 (by rw [hd13_code', hd12_code', hd11_code', hd10_code', hd9_code', hd8_code', hd7_code', hd6_code', hd5_code', hd4_code, hd13_pc]; exact hcode29) (by rw [hd13_pc]; decide) (by rw [hd13_x1]; rfl)
              have hrun_tot :=
                stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                  (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                    (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans hrun_k8 hd1) hd2) hd3) hd4) hd5) hd6) hd7) hd8) hd9) hd10) hd11) hd12) hd13) hd14
              have hd14_x10 : d14.getReg .x10 = 0#64 := by simp only [hd14_reg, hd13_reg, hd12_reg, reduceCtorEq, ↓reduceIte]; rfl
              have hd14_x11 : d14.getReg .x11 = balAt b0 b1 b2 b3 a0 - a1 := by
                simp only [hd14_reg, hd13_reg, hd12_reg, hd11_reg, hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, reduceCtorEq, ↓reduceIte, hd5_x11]
              have hd14_x12 : d14.getReg .x12 = 1#64 := by simp only [hd14_reg, hd13_reg, ↓reduceIte]; rfl
              have hmem_deb : readOutWordsAt 0x40009100#64 d14.mem 4 = setBal b0 b1 b2 b3 a0 (balAt b0 b1 b2 b3 a0 - a1) (b1 + a1) ∧
                  readEffectsAt 0x40009200#64 d14.mem 1 = [{ tag := 0#64, arg0 := a0, arg1 := balAt b0 b1 b2 b3 a0 - a1, arg2 := 0#64 }] := by
                rw [hd14_mem', hd13_mem', hd12_mem', hd11_mem', hd10_mem', hd9_mem', hd8_mem', hd7_mem', hd6_mem', hd5_mem', hd4_mem', hd3_mem', hd2_mem', hd1_mem', hk8_mem]
                have hx16_6 : d6.getReg .x16 = 0x40009100#64 := by rw [hd6_reg, hd5_x16]
                have hx7_6 : d6.getReg .x7 = b1 + a1 := by simp [hd6_reg, hd5_reg, hd4_reg, hd3_x7]
                have hx17_7 : d7.getReg .x17 = 0x40009200#64 := by rw [hd7_reg, hd6_reg, hd5_x17]
                have hx17_8 : d8.getReg .x17 = 0x40009200#64 := by rw [hd8_reg, hd7_reg, hd6_reg, hd5_x17]
                have hx17_9 : d9.getReg .x17 = 0x40009200#64 := by rw [hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x17]
                have hx17_10 : d10.getReg .x17 = 0x40009200#64 := by rw [hd10_reg, hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x17]
                have hx13_8 : d8.getReg .x13 = a0 := by simp [hd8_reg, hd7_reg, hd6_reg, hd5_reg, hd4_reg, hd3_reg, hd2_reg, hd1_reg, hk8_x13]
                have hx11_9 : d9.getReg .x11 = balAt b0 b1 b2 b3 a0 - a1 := by simp [hd9_reg, hd8_reg, hd7_reg, hd6_reg, hd5_x11]
                rw [hx17_10, hx17_9, hx17_8, hx17_7, hx16_6, hd5_x31, hd5_x11, hx7_6, hx13_8, hx11_9, MachineState.getReg_x0]
                exact ledger_commit_debit_mem p8.mem b0 b1 b2 b3 a0 (balAt b0 b1 b2 b3 a0 - a1) (b1 + a1) hp8_mem_props.1 hb_cases
              have hsuff : BitVec.ule a1 (balAt b0 b1 b2 b3 a0) = true := by
                simp only [BitVec.ult, decide_eq_false_iff_not] at hinsuff
                simp only [BitVec.ule, decide_eq_true_eq]; omega
              have hnoovf : BitVec.ule b1 (b1 + a1) = true := by
                simp only [BitVec.ult, decide_eq_false_iff_not] at hovf
                simp only [BitVec.ule, decide_eq_true_eq]; omega
              refine ⟨_, vd11, d14, hrun_tot, by rw [hd14_pc', hd13_x1]; rfl, ?_, by rw [hd14_x12]; decide,
                fun k hk => hvd11_m _ (hvd10_m _ (hvd9_m _ (hvd8_m _ (hvd7_m _ (hvd6_m _ (hvp8_out k hk)))))),
                fun k hk => by
                  rw [hd14_x12] at hk
                  exact valid_four_dwords vd11 0x40009200#64
                    (fun j hj => hvd11_m _ (hvd10_m _ (hvd9_m _ (hvd8_e0 j hj))))
                    (fun j hj => hvd11_m _ (hvd10_m _ (hvd9_e1 j hj)))
                    (fun j hj => hvd11_m _ (hvd10_e2 j hj))
                    hvd11_e3 k hk,
                by change machineDomain gwLedgerSpec (readOutWordsAt 0x40009100#64 d14.mem 4); rw [hmem_deb.1]; rcases hb_cases with rfl | rfl | rfl <;> exact gwLedger_domain_of_four _ _ _ _, ?_⟩
              · rw [hd14_cost, hd13_cost, hd12_cost, hd11_cost, hd10_cost, hd9_cost, hd8_cost, hd7_cost, hd6_cost, hd5_cost, hd4_cost, hd3_cost, hd2_cost, hd1_cost, hk8_cost']
                refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
              · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 0#64 a0 a1 a2
                  { status := d14.getReg .x10, reply := d14.getReg .x11,
                    postState := readOutWordsAt 0x40009100#64 d14.mem 4,
                    effects := readEffectsAt 0x40009200#64 d14.mem (d14.getReg .x12).toNat }
                rw [hd14_x10, hd14_x11, hd14_x12]
                have h1to : (1#64 : Word).toNat = 1 := rfl
                rw [h1to, hmem_deb.1, hmem_deb.2]
                exact ledger_debit_accept_valid b0 b1 b2 b3 a0 a1 a2 hb_cases hsuff hnoovf
        · -- === cmd != 0: chk_ref (word 30, ledgerFrame.codeBase + 120#64) ===
          have hne0 : (k8.getReg .x12 != k8.getReg .x0) = true := by rw [hk8_x12]; simp [hcmd0]
          rw [hne0] at hbr16_raw; simp only [↓reduceIte] at hbr16_raw
          obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
            mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BNE .x12 .x0 56#13) (by rw [hk8_code, hk8_pc]; exact hcode16) (by rw [hk8_pc]; decide) rfl rfl rfl hbr16_raw
          have hr1_pc : r1.pc = ledgerFrame.codeBase + 120#64 := by rw [hr1_pc', hk8_pc]; rfl
          have hr1_code : r1.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hr1_code', hk8_code]
          -- Word 30: BNE x12, x29, reject (56)
          have hbr30_raw := step_BNE r1 .x12 .x29 56#13 (by rw [hr1_code, hr1_pc]; exact hcode30) (by decide) (fun _ => by rw [hr1_pc]; rfl)
          by_cases hcmd1 : cmd = 1#64
          · -- === refund_from_treasury (cmd == 1) ===
            subst hcmd1
            have hne1 : (r1.getReg .x12 != r1.getReg .x29) = false := by rw [hr1_reg, hr1_reg, hk8_x12, hk8_x29]; rfl
            rw [hne1] at hbr30_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr30_raw
            obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
              mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BNE .x12 .x29 56#13) (by rw [hr1_code, hr1_pc]; exact hcode30) (by rw [hr1_pc]; decide) rfl rfl rfl hbr30_raw
            have hr2_pc : r2.pc = ledgerFrame.codeBase + 124#64 := by rw [hr2_pc', hr1_pc]; rfl
            have hr2_code : r2.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hr2_code', hr1_code]
            -- Word 31: BLTU x6, x14, reject (52)
            have hbr31_raw := step_BLTU r2 .x6 .x14 52#13 (by rw [hr2_code, hr2_pc]; exact hcode31) (by decide) (fun _ => by rw [hr2_pc]; rfl)
            cases hinsuff : BitVec.ult b1 a1 with
            | true =>
              have hlt : BitVec.ult (r2.getReg .x6) (r2.getReg .x14) = true := by rw [hr2_reg, hr2_reg, hr1_reg, hr1_reg, hk8_x6, hk8_x14, hinsuff]
              rw [hlt] at hbr31_raw; simp only [↓reduceIte] at hbr31_raw
              obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
                mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x6 .x14 52#13) (by rw [hr2_code, hr2_pc]; exact hcode31) (by rw [hr2_pc]; decide) rfl rfl rfl hbr31_raw
              obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                hrej r3 vp8 (by rw [hr3_code', hr2_code]) (by rw [hr3_pc', hr2_pc]; rfl)
                  (by simp [hr3_reg, hr2_reg, hr1_reg, hk8_x1]) (by rw [hr3_mem', hr2_mem', hr1_mem', hk8_mem]; exact hp8_mem_props.1)
              refine ⟨_, vp8, sf,
                stepNConfined_trans hrun_k8 (stepNConfined_trans hr1 (stepNConfined_trans hr2 (stepNConfined_trans hr3 hrf))),
                hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
                fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
                by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
              · rw [hsf_cost, hr3_cost, hr2_cost, hr1_cost, hk8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
              · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 1#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
                rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                exact ledger_refund_reject_valid b0 b1 b2 b3 a0 a1 a2 (Or.inr (Or.inr ⟨hb_cases, Or.inl hinsuff⟩))
            | false =>
              have hlt : BitVec.ult (r2.getReg .x6) (r2.getReg .x14) = false := by rw [hr2_reg, hr2_reg, hr1_reg, hr1_reg, hk8_x6, hk8_x14, hinsuff]
              rw [hlt] at hbr31_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr31_raw
              obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
                mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x6 .x14 52#13) (by rw [hr2_code, hr2_pc]; exact hcode31) (by rw [hr2_pc]; decide) rfl rfl rfl hbr31_raw
              have hr3_pc : r3.pc = ledgerFrame.codeBase + 128#64 := by rw [hr3_pc', hr2_pc]; rfl
              have hr3_code : r3.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hr3_code', hr2_code]
              -- Word 32: ADD x11, x5, x14
              obtain ⟨r4, hr4, hr4_pc', hr4_code', hr4_mem', hr4_cost, hr4_reg⟩ :=
                cstep_ADD codeReg ledgerWriteRegion vp8 r3 .x11 .x5 .x14 (by rw [hr3_code, hr3_pc]; exact hcode32) (by rw [hr3_pc]; decide) (by decide)
              have hr4_pc : r4.pc = ledgerFrame.codeBase + 132#64 := by rw [hr4_pc', hr3_pc]; rfl
              have hr4_code : r4.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hr4_code', hr3_code]
              have hr4_x5 : r4.getReg .x5 = balAt b0 b1 b2 b3 a0 := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x5]
              have hr4_x11 : r4.getReg .x11 = balAt b0 b1 b2 b3 a0 + a1 := by rw [hr4_reg]; simp [hr3_reg, hr2_reg, hr1_reg, hk8_x5, hk8_x14]
              -- Word 33: BLTU x11, x5, reject (44)
              have hbr33_raw := step_BLTU r4 .x11 .x5 44#13 (by rw [hr4_code, hr4_pc]; exact hcode33) (by decide) (fun _ => by rw [hr4_pc]; rfl)
              cases hovf : BitVec.ult (balAt b0 b1 b2 b3 a0 + a1) (balAt b0 b1 b2 b3 a0) with
              | true =>
                have hlt' : BitVec.ult (r4.getReg .x11) (r4.getReg .x5) = true := by rw [hr4_x11, hr4_x5, hovf]
                rw [hlt'] at hbr33_raw; simp only [↓reduceIte] at hbr33_raw
                obtain ⟨r5, hr5, hr5_pc', hr5_code', hr5_mem', hr5_cost, hr5_reg⟩ :=
                  mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x11 .x5 44#13) (by rw [hr4_code, hr4_pc]; exact hcode33) (by rw [hr4_pc]; decide) rfl rfl rfl hbr33_raw
                obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
                  hrej r5 vp8 (by rw [hr5_code', hr4_code]) (by rw [hr5_pc', hr4_pc]; rfl)
                    (by simp [hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x1]) (by rw [hr5_mem', hr4_mem', hr3_mem', hr2_mem', hr1_mem', hk8_mem]; exact hp8_mem_props.1)
                refine ⟨_, vp8, sf,
                  stepNConfined_trans hrun_k8 (stepNConfined_trans hr1 (stepNConfined_trans hr2 (stepNConfined_trans hr3 (stepNConfined_trans hr4 (stepNConfined_trans hr5 hrf))))),
                  hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
                  fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
                  by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
                · rw [hsf_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hk8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
                · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 1#64 a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
                  rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
                  exact ledger_refund_reject_valid b0 b1 b2 b3 a0 a1 a2 (Or.inr (Or.inr ⟨hb_cases, Or.inr hovf⟩))
              | false =>
                have hlt' : BitVec.ult (r4.getReg .x11) (r4.getReg .x5) = false := by rw [hr4_x11, hr4_x5, hovf]
                rw [hlt'] at hbr33_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr33_raw
                obtain ⟨r5, hr5, hr5_pc', hr5_code', hr5_mem', hr5_cost, hr5_reg⟩ :=
                  mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BLTU .x11 .x5 44#13) (by rw [hr4_code, hr4_pc]; exact hcode33) (by rw [hr4_pc]; decide) rfl rfl rfl hbr33_raw
                have hr5_pc : r5.pc = ledgerFrame.codeBase + 136#64 := by rw [hr5_pc', hr4_pc]; rfl
                have hr5_code : r5.code = loadWords ledgerFrame.codeBase gwLedgerWords := by rw [hr5_code', hr4_code]
                -- Commit refund (words 34..43)
                obtain ⟨r6, hr6, hr6_pc', hr6_code', hr6_mem', hr6_cost, hr6_reg⟩ :=
                  cstep_SUB codeReg ledgerWriteRegion vp8 r5 .x7 .x6 .x14 (by rw [hr5_code, hr5_pc]; exact hcode34) (by rw [hr5_pc]; decide) (by decide)
                have hr6_pc : r6.pc = ledgerFrame.codeBase + 140#64 := by rw [hr6_pc', hr5_pc]; rfl
                have hr6_x7 : r6.getReg .x7 = b1 - a1 := by
                  rw [hr6_reg]; simp [hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x6, hk8_x14]
                have hr6_x16 : r6.getReg .x16 = 0x40009100#64 := by
                  simp [hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x16]
                have hr6_x31 : r6.getReg .x31 = 0x40009100#64 + (a0 <<< 3) := by
                  simp [hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x31]
                have hr6_x17 : r6.getReg .x17 = 0x40009200#64 := by
                  simp [hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x17]
                obtain ⟨r7, vr7, hr7, hr7_pc', hr7_code', hr7_mem', hr7_cost, hr7_reg, hvr7_m, _⟩ :=
                  mk_cstep_SD codeReg ledgerWriteRegion vp8 (by rw [hr6_code', hr5_code, hr6_pc]; exact hcode35) (by rw [hr6_pc]; decide)
                    (by rw [hr6_x16]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009108#64 (by decide) (by decide) (by decide))
                    (step_SD r6 .x16 .x7 8#12 (by rw [hr6_code', hr5_code, hr6_pc]; exact hcode35) (by rw [hr6_x16]; decide))
                have hr7_pc : r7.pc = ledgerFrame.codeBase + 144#64 := by rw [hr7_pc', hr6_pc]; rfl
                obtain ⟨r8, vr8, hr8, hr8_pc', hr8_code', hr8_mem', hr8_cost, hr8_reg, hvr8_m, _⟩ :=
                  mk_cstep_SD codeReg ledgerWriteRegion vr7 (by rw [hr7_code', hr6_code', hr5_code, hr7_pc]; exact hcode36) (by rw [hr7_pc]; decide)
                    (by rw [hr7_reg, hr6_x31]) hwrite_outb
                    (step_SD r7 .x31 .x11 0#12 (by rw [hr7_code', hr6_code', hr5_code, hr7_pc]; exact hcode36) (by rw [hr7_reg, hr6_x31]; exact hvalid_outb))
                have hr8_pc : r8.pc = ledgerFrame.codeBase + 148#64 := by rw [hr8_pc', hr7_pc]; rfl
                obtain ⟨r9, vr9, hr9, hr9_pc', hr9_code', hr9_mem', hr9_cost, hr9_reg, hvr9_m, hvr9_e0⟩ :=
                  mk_cstep_SD codeReg ledgerWriteRegion vr8 (by rw [hr8_code', hr7_code', hr6_code', hr5_code, hr8_pc]; exact hcode37) (by rw [hr8_pc]; decide)
                    (by rw [hr8_reg, hr7_reg, hr6_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009200#64 (by decide) (by decide) (by decide))
                    (step_SD r8 .x17 .x0 0#12 (by rw [hr8_code', hr7_code', hr6_code', hr5_code, hr8_pc]; exact hcode37) (by rw [hr8_reg, hr7_reg, hr6_x17]; decide))
                have hr9_pc : r9.pc = ledgerFrame.codeBase + 152#64 := by rw [hr9_pc', hr8_pc]; rfl
                obtain ⟨r10, vr10, hr10, hr10_pc', hr10_code', hr10_mem', hr10_cost, hr10_reg, hvr10_m, hvr10_e1⟩ :=
                  mk_cstep_SD codeReg ledgerWriteRegion vr9 (by rw [hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr9_pc]; exact hcode38) (by rw [hr9_pc]; decide)
                    (by rw [hr9_reg, hr8_reg, hr7_reg, hr6_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009208#64 (by decide) (by decide) (by decide))
                    (step_SD r9 .x17 .x13 8#12 (by rw [hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr9_pc]; exact hcode38) (by rw [hr9_reg, hr8_reg, hr7_reg, hr6_x17]; decide))
                have hr10_pc : r10.pc = ledgerFrame.codeBase + 156#64 := by rw [hr10_pc', hr9_pc]; rfl
                obtain ⟨r11, vr11, hr11, hr11_pc', hr11_code', hr11_mem', hr11_cost, hr11_reg, hvr11_m, hvr11_e2⟩ :=
                  mk_cstep_SD codeReg ledgerWriteRegion vr10 (by rw [hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr10_pc]; exact hcode39) (by rw [hr10_pc]; decide)
                    (by rw [hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009210#64 (by decide) (by decide) (by decide))
                    (step_SD r10 .x17 .x11 16#12 (by rw [hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr10_pc]; exact hcode39) (by rw [hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_x17]; decide))
                have hr11_pc : r11.pc = ledgerFrame.codeBase + 160#64 := by rw [hr11_pc', hr10_pc]; rfl
                obtain ⟨r12, vr12, hr12, hr12_pc', hr12_code', hr12_mem', hr12_cost, hr12_reg, hvr12_m, hvr12_e3⟩ :=
                  mk_cstep_SD codeReg ledgerWriteRegion vr11 (by rw [hr11_code', hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr11_pc]; exact hcode40) (by rw [hr11_pc]; decide)
                    (by rw [hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_x17]; rfl) (inAddrRange_dword 0x40009100#64 0x300 0x40009218#64 (by decide) (by decide) (by decide))
                    (step_SD r11 .x17 .x0 24#12 (by rw [hr11_code', hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr11_pc]; exact hcode40) (by rw [hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_x17]; decide))
                have hr12_pc : r12.pc = ledgerFrame.codeBase + 164#64 := by rw [hr12_pc', hr11_pc]; rfl
                obtain ⟨r13, hr13, hr13_pc', hr13_code', hr13_mem', hr13_cost, hr13_reg⟩ :=
                  cstep_ADDI codeReg ledgerWriteRegion vr12 r12 .x10 .x0 0#12 (by rw [hr12_code', hr11_code', hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr12_pc]; exact hcode41) (by rw [hr12_pc]; decide) (by decide)
                have hr13_pc : r13.pc = ledgerFrame.codeBase + 168#64 := by rw [hr13_pc', hr12_pc]; rfl
                obtain ⟨r14, hr14, hr14_pc', hr14_code', hr14_mem', hr14_cost, hr14_reg⟩ :=
                  cstep_ADDI codeReg ledgerWriteRegion vr12 r13 .x12 .x0 1#12 (by rw [hr13_code', hr12_code', hr11_code', hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr13_pc]; exact hcode42) (by rw [hr13_pc]; decide) (by decide)
                have hr14_pc : r14.pc = ledgerFrame.codeBase + 172#64 := by rw [hr14_pc', hr13_pc]; rfl
                have hr14_x1 : r14.getReg .x1 = ledgerFrame.haltAddr := by
                  simp [hr14_reg, hr13_reg, hr12_reg, hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x1]
                obtain ⟨r15, hr15, hr15_pc', _, hr15_mem', hr15_cost, hr15_reg⟩ :=
                  cstep_JALR_x0 codeReg ledgerWriteRegion vr12 r14 .x1 0#12 (by rw [hr14_code', hr13_code', hr12_code', hr11_code', hr10_code', hr9_code', hr8_code', hr7_code', hr6_code', hr5_code, hr14_pc]; exact hcode43) (by rw [hr14_pc]; decide) (by rw [hr14_x1]; rfl)
                have hrun_tot :=
                  stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                    (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                      (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans (stepNConfined_trans
                        hrun_k8 hr1) hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15
                have hr15_x10 : r15.getReg .x10 = 0#64 := by simp only [hr15_reg, hr14_reg, hr13_reg, reduceCtorEq, ↓reduceIte]; rfl
                have hr15_x11 : r15.getReg .x11 = balAt b0 b1 b2 b3 a0 + a1 := by
                  simp only [hr15_reg, hr14_reg, hr13_reg, hr12_reg, hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, reduceCtorEq, ↓reduceIte, hr4_x11]
                have hr15_x12 : r15.getReg .x12 = 1#64 := by simp only [hr15_reg, hr14_reg, ↓reduceIte]; rfl
                have hmem_ref : readOutWordsAt 0x40009100#64 r15.mem 4 = setBal b0 b1 b2 b3 a0 (balAt b0 b1 b2 b3 a0 + a1) (b1 - a1) ∧
                    readEffectsAt 0x40009200#64 r15.mem 1 = [{ tag := 0#64, arg0 := a0, arg1 := balAt b0 b1 b2 b3 a0 + a1, arg2 := 0#64 }] := by
                  rw [hr15_mem', hr14_mem', hr13_mem', hr12_mem', hr11_mem', hr10_mem', hr9_mem', hr8_mem', hr7_mem', hr6_mem', hr5_mem', hr4_mem', hr3_mem', hr2_mem', hr1_mem', hk8_mem]
                  have hx31_7 : r7.getReg .x31 = 0x40009100#64 + (a0 <<< 3) := by rw [hr7_reg, hr6_x31]
                  have hx11_7 : r7.getReg .x11 = balAt b0 b1 b2 b3 a0 + a1 := by simp [hr7_reg, hr6_reg, hr5_reg, hr4_x11]
                  have hx17_8 : r8.getReg .x17 = 0x40009200#64 := by rw [hr8_reg, hr7_reg, hr6_x17]
                  have hx17_9 : r9.getReg .x17 = 0x40009200#64 := by rw [hr9_reg, hr8_reg, hr7_reg, hr6_x17]
                  have hx17_10 : r10.getReg .x17 = 0x40009200#64 := by rw [hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_x17]
                  have hx17_11 : r11.getReg .x17 = 0x40009200#64 := by rw [hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_x17]
                  have hx13_9 : r9.getReg .x13 = a0 := by simp [hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hk8_x13]
                  have hx11_10 : r10.getReg .x11 = balAt b0 b1 b2 b3 a0 + a1 := by simp [hr10_reg, hr9_reg, hr8_reg, hx11_7]
                  rw [hx17_11, hx17_10, hx17_9, hx17_8, hx31_7, hr6_x16, hr6_x7, hx11_7, hx13_9, hx11_10, MachineState.getReg_x0]
                  exact ledger_commit_refund_mem p8.mem b0 b1 b2 b3 a0 (balAt b0 b1 b2 b3 a0 + a1) (b1 - a1) hp8_mem_props.1 hb_cases
                have hsuff : BitVec.ule a1 b1 = true := by
                  simp only [BitVec.ult, decide_eq_false_iff_not] at hinsuff
                  simp only [BitVec.ule, decide_eq_true_eq]; omega
                have hnoovf : BitVec.ule (balAt b0 b1 b2 b3 a0) (balAt b0 b1 b2 b3 a0 + a1) = true := by
                  simp only [BitVec.ult, decide_eq_false_iff_not] at hovf
                  simp only [BitVec.ule, decide_eq_true_eq]; omega
                refine ⟨_, vr12, r15, hrun_tot, by rw [hr15_pc', hr14_x1]; rfl, ?_, by rw [hr15_x12]; decide,
                  fun k hk => hvr12_m _ (hvr11_m _ (hvr10_m _ (hvr9_m _ (hvr8_m _ (hvr7_m _ (hvp8_out k hk)))))),
                  fun k hk => by
                    rw [hr15_x12] at hk
                    exact valid_four_dwords vr12 0x40009200#64
                      (fun j hj => hvr12_m _ (hvr11_m _ (hvr10_m _ (hvr9_e0 j hj))))
                      (fun j hj => hvr12_m _ (hvr11_m _ (hvr10_e1 j hj)))
                      (fun j hj => hvr12_m _ (hvr11_e2 j hj))
                      hvr12_e3 k hk,
                  by change machineDomain gwLedgerSpec (readOutWordsAt 0x40009100#64 r15.mem 4); rw [hmem_ref.1]; rcases hb_cases with rfl | rfl | rfl <;> exact gwLedger_domain_of_four _ _ _ _, ?_⟩
                · rw [hr15_cost, hr14_cost, hr13_cost, hr12_cost, hr11_cost, hr10_cost, hr9_cost, hr8_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hk8_cost']
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
                · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 1#64 a0 a1 a2
                    { status := r15.getReg .x10, reply := r15.getReg .x11,
                      postState := readOutWordsAt 0x40009100#64 r15.mem 4,
                      effects := readEffectsAt 0x40009200#64 r15.mem (r15.getReg .x12).toNat }
                  rw [hr15_x10, hr15_x11, hr15_x12]
                  have h1to : (1#64 : Word).toNat = 1 := rfl
                  rw [h1to, hmem_ref.1, hmem_ref.2]
                  exact ledger_refund_accept_valid b0 b1 b2 b3 a0 a1 a2 hb_cases hsuff hnoovf
          · -- === unknown cmd (>= 2) -> reject ===
            have hne1 : (r1.getReg .x12 != r1.getReg .x29) = true := by rw [hr1_reg, hr1_reg, hk8_x12, hk8_x29]; simp [hcmd1]
            rw [hne1] at hbr30_raw; simp only [↓reduceIte] at hbr30_raw
            obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
              mk_cstep_pc codeReg ledgerWriteRegion vp8 (.BNE .x12 .x29 56#13) (by rw [hr1_code, hr1_pc]; exact hcode30) (by rw [hr1_pc]; decide) rfl rfl rfl hbr30_raw
            obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
              hrej r2 vp8 (by rw [hr2_code', hr1_code]) (by rw [hr2_pc', hr1_pc]; rfl)
                (by simp [hr2_reg, hr1_reg, hk8_x1]) (by rw [hr2_mem', hr1_mem', hk8_mem]; exact hp8_mem_props.1)
            refine ⟨_, vp8, sf,
              stepNConfined_trans hrun_k8 (stepNConfined_trans hr1 (stepNConfined_trans hr2 hrf)),
              hsf_pc, ?_, by rw [hsf_x12]; decide, hvp8_out,
              fun k hk => by rw [hsf_x12] at hk; change k < 0 at hk; omega,
              by change machineDomain gwLedgerSpec (readOutWordsAt ledgerFrame.outBase sf.mem 4); rw [hsf_out]; exact gwLedger_domain_of_four b0 b1 b2 b3, ?_⟩
            · rw [hsf_cost, hr2_cost, hr1_cost, hk8_cost']; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            · change denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] cmd a0 a1 a2 { status := sf.getReg .x10, reply := sf.getReg .x11, postState := readOutWordsAt ledgerFrame.outBase sf.mem 4, effects := readEffectsAt ledgerFrame.effectBase sf.mem (sf.getReg .x12).toNat }
              rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
              exact ledger_unknown_reject_valid b0 b1 b2 b3 cmd a0 a1 a2 hcmd0 hcmd1

-- ============================================================================
-- Router shim + assume-guarantee composition via relocatable_call_lemma_getReg
-- ============================================================================

private theorem codeExtends_of_drop_take (hostCodeWords childWords : List InstWord)
    (off : Nat) (childBase : Word)
    (_hbase : childBase = CODE_BASE + BitVec.ofNat 64 (4 * off))
    (hslice : (hostCodeWords.drop off).take childWords.length = childWords)
    (_hnoovf : 4 * off + 4 * childWords.length < 2 ^ 64)
    (hcb_noovf : childBase.toNat + 4 * childWords.length < 2 ^ 64)
    (hcode_le : CODE_BASE.toNat + 4 * off = childBase.toNat) :
    CodeExtends (loadWords CODE_BASE hostCodeWords) childBase childWords := by
  intro a ha
  simp only [inAddrRange, decide_eq_true_eq] at ha
  obtain ⟨hlo, hhi⟩ := ha
  have hsub_child : (a - childBase).toNat = a.toNat - childBase.toNat := by
    rw [BitVec.toNat_sub]; omega
  have hsub_host : (a - CODE_BASE).toNat = 4 * off + (a.toNat - childBase.toNat) := by
    rw [BitVec.toNat_sub]; omega
  unfold loadWords
  dsimp only
  rw [hsub_host, hsub_child]
  have hmod : (4 * off + (a.toNat - childBase.toNat)) % 4 = (a.toNat - childBase.toNat) % 4 := by omega
  rw [hmod]
  split
  · next hdiv4 =>
    have hj : (a.toNat - childBase.toNat) / 4 < childWords.length := by omega
    have hq : (4 * off + (a.toNat - childBase.toNat)) / 4 = off + (a.toNat - childBase.toNat) / 4 := by omega
    rw [hq]
    have hget := congrArg (fun l => l[(a.toNat - childBase.toNat) / 4]?) hslice
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop] at hget
    exact hget
  · rfl

private theorem seats_code_extends :
    CodeExtends (loadWords CODE_BASE candidateWords) seatsFrame.codeBase gwSeatsWords :=
  codeExtends_of_drop_take candidateWords gwSeatsWords 106 seatsFrame.codeBase
    rfl rfl (by decide) (by decide) (by decide)

private theorem ledger_code_extends :
    CodeExtends (loadWords CODE_BASE candidateWords) ledgerFrame.codeBase gwLedgerWords :=
  codeExtends_of_drop_take candidateWords gwLedgerWords 174 ledgerFrame.codeBase
    rfl rfl (by decide) (by decide) (by decide)

private theorem writeDword_byte_ne (m : Word → BitVec 8) (a b v : Word)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hdisj : b.toNat < a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    writeDword m a v b = m b := by
  have hne : ∀ j : Nat, j < 8 → b ≠ a + BitVec.ofNat 64 j := by
    intro j hj heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.toNat + j < 2 ^ 64)] at htn
    omega
  have h0 : b ≠ a := by
    intro heq; subst heq; omega
  unfold writeDword
  rw [writeByte_ne _ _ _ _ (hne 7 (by decide)),
      writeByte_ne _ _ _ _ (hne 6 (by decide)),
      writeByte_ne _ _ _ _ (hne 5 (by decide)),
      writeByte_ne _ _ _ _ (hne 4 (by decide)),
      writeByte_ne _ _ _ _ (hne 3 (by decide)),
      writeByte_ne _ _ _ _ (hne 2 (by decide)),
      writeByte_ne _ _ _ _ (hne 1 (by decide)),
      writeByte_ne _ _ _ _ h0]

private theorem writeDword_byte_eq (m : Word → BitVec 8) (a v : Word) (k : Nat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hk : k < 8) :
    writeDword m a v (a + BitVec.ofNat 64 k) = v.extractLsb' (8 * k) 8 := by
  have hne : ∀ j : Nat, j < 8 → k ≠ j → a + BitVec.ofNat 64 k ≠ a + BitVec.ofNat 64 j := by
    intro j hj hkj heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.toNat + k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a.toNat + j < 2 ^ 64)] at htn
    omega
  unfold writeDword
  match k with
  | 0 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 6 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 5 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 4 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 3 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 2 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 1 (by decide) (by decide))]
    have ha0 : a + BitVec.ofNat 64 0 = a := by simp
    rw [ha0, writeByte_same]
  | 1 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 6 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 5 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 4 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 3 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 2 (by decide) (by decide)),
        writeByte_same]
  | 2 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 6 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 5 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 4 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 3 (by decide) (by decide)),
        writeByte_same]
  | 3 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 6 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 5 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 4 (by decide) (by decide)),
        writeByte_same]
  | 4 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 6 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 5 (by decide) (by decide)),
        writeByte_same]
  | 5 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_ne _ _ _ _ (hne 6 (by decide) (by decide)),
        writeByte_same]
  | 6 =>
    rw [writeByte_ne _ _ _ _ (hne 7 (by decide) (by decide)),
        writeByte_same]
  | 7 =>
    rw [writeByte_same]
  | _ + 8 => omega

private theorem memAgrees_seats_in (m : Word → BitVec 8) (t : Word) :
    MemAgreesOn (inAddrRange seatsFrame.inBase (8 * [t].length))
      (initMemWords seatsFrame.inBase [t])
      (writeDword m seatsFrame.inBase t) := by
  intro a ha
  simp only [inAddrRange, List.length_singleton, decide_eq_true_eq] at ha
  obtain ⟨hlo, hhi⟩ := ha
  have hbase : seatsFrame.inBase.toNat = 0x40008000 := rfl
  obtain ⟨k, hk_def⟩ : ∃ k : Nat, k = a.toNat - seatsFrame.inBase.toNat := ⟨_, rfl⟩
  have hk8 : k < 8 := by omega
  have ha_eq : a = seatsFrame.inBase + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : seatsFrame.inBase.toNat + k < 2 ^ 64)]
    omega
  have hsub : (a - seatsFrame.inBase).toNat = k := by
    rw [BitVec.toNat_sub]; omega
  unfold initMemWords
  dsimp only
  rw [hsub]
  have hdiv : k / 8 = 0 := by omega
  have hmod : k % 8 = k := by omega
  rw [hdiv, hmod]
  simp only [List.getElem?_cons_zero]
  rw [ha_eq, writeDword_byte_eq m seatsFrame.inBase t k (by change 0x40008000 + 8 ≤ 2 ^ 64; omega) hk8]

private theorem memAgrees_ledger_in (m : Word → BitVec 8) (b0 b1 b2 b3 : Word) :
    let m1 := writeDword m 0x40009000#64 b0
    let m2 := writeDword m1 0x40009008#64 b1
    let m3 := writeDword m2 0x40009010#64 b2
    let m4 := writeDword m3 0x40009018#64 b3
    MemAgreesOn (inAddrRange ledgerFrame.inBase (8 * [b0, b1, b2, b3].length))
      (initMemWords ledgerFrame.inBase [b0, b1, b2, b3]) m4 := by
  dsimp only
  intro a ha
  simp only [inAddrRange, List.length_cons, List.length_nil, decide_eq_true_eq] at ha
  obtain ⟨hlo, hhi⟩ := ha
  have hbase : ledgerFrame.inBase.toNat = 0x40009000 := rfl
  obtain ⟨off, hoff_def⟩ : ∃ off : Nat, off = a.toNat - 0x40009000 := ⟨_, rfl⟩
  have hoff32 : off < 32 := by omega
  have hsub : (a - ledgerFrame.inBase).toNat = off := by
    rw [BitVec.toNat_sub, hbase]; omega
  unfold initMemWords
  dsimp only
  rw [hsub]
  have mk_eq : ∀ (base : Word) (baseNat k : Nat),
      base.toNat = baseNat → a.toNat = baseNat + k → baseNat + k < 2 ^ 64 →
      a = base + BitVec.ofNat 64 k := by
    intro base baseNat k hb ha' hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : base.toNat + k < 2 ^ 64)]
    omega
  by_cases h8 : off < 8
  · have hdiv : off / 8 = 0 := by omega
    have hmod : off % 8 = off := by omega
    rw [hdiv, hmod]; simp only [List.getElem?_cons_zero]
    rw [writeDword_byte_ne _ 0x40009018#64 a b3 (by decide) (Or.inl (by change a.toNat < 0x40009018; omega)),
        writeDword_byte_ne _ 0x40009010#64 a b2 (by decide) (Or.inl (by change a.toNat < 0x40009010; omega)),
        writeDword_byte_ne _ 0x40009008#64 a b1 (by decide) (Or.inl (by change a.toNat < 0x40009008; omega))]
    rw [mk_eq 0x40009000#64 0x40009000 off rfl (by omega) (by omega),
        writeDword_byte_eq _ 0x40009000#64 b0 off (by change 0x40009000 + 8 ≤ 2 ^ 64; omega) h8]
  · by_cases h16 : off < 16
    · have hdiv : off / 8 = 1 := by omega
      have hmod : off % 8 = off - 8 := by omega
      have hk : off - 8 < 8 := by omega
      rw [hdiv, hmod]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [writeDword_byte_ne _ 0x40009018#64 a b3 (by decide) (Or.inl (by change a.toNat < 0x40009018; omega)),
          writeDword_byte_ne _ 0x40009010#64 a b2 (by decide) (Or.inl (by change a.toNat < 0x40009010; omega))]
      rw [mk_eq 0x40009008#64 0x40009008 (off - 8) rfl (by omega) (by omega),
          writeDword_byte_eq _ 0x40009008#64 b1 (off - 8) (by change 0x40009008 + 8 ≤ 2 ^ 64; omega) hk]
    · by_cases h24 : off < 24
      · have hdiv : off / 8 = 2 := by omega
        have hmod : off % 8 = off - 16 := by omega
        have hk : off - 16 < 8 := by omega
        rw [hdiv, hmod]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
        rw [writeDword_byte_ne _ 0x40009018#64 a b3 (by decide) (Or.inl (by change a.toNat < 0x40009018; omega))]
        rw [mk_eq 0x40009010#64 0x40009010 (off - 16) rfl (by omega) (by omega),
            writeDword_byte_eq _ 0x40009010#64 b2 (off - 16) (by change 0x40009010 + 8 ≤ 2 ^ 64; omega) hk]
      · have hdiv : off / 8 = 3 := by omega
        have hmod : off % 8 = off - 24 := by omega
        have hk : off - 24 < 8 := by omega
        rw [hdiv, hmod]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
        rw [mk_eq 0x40009018#64 0x40009018 (off - 24) rfl (by omega) (by omega),
            writeDword_byte_eq _ 0x40009018#64 b3 (off - 24) (by change 0x40009018 + 8 ≤ 2 ^ 64; omega) hk]

private theorem inAddrRange_false_dword (base : Word) (len : Nat) (addr : Word)
    (hnoovf : addr.toNat + 8 < 2 ^ 64)
    (hdisj : addr.toNat + 8 ≤ base.toNat ∨ base.toNat + len ≤ addr.toNat) :
    ∀ k : Nat, k < 8 → inAddrRange base len (addr + BitVec.ofNat 64 k) = false := by
  intro k hk
  simp only [inAddrRange, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega : addr.toNat + k < 2 ^ 64)]
  omega

private theorem readDword_of_framePreserves {writeRegion : Word → Bool}
    {m m' : Word → BitVec 8} {a : Word}
    (hfp : FramePreserves writeRegion m m')
    (hout : ∀ k : Nat, k < 8 → writeRegion (a + BitVec.ofNat 64 k) = false) :
    readDword m' a = readDword m a := by
  have h0 : m' a = m a := by
    have hz := hfp (a + BitVec.ofNat 64 0) (hout 0 (by decide))
    simpa using hz
  have h1 := hfp (a + 1#64) (hout 1 (by decide))
  have h2 := hfp (a + 2#64) (hout 2 (by decide))
  have h3 := hfp (a + 3#64) (hout 3 (by decide))
  have h4 := hfp (a + 4#64) (hout 4 (by decide))
  have h5 := hfp (a + 5#64) (hout 5 (by decide))
  have h6 := hfp (a + 6#64) (hout 6 (by decide))
  have h7 := hfp (a + 7#64) (hout 7 (by decide))
  unfold readDword
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

-- Semantic inversion lemmas for assume-guarantee composition
private theorem gwSeats_reserve_a1_indep (t a0 a1 a2 : U64) (out : MachineOutput)
    (h : denoteMachineValid gwSeatsSpec [t] 0#64 a0 a1 a2 out) :
    denoteMachineValid gwSeatsSpec [t] 0#64 a0 0#64 0#64 out := by
  unfold denoteMachineValid at h ⊢
  change denoteHandlerStep gwSeatsSpec _ [t] a0 a1 a2 out at h
  change denoteHandlerStep gwSeatsSpec _ [t] a0 0#64 0#64 out
  unfold denoteHandlerStep at h ⊢
  dsimp only at h ⊢
  have hpk_iff : ∀ v : U64,
      validPick (EvalEnv.ofMachine gwSeatsSpec.fields [t] [t] [a0, a1, a2] [])
        { lo := WExpr.lit 0#64, hi := WExpr.lit 64#64,
          pred := (WPred.cmp CmpOp.eq ((WExpr.state 0 (WExpr.lit 0#64)).bit (WExpr.bvar 0)) (WExpr.lit 1#64)).not,
          tie := TiePolicy.smallest } v ↔
      validPick (EvalEnv.ofMachine gwSeatsSpec.fields [t] [t] [a0, 0#64, 0#64] [])
        { lo := WExpr.lit 0#64, hi := WExpr.lit 64#64,
          pred := (WPred.cmp CmpOp.eq ((WExpr.state 0 (WExpr.lit 0#64)).bit (WExpr.bvar 0)) (WExpr.lit 1#64)).not,
          tie := TiePolicy.smallest } v := fun _ => Iff.rfl
  rcases h with ⟨_, hme, v, hv, _, hst, hps, heff, hrep⟩ | ⟨hno, hrej⟩
  · left
    exact ⟨fun _ hp => False.elim (List.not_mem_nil hp), hme, v, (hpk_iff v).mp hv,
      fun _ hp => False.elim (List.not_mem_nil hp), hst, hps, heff, hrep⟩
  · right
    refine ⟨?_, hrej⟩
    intro ⟨_, hme, v, hv, _⟩
    exact hno ⟨fun _ hp => False.elim (List.not_mem_nil hp), hme, v, (hpk_iff v).mpr hv,
      fun _ hp => False.elim (List.not_mem_nil hp)⟩

private theorem gwSeats_accept_inv (t cmd a0 a1 : U64) (out : MachineOutput)
    (h : denoteMachineValid gwSeatsSpec [t] cmd a0 a1 0#64 out)
    (hst : out.status = 0#64) :
    (cmd = 0#64 ∧ ∃ s : Nat, s < 64 ∧ t.getLsbD s = false ∧
      out.postState = [t ||| (1#64 <<< s)] ∧
      out.effects = [{ tag := 0#64, arg0 := a0, arg1 := 10#64, arg2 := 0#64 }] ∧
      denoteMachineValid gwSeatsSpec [t] 0#64 a0 0#64 0#64 out) ∨
    (cmd = 1#64 ∧ a0.toNat < 64 ∧ t.getLsbD a0.toNat = true ∧
      out.postState = [t &&& ~~~(1#64 <<< a0.toNat)] ∧
      out.effects = [{ tag := 1#64, arg0 := a1, arg1 := 10#64, arg2 := 0#64 }] ∧
      denoteMachineValid gwSeatsSpec [t] 1#64 a0 a1 0#64 out) := by
  by_cases hc0 : cmd = 0#64
  · subst hc0
    left
    have h0 := gwSeats_reserve_a1_indep t a0 a1 0#64 out h
    unfold denoteMachineValid at h
    change denoteHandlerStep gwSeatsSpec _ [t] a0 a1 0#64 out at h
    unfold denoteHandlerStep at h; dsimp only at h
    rcases h with ⟨_, _, v, hv, _, _, hps, heff, _⟩ | ⟨_, hrej⟩
    · have hlt : v.toNat < 64 := hv.1.2.1
      have hnot := hv.1.2.2
      have hvto : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt v.isLt
      change ¬ ((if (BitVec.ofNat 64 v.toNat).toNat < 64 && t.getLsbD (BitVec.ofNat 64 v.toNat).toNat then 1#64 else 0#64) == 1#64) = true at hnot
      rw [hvto] at hnot
      have hunset : t.getLsbD v.toNat = false := by
        cases hb : t.getLsbD v.toNat with
        | false => rfl
        | true => simp [hlt, hb] at hnot
      refine ⟨rfl, v.toNat, hlt, hunset, ?_, heff, h0⟩
      rw [hps]
      change [if v.toNat < 64 then t ||| (1#64 <<< v.toNat) else t] = [t ||| (1#64 <<< v.toNat)]
      simp [hlt]
    · rw [hrej] at hst; simp [machineReject] at hst
  · by_cases hc1 : cmd = 1#64
    · subst hc1
      right
      have h1 := h
      unfold denoteMachineValid at h
      change denoteHandlerStep gwSeatsSpec _ [t] a0 a1 0#64 out at h
      unfold denoteHandlerStep at h; dsimp only at h
      rcases h with ⟨⟨hreqs, _, _⟩, _, hps, heff, _⟩ | ⟨_, hrej⟩
      · have hr0 := hreqs _ List.mem_cons_self
        have hr1 := hreqs _ (List.mem_cons_of_mem _ List.mem_cons_self)
        change BitVec.ult a0 64#64 = true at hr0
        simp only [BitVec.ult, decide_eq_true_eq] at hr0
        have hlt : a0.toNat < 64 := hr0
        change ((if a0.toNat < 64 && t.getLsbD a0.toNat then 1#64 else 0#64) == 1#64) = true at hr1
        have hset : t.getLsbD a0.toNat = true := by
          cases hb : t.getLsbD a0.toNat with
          | true => rfl
          | false => rw [hb] at hr1; simp [hlt] at hr1
        refine ⟨rfl, hlt, hset, ?_, heff, h1⟩
        rw [hps]
        change [if a0.toNat < 64 then t &&& ~~~(1#64 <<< a0.toNat) else t] = [t &&& ~~~(1#64 <<< a0.toNat)]
        simp [hlt]
      · rw [hrej] at hst; simp [machineReject] at hst
    · have hn0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun he => hc0 (BitVec.eq_of_toNat_eq he.symm))
      have hn1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun he => hc1 (BitVec.eq_of_toNat_eq he.symm))
      unfold denoteMachineValid lookupHandler gwSeatsSpec at h
      simp [List.find?, hn0, hn1] at h
      rw [h] at hst; simp [machineReject] at hst

private theorem gwLedger_debit_accept_inv (b0 b1 b2 b3 buyer : U64) (out : MachineOutput)
    (h : denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 0#64 buyer 10#64 0#64 out)
    (hst : out.status = 0#64) :
    ∃ b0' b2' b3' nb,
      out.postState = [b0', b1 + 10#64, b2', b3'] ∧
      out.effects = [{ tag := 0#64, arg0 := buyer, arg1 := nb, arg2 := 0#64 }] := by
  unfold denoteMachineValid at h
  change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] buyer 10#64 0#64 out at h
  unfold denoteHandlerStep at h; dsimp only at h
  rcases h with ⟨⟨hreqs, _, _⟩, _, hps, heff, _⟩ | ⟨_, hrej⟩
  · have hr0 := hreqs _ List.mem_cons_self
    have hr1 := hreqs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    change BitVec.ult buyer 4#64 = true at hr0
    change (buyer != 1#64) = true at hr1
    have hne1 : buyer ≠ 1#64 := bne_iff_ne.mp hr1
    rcases buyer_cases buyer hr0 hne1 with rfl | rfl | rfl
    · exact ⟨b0 - 10#64, b2, b3, b0 - 10#64, hps, heff⟩
    · exact ⟨b0, b2 - 10#64, b3, b2 - 10#64, hps, heff⟩
    · exact ⟨b0, b2, b3 - 10#64, b3 - 10#64, hps, heff⟩
  · rw [hrej] at hst; simp [machineReject] at hst

private theorem gwLedger_refund_accept_inv (b0 b1 b2 b3 buyer : U64) (out : MachineOutput)
    (h : denoteMachineValid gwLedgerSpec [b0, b1, b2, b3] 1#64 buyer 10#64 0#64 out)
    (hst : out.status = 0#64) :
    ∃ b0' b2' b3' nb,
      out.postState = [b0', b1 - 10#64, b2', b3'] ∧
      out.effects = [{ tag := 0#64, arg0 := buyer, arg1 := nb, arg2 := 0#64 }] := by
  unfold denoteMachineValid at h
  change denoteHandlerStep gwLedgerSpec _ [b0, b1, b2, b3] buyer 10#64 0#64 out at h
  unfold denoteHandlerStep at h; dsimp only at h
  rcases h with ⟨⟨hreqs, _, _⟩, _, hps, heff, _⟩ | ⟨_, hrej⟩
  · have hr0 := hreqs _ List.mem_cons_self
    have hr1 := hreqs _ (List.mem_cons_of_mem _ List.mem_cons_self)
    change BitVec.ult buyer 4#64 = true at hr0
    change (buyer != 1#64) = true at hr1
    have hne1 : buyer ≠ 1#64 := bne_iff_ne.mp hr1
    rcases buyer_cases buyer hr0 hne1 with rfl | rfl | rfl
    · exact ⟨b0 + 10#64, b2, b3, b0 + 10#64, hps, heff⟩
    · exact ⟨b0, b2 + 10#64, b3, b2 + 10#64, hps, heff⟩
    · exact ⟨b0, b2, b3 + 10#64, b3 + 10#64, hps, heff⟩
  · rw [hrej] at hst; simp [machineReject] at hst

private theorem readEffectsAt_eq_singleton_elim (effBase : Word) (m : Word → BitVec 8) (n : Nat)
    (e : EffectRecord)
    (h : readEffectsAt effBase m n = [e]) :
    n = 1 ∧
    readDword m effBase = e.tag ∧
    readDword m (effBase + 8#64) = e.arg0 ∧
    readDword m (effBase + 16#64) = e.arg1 ∧
    readDword m (effBase + 24#64) = e.arg2 := by
  have hlen := congrArg List.length h
  simp only [readEffectsAt_length, List.length_singleton] at hlen
  subst hlen
  simp only [readEffectsAt, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, readEffectAt, Nat.mul_zero, List.cons.injEq, and_true] at h
  have hadd0 : effBase + 0#64 = effBase := by simp
  rw [hadd0] at h
  cases e
  simp only [EffectRecord.mk.injEq] at h
  exact ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem router_out_five_write (m : Word → BitVec 8) (v0 v1 v2 v3 v4 : Word) :
    let m1 := writeDword m (OUT_BASE + BitVec.signExtend 64 0#12) v0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) v1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) v2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) v3
    let m5 := writeDword m4 (OUT_BASE + BitVec.signExtend 64 32#12) v4
    readOutWords m5 5 = [v0, v1, v2, v3, v4] := by
  dsimp only
  have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
  have h8 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + 8#64 := rfl
  have h16 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + 16#64 := rfl
  have h24 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + 24#64 := rfl
  have h32 : OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + 32#64 := rfl
  rw [h0, h8, h16, h24, h32]
  change [readDword _ OUT_BASE, readDword _ (OUT_BASE + 8#64), readDword _ (OUT_BASE + 16#64),
          readDword _ (OUT_BASE + 24#64), readDword _ (OUT_BASE + 32#64)] = [v0, v1, v2, v3, v4]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
        rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
  · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
  · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
  · exact readDword_writeDword_same _ _ _

private theorem router_eff_write (m : Word → BitVec 8) (e0 e1 e2 e3 : Word) :
    let m1 := writeDword m (EFFECT_BASE + BitVec.signExtend 64 0#12) e0
    let m2 := writeDword m1 (EFFECT_BASE + BitVec.signExtend 64 8#12) e1
    let m3 := writeDword m2 (EFFECT_BASE + BitVec.signExtend 64 16#12) e2
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.signExtend 64 24#12) e3
    readEffects m4 1 = [({ tag := e0, arg0 := e1, arg1 := e2, arg2 := e3 } : EffectRecord)] ∧
    readOutWords m4 5 = readOutWords m 5 := by
  dsimp only
  have h0 : EFFECT_BASE + BitVec.signExtend 64 0#12 = EFFECT_BASE := rfl
  have h8 : EFFECT_BASE + BitVec.signExtend 64 8#12 = EFFECT_BASE + 8#64 := rfl
  have h16 : EFFECT_BASE + BitVec.signExtend 64 16#12 = EFFECT_BASE + 16#64 := rfl
  have h24 : EFFECT_BASE + BitVec.signExtend 64 24#12 = EFFECT_BASE + 24#64 := rfl
  rw [h0, h8, h16, h24]
  constructor
  · change [({ tag := readDword _ EFFECT_BASE, arg0 := readDword _ (EFFECT_BASE + 8#64),
                arg1 := readDword _ (EFFECT_BASE + 16#64), arg2 := readDword _ (EFFECT_BASE + 24#64) } : EffectRecord)] = _
    simp only [List.cons.injEq, EffectRecord.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · rw [rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    · exact readDword_writeDword_same _ _ _
  · change [readDword _ OUT_BASE, readDword _ (OUT_BASE + 8#64), readDword _ (OUT_BASE + 16#64),
            readDword _ (OUT_BASE + 24#64), readDword _ (OUT_BASE + 32#64)] =
           [readDword m OUT_BASE, readDword m (OUT_BASE + 8#64), readDword m (OUT_BASE + 16#64),
            readDword m (OUT_BASE + 24#64), readDword m (OUT_BASE + 32#64)]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)])

theorem candidate_words_exact :
    candidateWords = __MOD_WORDS_LEAN__ := rfl

theorem candidate_cost_exact :
    candidateCostBound = __MOD_BOUND_LEAN__ := rfl

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect __PAYMENT_GATEWAY_SPEC_EXACT__ candidateWords candidateCostBound := by
  change TotalCorrect (.compose paymentGatewaySpec) candidateWords candidateCostBound
  have hlen_cw : candidateWords.length = 222 := rfl
  refine totalCorrectAtFrame_compose_of_noSeed (by decide) (by rw [hlen_cw]; decide) (by decide)
    child_invariants_preserved candidateWords_noSeed fun st cmd a0 a1 a2 hdom => ?_
  obtain ⟨t, b0, b1, b2, b3, rfl, hinv⟩ := composeDomain_elim st hdom
  -- Code fetches for router shim instructions (words 0..105 ONLY; child code is NEVER stepped!)
  have hm0   := fetch_at_base CODE_BASE candidateWords 0   _ (.LUI  .x5  0x4000a#20) rfl rfl (by decide)
  have hm1   := fetch_at_base CODE_BASE candidateWords 1   _ (.SD   .x5  .x1  0#12) rfl rfl (by decide)
  have hm2   := fetch_at_base CODE_BASE candidateWords 2   _ (.LD   .x6  .x10 0#12) rfl rfl (by decide)
  have hm3   := fetch_at_base CODE_BASE candidateWords 3   _ (.LUI  .x10 0x40008#20) rfl rfl (by decide)
  have hm4   := fetch_at_base CODE_BASE candidateWords 4   _ (.SD   .x10 .x6  0#12) rfl rfl (by decide)
  have hm5   := fetch_at_base CODE_BASE candidateWords 5   _ (.LUI  .x2  0x40009#20) rfl rfl (by decide)
  have hm6   := fetch_at_base CODE_BASE candidateWords 6   _ (.ADDI .x2  .x2  0xff0#12) rfl rfl (by decide)
  have hm7   := fetch_at_base CODE_BASE candidateWords 7   _ (.ADDI .x11 .x0  1#12) rfl rfl (by decide)
  have hm8   := fetch_at_base CODE_BASE candidateWords 8   _ (.ADDI .x15 .x0  0#12) rfl rfl (by decide)
  have hm9   := fetch_at_base CODE_BASE candidateWords 9   _ (.ADDI .x16 .x10 256#12) rfl rfl (by decide)
  have hm10  := fetch_at_base CODE_BASE candidateWords 10  _ (.ADDI .x17 .x10 512#12) rfl rfl (by decide)
  have hm11  := fetch_at_base CODE_BASE candidateWords 11  _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
  have hm12  := fetch_at_base CODE_BASE candidateWords 12  _ (.ADDI .x6  .x0  0#12) rfl rfl (by decide)
  have hm13  := fetch_at_base CODE_BASE candidateWords 13  _ (.JAL  .x1  372#21) rfl rfl (by decide)
  have hm14  := fetch_at_base CODE_BASE candidateWords 14  _ (.BNE  .x10 .x0  296#13) rfl rfl (by decide)
  have hm15  := fetch_at_base CODE_BASE candidateWords 15  _ (.LUI  .x5  0x4000a#20) rfl rfl (by decide)
  have hm16  := fetch_at_base CODE_BASE candidateWords 16  _ (.SD   .x5  .x11 8#12) rfl rfl (by decide)
  have hm17  := fetch_at_base CODE_BASE candidateWords 17  _ (.LUI  .x5  0x40000#20) rfl rfl (by decide)
  have hm18  := fetch_at_base CODE_BASE candidateWords 18  _ (.LUI  .x10 0x40009#20) rfl rfl (by decide)
  have hm19  := fetch_at_base CODE_BASE candidateWords 19  _ (.LD   .x6  .x5  8#12) rfl rfl (by decide)
  have hm20  := fetch_at_base CODE_BASE candidateWords 20  _ (.SD   .x10 .x6  0#12) rfl rfl (by decide)
  have hm21  := fetch_at_base CODE_BASE candidateWords 21  _ (.LD   .x6  .x5  16#12) rfl rfl (by decide)
  have hm22  := fetch_at_base CODE_BASE candidateWords 22  _ (.SD   .x10 .x6  8#12) rfl rfl (by decide)
  have hm23  := fetch_at_base CODE_BASE candidateWords 23  _ (.LD   .x6  .x5  24#12) rfl rfl (by decide)
  have hm24  := fetch_at_base CODE_BASE candidateWords 24  _ (.SD   .x10 .x6  16#12) rfl rfl (by decide)
  have hm25  := fetch_at_base CODE_BASE candidateWords 25  _ (.LD   .x6  .x5  32#12) rfl rfl (by decide)
  have hm26  := fetch_at_base CODE_BASE candidateWords 26  _ (.SD   .x10 .x6  24#12) rfl rfl (by decide)
  have hm27  := fetch_at_base CODE_BASE candidateWords 27  _ (.LUI  .x5  0x40008#20) rfl rfl (by decide)
  have hm28  := fetch_at_base CODE_BASE candidateWords 28  _ (.LD   .x12 .x5  512#12) rfl rfl (by decide)
  have hm29  := fetch_at_base CODE_BASE candidateWords 29  _ (.LD   .x13 .x5  520#12) rfl rfl (by decide)
  have hm30  := fetch_at_base CODE_BASE candidateWords 30  _ (.LD   .x14 .x5  528#12) rfl rfl (by decide)
  have hm31  := fetch_at_base CODE_BASE candidateWords 31  _ (.LUI  .x2  0x4000a#20) rfl rfl (by decide)
  have hm32  := fetch_at_base CODE_BASE candidateWords 32  _ (.ADDI .x2  .x2  0xff0#12) rfl rfl (by decide)
  have hm33  := fetch_at_base CODE_BASE candidateWords 33  _ (.ADDI .x11 .x0  4#12) rfl rfl (by decide)
  have hm34  := fetch_at_base CODE_BASE candidateWords 34  _ (.ADDI .x15 .x0  0#12) rfl rfl (by decide)
  have hm35  := fetch_at_base CODE_BASE candidateWords 35  _ (.ADDI .x16 .x10 256#12) rfl rfl (by decide)
  have hm36  := fetch_at_base CODE_BASE candidateWords 36  _ (.ADDI .x17 .x10 512#12) rfl rfl (by decide)
  have hm37  := fetch_at_base CODE_BASE candidateWords 37  _ (.ADDI .x3  .x0  0#12) rfl rfl (by decide)
  have hm38  := fetch_at_base CODE_BASE candidateWords 38  _ (.ADDI .x4  .x0  0#12) rfl rfl (by decide)
  have hm39  := fetch_at_base CODE_BASE candidateWords 39  _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
  have hm40  := fetch_at_base CODE_BASE candidateWords 40  _ (.ADDI .x6  .x0  0#12) rfl rfl (by decide)
  have hm41  := fetch_at_base CODE_BASE candidateWords 41  _ (.ADDI .x7  .x0  0#12) rfl rfl (by decide)
  have hm42  := fetch_at_base CODE_BASE candidateWords 42  _ (.ADDI .x8  .x0  0#12) rfl rfl (by decide)
  have hm43  := fetch_at_base CODE_BASE candidateWords 43  _ (.ADDI .x9  .x0  0#12) rfl rfl (by decide)
  have hm44  := fetch_at_base CODE_BASE candidateWords 44  _ (.ADDI .x18 .x0  0#12) rfl rfl (by decide)
  have hm45  := fetch_at_base CODE_BASE candidateWords 45  _ (.ADDI .x19 .x0  0#12) rfl rfl (by decide)
  have hm46  := fetch_at_base CODE_BASE candidateWords 46  _ (.ADDI .x20 .x0  0#12) rfl rfl (by decide)
  have hm47  := fetch_at_base CODE_BASE candidateWords 47  _ (.ADDI .x21 .x0  0#12) rfl rfl (by decide)
  have hm48  := fetch_at_base CODE_BASE candidateWords 48  _ (.ADDI .x22 .x0  0#12) rfl rfl (by decide)
  have hm49  := fetch_at_base CODE_BASE candidateWords 49  _ (.ADDI .x23 .x0  0#12) rfl rfl (by decide)
  have hm50  := fetch_at_base CODE_BASE candidateWords 50  _ (.ADDI .x24 .x0  0#12) rfl rfl (by decide)
  have hm51  := fetch_at_base CODE_BASE candidateWords 51  _ (.ADDI .x25 .x0  0#12) rfl rfl (by decide)
  have hm52  := fetch_at_base CODE_BASE candidateWords 52  _ (.ADDI .x26 .x0  0#12) rfl rfl (by decide)
  have hm53  := fetch_at_base CODE_BASE candidateWords 53  _ (.ADDI .x27 .x0  0#12) rfl rfl (by decide)
  have hm54  := fetch_at_base CODE_BASE candidateWords 54  _ (.ADDI .x28 .x0  0#12) rfl rfl (by decide)
  have hm55  := fetch_at_base CODE_BASE candidateWords 55  _ (.ADDI .x29 .x0  0#12) rfl rfl (by decide)
  have hm56  := fetch_at_base CODE_BASE candidateWords 56  _ (.ADDI .x30 .x0  0#12) rfl rfl (by decide)
  have hm57  := fetch_at_base CODE_BASE candidateWords 57  _ (.ADDI .x31 .x0  0#12) rfl rfl (by decide)
  have hm58  := fetch_at_base CODE_BASE candidateWords 58  _ (.JAL  .x1  464#21) rfl rfl (by decide)
  have hm59  := fetch_at_base CODE_BASE candidateWords 59  _ (.BNE  .x10 .x0  116#13) rfl rfl (by decide)
  have hm60  := fetch_at_base CODE_BASE candidateWords 60  _ (.LUI  .x5  0x40008#20) rfl rfl (by decide)
  have hm61  := fetch_at_base CODE_BASE candidateWords 61  _ (.LUI  .x16 0x40004#20) rfl rfl (by decide)
  have hm62  := fetch_at_base CODE_BASE candidateWords 62  _ (.LD   .x6  .x5  256#12) rfl rfl (by decide)
  have hm63  := fetch_at_base CODE_BASE candidateWords 63  _ (.SD   .x16 .x6  0#12) rfl rfl (by decide)
  have hm64  := fetch_at_base CODE_BASE candidateWords 64  _ (.LUI  .x5  0x40009#20) rfl rfl (by decide)
  have hm65  := fetch_at_base CODE_BASE candidateWords 65  _ (.LD   .x6  .x5  256#12) rfl rfl (by decide)
  have hm66  := fetch_at_base CODE_BASE candidateWords 66  _ (.SD   .x16 .x6  8#12) rfl rfl (by decide)
  have hm67  := fetch_at_base CODE_BASE candidateWords 67  _ (.LD   .x6  .x5  264#12) rfl rfl (by decide)
  have hm68  := fetch_at_base CODE_BASE candidateWords 68  _ (.SD   .x16 .x6  16#12) rfl rfl (by decide)
  have hm69  := fetch_at_base CODE_BASE candidateWords 69  _ (.LD   .x6  .x5  272#12) rfl rfl (by decide)
  have hm70  := fetch_at_base CODE_BASE candidateWords 70  _ (.SD   .x16 .x6  24#12) rfl rfl (by decide)
  have hm71  := fetch_at_base CODE_BASE candidateWords 71  _ (.LD   .x6  .x5  280#12) rfl rfl (by decide)
  have hm72  := fetch_at_base CODE_BASE candidateWords 72  _ (.SD   .x16 .x6  32#12) rfl rfl (by decide)
  have hm73  := fetch_at_base CODE_BASE candidateWords 73  _ (.LUI  .x17 0x40006#20) rfl rfl (by decide)
  have hm74  := fetch_at_base CODE_BASE candidateWords 74  _ (.LD   .x6  .x5  512#12) rfl rfl (by decide)
  have hm75  := fetch_at_base CODE_BASE candidateWords 75  _ (.SD   .x17 .x6  0#12) rfl rfl (by decide)
  have hm76  := fetch_at_base CODE_BASE candidateWords 76  _ (.LD   .x6  .x5  520#12) rfl rfl (by decide)
  have hm77  := fetch_at_base CODE_BASE candidateWords 77  _ (.SD   .x17 .x6  8#12) rfl rfl (by decide)
  have hm78  := fetch_at_base CODE_BASE candidateWords 78  _ (.LD   .x6  .x5  528#12) rfl rfl (by decide)
  have hm79  := fetch_at_base CODE_BASE candidateWords 79  _ (.SD   .x17 .x6  16#12) rfl rfl (by decide)
  have hm80  := fetch_at_base CODE_BASE candidateWords 80  _ (.LD   .x6  .x5  536#12) rfl rfl (by decide)
  have hm81  := fetch_at_base CODE_BASE candidateWords 81  _ (.SD   .x17 .x6  24#12) rfl rfl (by decide)
  have hm82  := fetch_at_base CODE_BASE candidateWords 82  _ (.LUI  .x5  0x4000a#20) rfl rfl (by decide)
  have hm83  := fetch_at_base CODE_BASE candidateWords 83  _ (.LD   .x1  .x5  0#12) rfl rfl (by decide)
  have hm84  := fetch_at_base CODE_BASE candidateWords 84  _ (.LD   .x11 .x5  8#12) rfl rfl (by decide)
  have hm85  := fetch_at_base CODE_BASE candidateWords 85  _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hm86  := fetch_at_base CODE_BASE candidateWords 86  _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
  have hm87  := fetch_at_base CODE_BASE candidateWords 87  _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hm88  := fetch_at_base CODE_BASE candidateWords 88  _ (.LUI  .x5  0x40000#20) rfl rfl (by decide)
  have hm89  := fetch_at_base CODE_BASE candidateWords 89  _ (.LUI  .x16 0x40004#20) rfl rfl (by decide)
  have hm90  := fetch_at_base CODE_BASE candidateWords 90  _ (.LD   .x6  .x5  0#12) rfl rfl (by decide)
  have hm91  := fetch_at_base CODE_BASE candidateWords 91  _ (.SD   .x16 .x6  0#12) rfl rfl (by decide)
  have hm92  := fetch_at_base CODE_BASE candidateWords 92  _ (.LD   .x6  .x5  8#12) rfl rfl (by decide)
  have hm93  := fetch_at_base CODE_BASE candidateWords 93  _ (.SD   .x16 .x6  8#12) rfl rfl (by decide)
  have hm94  := fetch_at_base CODE_BASE candidateWords 94  _ (.LD   .x6  .x5  16#12) rfl rfl (by decide)
  have hm95  := fetch_at_base CODE_BASE candidateWords 95  _ (.SD   .x16 .x6  16#12) rfl rfl (by decide)
  have hm96  := fetch_at_base CODE_BASE candidateWords 96  _ (.LD   .x6  .x5  24#12) rfl rfl (by decide)
  have hm97  := fetch_at_base CODE_BASE candidateWords 97  _ (.SD   .x16 .x6  24#12) rfl rfl (by decide)
  have hm98  := fetch_at_base CODE_BASE candidateWords 98  _ (.LD   .x6  .x5  32#12) rfl rfl (by decide)
  have hm99  := fetch_at_base CODE_BASE candidateWords 99  _ (.SD   .x16 .x6  32#12) rfl rfl (by decide)
  have hm100 := fetch_at_base CODE_BASE candidateWords 100 _ (.LUI  .x5  0x4000a#20) rfl rfl (by decide)
  have hm101 := fetch_at_base CODE_BASE candidateWords 101 _ (.LD   .x1  .x5  0#12) rfl rfl (by decide)
  have hm102 := fetch_at_base CODE_BASE candidateWords 102 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hm103 := fetch_at_base CODE_BASE candidateWords 103 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hm104 := fetch_at_base CODE_BASE candidateWords 104 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
  have hm105 := fetch_at_base CODE_BASE candidateWords 105 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)

  -- === Rollback helper (words 88..105, pc = CODE_BASE + 352#64) ===
  have hrollback : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 352#64 →
      readDword s.mem IN_BASE = t →
      readDword s.mem (IN_BASE + 8#64) = b0 →
      readDword s.mem (IN_BASE + 16#64) = b1 →
      readDword s.mem (IN_BASE + 24#64) = b2 →
      readDword s.mem (IN_BASE + 32#64) = b3 →
      readDword s.mem 0x4000a000#64 = HALT_ADDR →
      ∃ sf, stepN 18 s = some sf ∧
        sf.pc = HALT_ADDR ∧
        sf.getReg .x10 = 1#64 ∧
        sf.getReg .x11 = 0#64 ∧
        sf.getReg .x12 = 0#64 ∧
        readOutWords sf.mem 5 = [t, b0, b1, b2, b3] ∧
        sf.cost = s.cost + { alu := 6, mem := 11, branch := 1, mulDiv := 0 } := by
    intro s hsc hpc hin0 hin1 hin2 hin3 hin4 hra
    obtain ⟨w1, hw1, hw1_pc', hw1_code', hw1_mem', hw1_cost, hw1_reg⟩ :=
      mk_step_reg (by decide) (step_LUI s .x5 0x40000#20 (by rw [hsc, hpc]; exact hm88))
    have hw1_pc : w1.pc = CODE_BASE + 356#64 := by rw [hw1_pc', hpc]; rfl
    have hw1_x5 : w1.getReg .x5 = IN_BASE := by rw [hw1_reg]; rfl
    obtain ⟨w2, hw2, hw2_pc', hw2_code', hw2_mem', hw2_cost, hw2_reg⟩ :=
      mk_step_reg (by decide) (step_LUI w1 .x16 0x40004#20 (by rw [hw1_code', hsc, hw1_pc]; exact hm89))
    have hw2_pc : w2.pc = CODE_BASE + 360#64 := by rw [hw2_pc', hw1_pc]; rfl
    have hw2_x5 : w2.getReg .x5 = IN_BASE := by simp [hw2_reg, hw1_x5]
    have hw2_x16 : w2.getReg .x16 = OUT_BASE := by rw [hw2_reg]; rfl
    obtain ⟨w3, hw3, hw3_pc', hw3_code', hw3_mem', hw3_cost, hw3_reg⟩ :=
      mk_step_reg (by decide) (step_LD w2 .x6 .x5 0#12 (by rw [hw2_code', hw1_code', hsc, hw2_pc]; exact hm90) (by rw [hw2_x5]; decide))
    have hw3_pc : w3.pc = CODE_BASE + 364#64 := by rw [hw3_pc', hw2_pc]; rfl
    have hw3_x6 : w3.getReg .x6 = t := by rw [hw3_reg]; simp only [↓reduceIte, hw2_mem', hw1_mem', hw2_x5]; exact hin0
    have hw3_x16 : w3.getReg .x16 = OUT_BASE := by simp [hw3_reg, hw2_x16]
    obtain ⟨w4, hw4, hw4_pc', hw4_code', hw4_mem', hw4_cost, hw4_reg⟩ :=
      mk_step_mem (step_SD w3 .x16 .x6 0#12 (by rw [hw3_code', hw2_code', hw1_code', hsc, hw3_pc]; exact hm91) (by rw [hw3_x16]; decide))
    have hw4_pc : w4.pc = CODE_BASE + 368#64 := by rw [hw4_pc', hw3_pc]; rfl
    have hw4_x5 : w4.getReg .x5 = IN_BASE := by simp [hw4_reg, hw3_reg, hw2_x5]
    obtain ⟨w5, hw5, hw5_pc', hw5_code', hw5_mem', hw5_cost, hw5_reg⟩ :=
      mk_step_reg (by decide) (step_LD w4 .x6 .x5 8#12 (by rw [hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw4_pc]; exact hm92) (by rw [hw4_x5]; decide))
    have hw5_pc : w5.pc = CODE_BASE + 372#64 := by rw [hw5_pc', hw4_pc]; rfl
    have hw5_x6 : w5.getReg .x6 = b0 := by
      rw [hw5_reg]; simp only [↓reduceIte, hw4_x5, hw4_mem', hw3_mem', hw2_mem', hw1_mem', hw3_x16, hw3_x6]
      rw [rd_wd_step _ _ _ _ (by decide)]; exact hin1
    have hw5_x16 : w5.getReg .x16 = OUT_BASE := by simp [hw5_reg, hw4_reg, hw3_x16]
    obtain ⟨w6, hw6, hw6_pc', hw6_code', hw6_mem', hw6_cost, hw6_reg⟩ :=
      mk_step_mem (step_SD w5 .x16 .x6 8#12 (by rw [hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw5_pc]; exact hm93) (by rw [hw5_x16]; decide))
    have hw6_pc : w6.pc = CODE_BASE + 376#64 := by rw [hw6_pc', hw5_pc]; rfl
    have hw6_x5 : w6.getReg .x5 = IN_BASE := by simp [hw6_reg, hw5_reg, hw4_x5]
    obtain ⟨w7, hw7, hw7_pc', hw7_code', hw7_mem', hw7_cost, hw7_reg⟩ :=
      mk_step_reg (by decide) (step_LD w6 .x6 .x5 16#12 (by rw [hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw6_pc]; exact hm94) (by rw [hw6_x5]; decide))
    have hw7_pc : w7.pc = CODE_BASE + 380#64 := by rw [hw7_pc', hw6_pc]; rfl
    have hw7_x6 : w7.getReg .x6 = b1 := by
      rw [hw7_reg]; simp only [↓reduceIte, hw6_x5, hw6_mem', hw5_mem', hw4_mem', hw3_mem', hw2_mem', hw1_mem', hw5_x16, hw3_x16]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hin2
    have hw7_x16 : w7.getReg .x16 = OUT_BASE := by simp [hw7_reg, hw6_reg, hw5_x16]
    obtain ⟨w8, hw8, hw8_pc', hw8_code', hw8_mem', hw8_cost, hw8_reg⟩ :=
      mk_step_mem (step_SD w7 .x16 .x6 16#12 (by rw [hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw7_pc]; exact hm95) (by rw [hw7_x16]; decide))
    have hw8_pc : w8.pc = CODE_BASE + 384#64 := by rw [hw8_pc', hw7_pc]; rfl
    have hw8_x5 : w8.getReg .x5 = IN_BASE := by simp [hw8_reg, hw7_reg, hw6_x5]
    obtain ⟨w9, hw9, hw9_pc', hw9_code', hw9_mem', hw9_cost, hw9_reg⟩ :=
      mk_step_reg (by decide) (step_LD w8 .x6 .x5 24#12 (by rw [hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw8_pc]; exact hm96) (by rw [hw8_x5]; decide))
    have hw9_pc : w9.pc = CODE_BASE + 388#64 := by rw [hw9_pc', hw8_pc]; rfl
    have hw9_x6 : w9.getReg .x6 = b2 := by
      rw [hw9_reg]; simp only [↓reduceIte, hw8_x5, hw8_mem', hw7_mem', hw6_mem', hw5_mem', hw4_mem', hw3_mem', hw2_mem', hw1_mem', hw7_x16, hw5_x16, hw3_x16]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hin3
    have hw9_x16 : w9.getReg .x16 = OUT_BASE := by simp [hw9_reg, hw8_reg, hw7_x16]
    obtain ⟨w10, hw10, hw10_pc', hw10_code', hw10_mem', hw10_cost, hw10_reg⟩ :=
      mk_step_mem (step_SD w9 .x16 .x6 24#12 (by rw [hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw9_pc]; exact hm97) (by rw [hw9_x16]; decide))
    have hw10_pc : w10.pc = CODE_BASE + 392#64 := by rw [hw10_pc', hw9_pc]; rfl
    have hw10_x5 : w10.getReg .x5 = IN_BASE := by simp [hw10_reg, hw9_reg, hw8_x5]
    obtain ⟨w11, hw11, hw11_pc', hw11_code', hw11_mem', hw11_cost, hw11_reg⟩ :=
      mk_step_reg (by decide) (step_LD w10 .x6 .x5 32#12 (by rw [hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw10_pc]; exact hm98) (by rw [hw10_x5]; decide))
    have hw11_pc : w11.pc = CODE_BASE + 396#64 := by rw [hw11_pc', hw10_pc]; rfl
    have hw11_x6 : w11.getReg .x6 = b3 := by
      rw [hw11_reg]; simp only [↓reduceIte, hw10_x5, hw10_mem', hw9_mem', hw8_mem', hw7_mem', hw6_mem', hw5_mem', hw4_mem', hw3_mem', hw2_mem', hw1_mem', hw9_x16, hw7_x16, hw5_x16, hw3_x16]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hin4
    have hw11_x16 : w11.getReg .x16 = OUT_BASE := by simp [hw11_reg, hw10_reg, hw9_x16]
    obtain ⟨w12, hw12, hw12_pc', hw12_code', hw12_mem', hw12_cost, hw12_reg⟩ :=
      mk_step_mem (step_SD w11 .x16 .x6 32#12 (by rw [hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw11_pc]; exact hm99) (by rw [hw11_x16]; decide))
    have hw12_pc : w12.pc = CODE_BASE + 400#64 := by rw [hw12_pc', hw11_pc]; rfl
    obtain ⟨w13, hw13, hw13_pc', hw13_code', hw13_mem', hw13_cost, hw13_reg⟩ :=
      mk_step_reg (by decide) (step_LUI w12 .x5 0x4000a#20 (by rw [hw12_code', hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw12_pc]; exact hm100))
    have hw13_pc : w13.pc = CODE_BASE + 404#64 := by rw [hw13_pc', hw12_pc]; rfl
    have hw13_x5 : w13.getReg .x5 = 0x4000a000#64 := by rw [hw13_reg]; rfl
    obtain ⟨w14, hw14, hw14_pc', hw14_code', hw14_mem', hw14_cost, hw14_reg⟩ :=
      mk_step_reg (by decide) (step_LD w13 .x1 .x5 0#12 (by rw [hw13_code', hw12_code', hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw13_pc]; exact hm101) (by rw [hw13_x5]; decide))
    have hw14_pc : w14.pc = CODE_BASE + 408#64 := by rw [hw14_pc', hw13_pc]; rfl
    have hw14_x1 : w14.getReg .x1 = HALT_ADDR := by
      rw [hw14_reg]; simp only [↓reduceIte, hw13_x5, hw13_mem', hw12_mem', hw11_mem', hw10_mem', hw9_mem', hw8_mem', hw7_mem', hw6_mem', hw5_mem', hw4_mem', hw3_mem', hw2_mem', hw1_mem', hw11_x16, hw9_x16, hw7_x16, hw5_x16, hw3_x16]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hra
    obtain ⟨w15, hw15, hw15_pc', hw15_code', hw15_mem', hw15_cost, hw15_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI w14 .x10 .x0 1#12 (by rw [hw14_code', hw13_code', hw12_code', hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw14_pc]; exact hm102))
    have hw15_pc : w15.pc = CODE_BASE + 412#64 := by rw [hw15_pc', hw14_pc]; rfl
    obtain ⟨w16, hw16, hw16_pc', hw16_code', hw16_mem', hw16_cost, hw16_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI w15 .x11 .x0 0#12 (by rw [hw15_code', hw14_code', hw13_code', hw12_code', hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw15_pc]; exact hm103))
    have hw16_pc : w16.pc = CODE_BASE + 416#64 := by rw [hw16_pc', hw15_pc]; rfl
    obtain ⟨w17, hw17, hw17_pc', hw17_code', hw17_mem', hw17_cost, hw17_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI w16 .x12 .x0 0#12 (by rw [hw16_code', hw15_code', hw14_code', hw13_code', hw12_code', hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw16_pc]; exact hm104))
    have hw17_pc : w17.pc = CODE_BASE + 420#64 := by rw [hw17_pc', hw16_pc]; rfl
    have hw17_x1 : w17.getReg .x1 = HALT_ADDR := by simp [hw17_reg, hw16_reg, hw15_reg, hw14_x1]
    have hw18_raw := step_JALR w17 .x0 .x1 0#12 (by rw [hw17_code', hw16_code', hw15_code', hw14_code', hw13_code', hw12_code', hw11_code', hw10_code', hw9_code', hw8_code', hw7_code', hw6_code', hw5_code', hw4_code', hw3_code', hw2_code', hw1_code', hsc, hw17_pc]; exact hm105) (by rw [hw17_x1]; rfl)
    simp only [MachineState.setReg_x0] at hw18_raw
    obtain ⟨w18, hw18, hw18_pc', _, hw18_mem', hw18_cost, hw18_reg⟩ := mk_step_pc hw18_raw
    refine ⟨w18,
      by rw [stepN_cons 17 s w1 hw1, stepN_cons 16 w1 w2 hw2, stepN_cons 15 w2 w3 hw3, stepN_cons 14 w3 w4 hw4,
             stepN_cons 13 w4 w5 hw5, stepN_cons 12 w5 w6 hw6, stepN_cons 11 w6 w7 hw7, stepN_cons 10 w7 w8 hw8,
             stepN_cons 9 w8 w9 hw9, stepN_cons 8 w9 w10 hw10, stepN_cons 7 w10 w11 hw11, stepN_cons 6 w11 w12 hw12,
             stepN_cons 5 w12 w13 hw13, stepN_cons 4 w13 w14 hw14, stepN_cons 3 w14 w15 hw15, stepN_cons 2 w15 w16 hw16,
             stepN_cons 1 w16 w17 hw17, stepN_cons 0 w17 w18 hw18, stepN_zero],
      by rw [hw18_pc', hw17_x1]; rfl,
      by simp only [hw18_reg, hw17_reg, hw16_reg, hw15_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hw18_reg, hw17_reg, hw16_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hw18_reg, hw17_reg, ↓reduceIte]; rfl, ?_, ?_⟩
    · rw [hw18_mem', hw17_mem', hw16_mem', hw15_mem', hw14_mem', hw13_mem', hw12_mem', hw11_mem', hw10_mem', hw9_mem', hw8_mem', hw7_mem', hw6_mem', hw5_mem', hw4_mem', hw3_mem', hw2_mem', hw1_mem',
          hw11_x16, hw9_x16, hw7_x16, hw5_x16, hw3_x16, hw11_x6, hw9_x6, hw7_x6, hw5_x6, hw3_x6]
      exact router_out_five_write s.mem t b0 b1 b2 b3
    · rw [hw18_cost, hw17_cost, hw16_cost, hw15_cost, hw14_cost, hw13_cost, hw12_cost, hw11_cost, hw10_cost, hw9_cost, hw8_cost, hw7_cost, hw6_cost, hw5_cost, hw4_cost, hw3_cost, hw2_cost, hw1_cost]
      repeat rw [CostVec.add_assoc]
      rfl

  -- === Prologue (words 0..13): prepare seatsFrame & call gw_seats ===
  let s0 := initMachineState candidateWords [t, b0, b1, b2, b3] cmd a0 a1 a2
  have hs0_cost : s0.cost = CostVec.zero := rfl
  obtain ⟨p1, hp1, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_LUI s0 .x5 0x4000a#20 (by simp only [s0, initMachineState_code, initMachineState_pc]; exact hm0))
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_x5 : p1.getReg .x5 = 0x4000a000#64 := by rw [hp1_reg]; rfl
  have hp1_x1 : p1.getReg .x1 = HALT_ADDR := by simp [hp1_reg, s0]
  obtain ⟨p2, hp2, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
    mk_step_mem (step_SD p1 .x5 .x1 0#12 (by rw [hp1_code', hp1_pc]; exact hm1) (by rw [hp1_x5]; decide))
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
  have hp2_x10 : p2.getReg .x10 = IN_BASE := by simp [hp2_reg, hp1_reg, s0]
  obtain ⟨p3, hp3, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
    mk_step_reg (by decide) (step_LD p2 .x6 .x10 0#12 (by rw [hp2_code', hp1_code', hp2_pc]; exact hm2) (by rw [hp2_x10]; decide))
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
  have hp3_x6 : p3.getReg .x6 = t := by
    rw [hp3_reg]; simp only [↓reduceIte, hp2_x10, hp2_mem', hp1_mem', hp1_x5, hp1_x1, s0, initMachineState_mem]
    rw [rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  obtain ⟨p4, hp4, hp4_pc', hp4_code', hp4_mem', hp4_cost, hp4_reg⟩ :=
    mk_step_reg (by decide) (step_LUI p3 .x10 0x40008#20 (by rw [hp3_code', hp2_code', hp1_code', hp3_pc]; exact hm3))
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
  have hp4_x10 : p4.getReg .x10 = 0x40008000#64 := by rw [hp4_reg]; rfl
  have hp4_x6 : p4.getReg .x6 = t := by simp [hp4_reg, hp3_x6]
  obtain ⟨p5, hp5, hp5_pc', hp5_code', hp5_mem', hp5_cost, hp5_reg⟩ :=
    mk_step_mem (step_SD p4 .x10 .x6 0#12 (by rw [hp4_code', hp3_code', hp2_code', hp1_code', hp4_pc]; exact hm4) (by rw [hp4_x10]; decide))
  have hp5_pc : p5.pc = CODE_BASE + 20#64 := by rw [hp5_pc', hp4_pc]; rfl
  obtain ⟨p6, hp6, hp6_pc', hp6_code', hp6_mem', hp6_cost, hp6_reg⟩ :=
    mk_step_reg (by decide) (step_LUI p5 .x2 0x40009#20 (by rw [hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp5_pc]; exact hm5))
  have hp6_pc : p6.pc = CODE_BASE + 24#64 := by rw [hp6_pc', hp5_pc]; rfl
  have hp6_x2 : p6.getReg .x2 = 0x40009000#64 := by rw [hp6_reg]; rfl
  obtain ⟨p7, hp7, hp7_pc', hp7_code', hp7_mem', hp7_cost, hp7_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p6 .x2 .x2 0xff0#12 (by rw [hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp6_pc]; exact hm6))
  have hp7_pc : p7.pc = CODE_BASE + 28#64 := by rw [hp7_pc', hp6_pc]; rfl
  have hp7_x2 : p7.getReg .x2 = seatsFrame.spInit := by rw [hp7_reg]; simp only [↓reduceIte, hp6_x2]; rfl
  obtain ⟨p8, hp8, hp8_pc', hp8_code', hp8_mem', hp8_cost, hp8_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p7 .x11 .x0 1#12 (by rw [hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp7_pc]; exact hm7))
  have hp8_pc : p8.pc = CODE_BASE + 32#64 := by rw [hp8_pc', hp7_pc]; rfl
  obtain ⟨p9, hp9, hp9_pc', hp9_code', hp9_mem', hp9_cost, hp9_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p8 .x15 .x0 0#12 (by rw [hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp8_pc]; exact hm8))
  have hp9_pc : p9.pc = CODE_BASE + 36#64 := by rw [hp9_pc', hp8_pc]; rfl
  have hp9_x10 : p9.getReg .x10 = 0x40008000#64 := by simp [hp9_reg, hp8_reg, hp7_reg, hp6_reg, hp5_reg, hp4_x10]
  obtain ⟨p10, hp10, hp10_pc', hp10_code', hp10_mem', hp10_cost, hp10_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p9 .x16 .x10 256#12 (by rw [hp9_code', hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp9_pc]; exact hm9))
  have hp10_pc : p10.pc = CODE_BASE + 40#64 := by rw [hp10_pc', hp9_pc]; rfl
  have hp10_x10 : p10.getReg .x10 = 0x40008000#64 := by simp [hp10_reg, hp9_x10]
  obtain ⟨p11, hp11, hp11_pc', hp11_code', hp11_mem', hp11_cost, hp11_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p10 .x17 .x10 512#12 (by rw [hp10_code', hp9_code', hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp10_pc]; exact hm10))
  have hp11_pc : p11.pc = CODE_BASE + 44#64 := by rw [hp11_pc', hp10_pc]; rfl
  obtain ⟨p12, hp12, hp12_pc', hp12_code', hp12_mem', hp12_cost, hp12_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p11 .x5 .x0 0#12 (by rw [hp11_code', hp10_code', hp9_code', hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp11_pc]; exact hm11))
  have hp12_pc : p12.pc = CODE_BASE + 48#64 := by rw [hp12_pc', hp11_pc]; rfl
  obtain ⟨p13, hp13, hp13_pc', hp13_code', hp13_mem', hp13_cost, hp13_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p12 .x6 .x0 0#12 (by rw [hp12_code', hp11_code', hp10_code', hp9_code', hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp12_pc]; exact hm12))
  have hp13_pc : p13.pc = CODE_BASE + 52#64 := by rw [hp13_pc', hp12_pc]; rfl
  obtain ⟨p14, hp14, hp14_pc', hp14_code', hp14_mem', hp14_cost, hp14_reg⟩ :=
    mk_step_reg (by decide) (step_JAL p13 .x1 372#21 (by rw [hp13_code', hp12_code', hp11_code', hp10_code', hp9_code', hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code', hp13_pc]; exact hm13) (by decide) (by rw [hp13_pc]; rfl))
  have hp14_pc : p14.pc = seatsFrame.codeBase := by rw [hp14_pc', hp13_pc]; rfl
  have hp14_code : p14.code = loadWords CODE_BASE candidateWords := by
    rw [hp14_code', hp13_code', hp12_code', hp11_code', hp10_code', hp9_code', hp8_code', hp7_code', hp6_code', hp5_code', hp4_code', hp3_code', hp2_code', hp1_code']; rfl
  have hp14_mem : p14.mem = writeDword (writeDword (initMemWords IN_BASE [t, b0, b1, b2, b3]) 0x4000a000#64 HALT_ADDR) 0x40008000#64 t := by
    rw [hp14_mem', hp13_mem', hp12_mem', hp11_mem', hp10_mem', hp9_mem', hp8_mem', hp7_mem', hp6_mem', hp5_mem', hp4_mem', hp3_mem', hp2_mem', hp1_mem',
        hp4_x10, hp4_x6, hp1_x5, hp1_x1]; rfl
  have hp14_cost' : p14.cost = { alu := 10, mem := 3, branch := 1, mulDiv := 0 } := by
    rw [hp14_cost, hp13_cost, hp12_cost, hp11_cost, hp10_cost, hp9_cost, hp8_cost, hp7_cost, hp6_cost, hp5_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost, hs0_cost]; rfl
  have hrun_p14 : stepN 14 s0 = some p14 := by
    rw [stepN_cons 13 s0 p1 hp1, stepN_cons 12 p1 p2 hp2, stepN_cons 11 p2 p3 hp3, stepN_cons 10 p3 p4 hp4,
        stepN_cons 9 p4 p5 hp5, stepN_cons 8 p5 p6 hp6, stepN_cons 7 p6 p7 hp7, stepN_cons 6 p7 p8 hp8,
        stepN_cons 5 p8 p9 hp9, stepN_cons 4 p9 p10 hp10, stepN_cons 3 p10 p11 hp11, stepN_cons 2 p11 p12 hp12,
        stepN_cons 1 p12 p13 hp13, stepN_cons 0 p13 p14 hp14, stepN_zero]
  have hp14_regs : ∀ r, p14.getReg r = initMachineRegsAt seatsFrame [t].length cmd a0 a1 0#64 r := by
    intro r
    cases r <;> (
      simp only [hp14_reg, hp13_reg, hp12_reg, hp11_reg, hp10_reg, hp9_reg, hp8_reg, hp7_reg,
                 hp6_reg, hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]
      try rw [hp13_pc]
      try rw [hp6_x2]
      try rw [hp9_x10]
      try rw [hp10_x10]
      rfl)

  -- === ASSUME-GUARANTEE CHILD CALL 0: gw_seats via relocatable_call_lemma_getReg ===
  have hs0_base : CodeAllBase s0.code :=
    codeAllBase_loadWords CODE_BASE candidateWords candidateWords_allBase
  have hs0_clean : ExtStateClean s0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp14_clean : ExtStateClean p14 :=
    stepN_preserves_extStateClean hs0_base hs0_clean hrun_p14
  obtain ⟨stS, cS, s1, hs1_run, hs1_pc, hs1_code', hs1_cost, hcS_le, _, _, hseats_sem, hs1_frame⟩ :=
    WrelaCore.Constitution.relocatable_call_lemma_getReg
      gw_seats_contract (gwSeats_domain_of_one t) hp14_pc hp14_regs hp14_clean
      (by rw [hp14_code]; exact seats_code_extends)
      (by rw [hp14_mem]; exact memAgrees_seats_in _ t)
  have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by rw [hs1_code', hp14_code]
  -- Preserved reads in s1.mem across gw_seats call (seatsWriteRegion = [0x40008100, 0x40008400))
  have hs1_in0 : readDword s1.mem IN_BASE = t := by
    rw [readDword_of_framePreserves hs1_frame (inAddrRange_false_dword 0x40008100#64 0x300 IN_BASE (by decide) (by decide)), hp14_mem,
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  have hs1_in1 : readDword s1.mem (IN_BASE + 8#64) = b0 := by
    rw [readDword_of_framePreserves hs1_frame (inAddrRange_false_dword 0x40008100#64 0x300 (IN_BASE + 8#64) (by decide) (by decide)), hp14_mem,
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 1 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  have hs1_in2 : readDword s1.mem (IN_BASE + 16#64) = b1 := by
    rw [readDword_of_framePreserves hs1_frame (inAddrRange_false_dword 0x40008100#64 0x300 (IN_BASE + 16#64) (by decide) (by decide)), hp14_mem,
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 2 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  have hs1_in3 : readDword s1.mem (IN_BASE + 24#64) = b2 := by
    rw [readDword_of_framePreserves hs1_frame (inAddrRange_false_dword 0x40008100#64 0x300 (IN_BASE + 24#64) (by decide) (by decide)), hp14_mem,
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 3 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  have hs1_in4 : readDword s1.mem (IN_BASE + 32#64) = b3 := by
    rw [readDword_of_framePreserves hs1_frame (inAddrRange_false_dword 0x40008100#64 0x300 (IN_BASE + 32#64) (by decide) (by decide)), hp14_mem,
        rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
    exact readDword_initPureMem [t, b0, b1, b2, b3] 4 (by simp) (by unfold MAX_ARRAY_LEN; simp)
  have hs1_ra : readDword s1.mem 0x4000a000#64 = HALT_ADDR := by
    rw [readDword_of_framePreserves hs1_frame (inAddrRange_false_dword 0x40008100#64 0x300 0x4000a000#64 (by decide) (by decide)), hp14_mem,
        rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]

  -- Word 14 (seats_ret): BNE x10, x0, rollback (296)
  have hs1_pc' : s1.pc = CODE_BASE + 56#64 := hs1_pc
  have hbr14_raw := step_BNE s1 .x10 .x0 296#13 (by rw [hs1_code, hs1_pc']; exact hm14) (by decide) (fun _ => by rw [hs1_pc']; rfl)
  by_cases hs1_ok : s1.getReg .x10 = 0#64
  · -- === gw_seats ACCEPTED! Route effect -> gw_ledger ===
    have hne_s : (s1.getReg .x10 != s1.getReg .x0) = false := by rw [hs1_ok]; rfl
    rw [hne_s] at hbr14_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr14_raw
    obtain ⟨m1, hm1_s, hm1_pc', hm1_code', hm1_mem', hm1_cost, hm1_reg⟩ := mk_step_pc hbr14_raw
    have hm1_pc : m1.pc = CODE_BASE + 60#64 := by rw [hm1_pc', hs1_pc']; rfl
    have hm1_code : m1.code = loadWords CODE_BASE candidateWords := by rw [hm1_code', hs1_code]
    -- Extract exact seats post-state & emitted effect from gwSeats_accept_inv!
    have hseats_inv := gwSeats_accept_inv t cmd a0 a1 _ hseats_sem hs1_ok
    have hex_seats : ∃ (t' effTag effBuyer : Word),
        readOutWordsAt seatsFrame.outBase s1.mem 1 = [t'] ∧
        readEffectsAt seatsFrame.effectBase s1.mem (s1.getReg .x12).toNat =
          [{ tag := effTag, arg0 := effBuyer, arg1 := 10#64, arg2 := 0#64 }] ∧
        ((cmd = 0#64 ∧ effTag = 0#64 ∧ effBuyer = a0 ∧
          ∃ s : Nat, s < 64 ∧ t.getLsbD s = false ∧ t' = t ||| (1#64 <<< s) ∧
          denoteMachineValid gwSeatsSpec [t] 0#64 a0 0#64 0#64
            { status := s1.getReg .x10, reply := s1.getReg .x11,
              postState := [t'], effects := [{ tag := 0#64, arg0 := a0, arg1 := 10#64, arg2 := 0#64 }] }) ∨
         (cmd = 1#64 ∧ effTag = 1#64 ∧ effBuyer = a1 ∧
          a0.toNat < 64 ∧ t.getLsbD a0.toNat = true ∧ t' = t &&& ~~~(1#64 <<< a0.toNat) ∧
          denoteMachineValid gwSeatsSpec [t] 1#64 a0 a1 0#64
            { status := s1.getReg .x10, reply := s1.getReg .x11,
              postState := [t'], effects := [{ tag := 1#64, arg0 := a1, arg1 := 10#64, arg2 := 0#64 }] })) := by
      rcases hseats_inv with ⟨rfl, s, hs64, hunset, hps, heff, hsem0⟩ | ⟨rfl, hs64, hset, hps, heff, hsem1⟩
      · refine ⟨t ||| (1#64 <<< s), 0#64, a0, hps, heff, Or.inl ⟨rfl, rfl, rfl, s, hs64, hunset, rfl, ?_⟩⟩
        rw [← hps, ← heff]; exact hsem0
      · refine ⟨t &&& ~~~(1#64 <<< a0.toNat), 1#64, a1, hps, heff, Or.inr ⟨rfl, rfl, rfl, hs64, hset, rfl, ?_⟩⟩
        rw [← hps, ← heff]; exact hsem1
    obtain ⟨t', effTag, effBuyer, hseats_out, hseats_eff, hseats_cases⟩ := hex_seats
    have ht'_read : readDword s1.mem 0x40008100#64 = t' := by
      change [readDword s1.mem 0x40008100#64] = [t'] at hseats_out
      exact List.cons.inj hseats_out |>.1
    obtain ⟨_, heff_tag, heff_buyer, heff_amt, _⟩ :=
      readEffectsAt_eq_singleton_elim seatsFrame.effectBase s1.mem (s1.getReg .x12).toNat _ hseats_eff

    -- Words 15..36: save seats_reply, copy bal[0..3] -> ledgerFrame.inBase, load effect args, set ABI regs
    obtain ⟨m2, hm2_s, hm2_pc', hm2_code', hm2_mem', hm2_cost, hm2_reg⟩ :=
      mk_step_reg (by decide) (step_LUI m1 .x5 0x4000a#20 (by rw [hm1_code, hm1_pc]; exact hm15))
    have hm2_pc : m2.pc = CODE_BASE + 64#64 := by rw [hm2_pc', hm1_pc]; rfl
    have hm2_x5 : m2.getReg .x5 = 0x4000a000#64 := by rw [hm2_reg]; rfl
    have hm2_x11 : m2.getReg .x11 = s1.getReg .x11 := by simp [hm2_reg, hm1_reg]
    obtain ⟨m3, hm3_s, hm3_pc', hm3_code', hm3_mem', hm3_cost, hm3_reg⟩ :=
      mk_step_mem (step_SD m2 .x5 .x11 8#12 (by rw [hm2_code', hm1_code, hm2_pc]; exact hm16) (by rw [hm2_x5]; decide))
    have hm3_pc : m3.pc = CODE_BASE + 68#64 := by rw [hm3_pc', hm2_pc]; rfl
    obtain ⟨m4, hm4_s, hm4_pc', hm4_code', hm4_mem', hm4_cost, hm4_reg⟩ :=
      mk_step_reg (by decide) (step_LUI m3 .x5 0x40000#20 (by rw [hm3_code', hm2_code', hm1_code, hm3_pc]; exact hm17))
    have hm4_pc : m4.pc = CODE_BASE + 72#64 := by rw [hm4_pc', hm3_pc]; rfl
    have hm4_x5 : m4.getReg .x5 = IN_BASE := by rw [hm4_reg]; rfl
    obtain ⟨m5, hm5_s, hm5_pc', hm5_code', hm5_mem', hm5_cost, hm5_reg⟩ :=
      mk_step_reg (by decide) (step_LUI m4 .x10 0x40009#20 (by rw [hm4_code', hm3_code', hm2_code', hm1_code, hm4_pc]; exact hm18))
    have hm5_pc : m5.pc = CODE_BASE + 76#64 := by rw [hm5_pc', hm4_pc]; rfl
    have hm5_x5 : m5.getReg .x5 = IN_BASE := by simp [hm5_reg, hm4_x5]
    have hm5_x10 : m5.getReg .x10 = 0x40009000#64 := by rw [hm5_reg]; rfl
    obtain ⟨m6, hm6_s, hm6_pc', hm6_code', hm6_mem', hm6_cost, hm6_reg⟩ :=
      mk_step_reg (by decide) (step_LD m5 .x6 .x5 8#12 (by rw [hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm5_pc]; exact hm19) (by rw [hm5_x5]; decide))
    have hm6_pc : m6.pc = CODE_BASE + 80#64 := by rw [hm6_pc', hm5_pc]; rfl
    have hm6_x6 : m6.getReg .x6 = b0 := by
      rw [hm6_reg]; simp only [↓reduceIte, hm5_x5, hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem', hm2_x5]
      rw [rd_wd_step _ _ _ _ (by decide)]; exact hs1_in1
    have hm6_x10 : m6.getReg .x10 = 0x40009000#64 := by simp [hm6_reg, hm5_x10]
    obtain ⟨m7, hm7_s, hm7_pc', hm7_code', hm7_mem', hm7_cost, hm7_reg⟩ :=
      mk_step_mem (step_SD m6 .x10 .x6 0#12 (by rw [hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm6_pc]; exact hm20) (by rw [hm6_x10]; decide))
    have hm7_pc : m7.pc = CODE_BASE + 84#64 := by rw [hm7_pc', hm6_pc]; rfl
    have hm7_x5 : m7.getReg .x5 = IN_BASE := by simp [hm7_reg, hm6_reg, hm5_x5]
    obtain ⟨m8, hm8_s, hm8_pc', hm8_code', hm8_mem', hm8_cost, hm8_reg⟩ :=
      mk_step_reg (by decide) (step_LD m7 .x6 .x5 16#12 (by rw [hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm7_pc]; exact hm21) (by rw [hm7_x5]; decide))
    have hm8_pc : m8.pc = CODE_BASE + 88#64 := by rw [hm8_pc', hm7_pc]; rfl
    have hm8_x6 : m8.getReg .x6 = b1 := by
      rw [hm8_reg]; simp only [↓reduceIte, hm7_x5, hm7_mem', hm6_mem', hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem', hm6_x10, hm2_x5]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hs1_in2
    have hm8_x10 : m8.getReg .x10 = 0x40009000#64 := by simp [hm8_reg, hm7_reg, hm6_x10]
    obtain ⟨m9, hm9_s, hm9_pc', hm9_code', hm9_mem', hm9_cost, hm9_reg⟩ :=
      mk_step_mem (step_SD m8 .x10 .x6 8#12 (by rw [hm8_code', hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm8_pc]; exact hm22) (by rw [hm8_x10]; decide))
    have hm9_pc : m9.pc = CODE_BASE + 92#64 := by rw [hm9_pc', hm8_pc]; rfl
    have hm9_x5 : m9.getReg .x5 = IN_BASE := by simp [hm9_reg, hm8_reg, hm7_x5]
    obtain ⟨m10, hm10_s, hm10_pc', hm10_code', hm10_mem', hm10_cost, hm10_reg⟩ :=
      mk_step_reg (by decide) (step_LD m9 .x6 .x5 24#12 (by rw [hm9_code', hm8_code', hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm9_pc]; exact hm23) (by rw [hm9_x5]; decide))
    have hm10_pc : m10.pc = CODE_BASE + 96#64 := by rw [hm10_pc', hm9_pc]; rfl
    have hm10_x6 : m10.getReg .x6 = b2 := by
      rw [hm10_reg]; simp only [↓reduceIte, hm9_x5, hm9_mem', hm8_mem', hm7_mem', hm6_mem', hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem', hm8_x10, hm6_x10, hm2_x5]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hs1_in3
    have hm10_x10 : m10.getReg .x10 = 0x40009000#64 := by simp [hm10_reg, hm9_reg, hm8_x10]
    obtain ⟨m11, hm11_s, hm11_pc', hm11_code', hm11_mem', hm11_cost, hm11_reg⟩ :=
      mk_step_mem (step_SD m10 .x10 .x6 16#12 (by rw [hm10_code', hm9_code', hm8_code', hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm10_pc]; exact hm24) (by rw [hm10_x10]; decide))
    have hm11_pc : m11.pc = CODE_BASE + 100#64 := by rw [hm11_pc', hm10_pc]; rfl
    have hm11_x5 : m11.getReg .x5 = IN_BASE := by simp [hm11_reg, hm10_reg, hm9_x5]
    obtain ⟨m12, hm12_s, hm12_pc', hm12_code', hm12_mem', hm12_cost, hm12_reg⟩ :=
      mk_step_reg (by decide) (step_LD m11 .x6 .x5 32#12 (by rw [hm11_code', hm10_code', hm9_code', hm8_code', hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm11_pc]; exact hm25) (by rw [hm11_x5]; decide))
    have hm12_pc : m12.pc = CODE_BASE + 104#64 := by rw [hm12_pc', hm11_pc]; rfl
    have hm12_x6 : m12.getReg .x6 = b3 := by
      rw [hm12_reg]; simp only [↓reduceIte, hm11_x5, hm11_mem', hm10_mem', hm9_mem', hm8_mem', hm7_mem', hm6_mem', hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem', hm10_x10, hm8_x10, hm6_x10, hm2_x5]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hs1_in4
    have hm12_x10 : m12.getReg .x10 = 0x40009000#64 := by simp [hm12_reg, hm11_reg, hm10_x10]
    obtain ⟨m13, hm13_s, hm13_pc', hm13_code', hm13_mem', hm13_cost, hm13_reg⟩ :=
      mk_step_mem (step_SD m12 .x10 .x6 24#12 (by rw [hm12_code', hm11_code', hm10_code', hm9_code', hm8_code', hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code, hm12_pc]; exact hm26) (by rw [hm12_x10]; decide))
    have hm13_pc : m13.pc = CODE_BASE + 108#64 := by rw [hm13_pc', hm12_pc]; rfl
    have hm13_code : m13.code = loadWords CODE_BASE candidateWords := by
      rw [hm13_code', hm12_code', hm11_code', hm10_code', hm9_code', hm8_code', hm7_code', hm6_code', hm5_code', hm4_code', hm3_code', hm2_code', hm1_code]
    have hm13_mem : m13.mem =
        writeDword (writeDword (writeDword (writeDword
          (writeDword s1.mem 0x4000a008#64 (s1.getReg .x11))
          0x40009000#64 b0) 0x40009008#64 b1) 0x40009010#64 b2) 0x40009018#64 b3 := by
      rw [hm13_mem', hm12_mem', hm11_mem', hm10_mem', hm9_mem', hm8_mem', hm7_mem', hm6_mem', hm5_mem', hm4_mem', hm3_mem', hm2_mem', hm1_mem',
          hm12_x10, hm10_x10, hm8_x10, hm6_x10, hm2_x5, hm12_x6, hm10_x6, hm8_x6, hm6_x6, hm2_x11]; rfl
    have hrun_m13 : stepN 13 s1 = some m13 := by
      rw [stepN_cons 12 s1 m1 hm1_s, stepN_cons 11 m1 m2 hm2_s, stepN_cons 10 m2 m3 hm3_s, stepN_cons 9 m3 m4 hm4_s,
          stepN_cons 8 m4 m5 hm5_s, stepN_cons 7 m5 m6 hm6_s, stepN_cons 6 m6 m7 hm7_s, stepN_cons 5 m7 m8 hm8_s,
          stepN_cons 4 m8 m9 hm9_s, stepN_cons 3 m9 m10 hm10_s, stepN_cons 2 m10 m11 hm11_s, stepN_cons 1 m11 m12 hm12_s,
          stepN_cons 0 m12 m13 hm13_s, stepN_zero]
    have hm13_cost' : m13.cost = s1.cost + { alu := 3, mem := 9, branch := 1, mulDiv := 0 } := by
      rw [hm13_cost, hm12_cost, hm11_cost, hm10_cost, hm9_cost, hm8_cost, hm7_cost, hm6_cost, hm5_cost, hm4_cost, hm3_cost, hm2_cost, hm1_cost]
      repeat rw [CostVec.add_assoc]
      rfl
    have hm13_x10 : m13.getReg .x10 = 0x40009000#64 := by simp [hm13_reg, hm12_x10]

    -- Words 27..36: load seats effect (tag, buyer, 10) & set ledger ABI regs
    obtain ⟨m14, hm14_s, hm14_pc', hm14_code', hm14_mem', hm14_cost, hm14_reg⟩ :=
      mk_step_reg (by decide) (step_LUI m13 .x5 0x40008#20 (by rw [hm13_code, hm13_pc]; exact hm27))
    have hm14_pc : m14.pc = CODE_BASE + 112#64 := by rw [hm14_pc', hm13_pc]; rfl
    have hm14_x5 : m14.getReg .x5 = 0x40008000#64 := by rw [hm14_reg]; rfl
    obtain ⟨m15, hm15_s, hm15_pc', hm15_code', hm15_mem', hm15_cost, hm15_reg⟩ :=
      mk_step_reg (by decide) (step_LD m14 .x12 .x5 512#12 (by rw [hm14_code', hm13_code, hm14_pc]; exact hm28) (by rw [hm14_x5]; decide))
    have hm15_pc : m15.pc = CODE_BASE + 116#64 := by rw [hm15_pc', hm14_pc]; rfl
    have hm15_x12 : m15.getReg .x12 = effTag := by
      rw [hm15_reg]; simp only [↓reduceIte, hm14_x5, hm14_mem', hm13_mem]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact heff_tag
    have hm15_x5 : m15.getReg .x5 = 0x40008000#64 := by simp [hm15_reg, hm14_x5]
    obtain ⟨m16, hm16_s, hm16_pc', hm16_code', hm16_mem', hm16_cost, hm16_reg⟩ :=
      mk_step_reg (by decide) (step_LD m15 .x13 .x5 520#12 (by rw [hm15_code', hm14_code', hm13_code, hm15_pc]; exact hm29) (by rw [hm15_x5]; decide))
    have hm16_pc : m16.pc = CODE_BASE + 120#64 := by rw [hm16_pc', hm15_pc]; rfl
    have hm16_x13 : m16.getReg .x13 = effBuyer := by
      rw [hm16_reg]; simp only [↓reduceIte, hm15_x5, hm15_mem', hm14_mem', hm13_mem]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact heff_buyer
    have hm16_x5 : m16.getReg .x5 = 0x40008000#64 := by simp [hm16_reg, hm15_x5]
    obtain ⟨m17, hm17_s, hm17_pc', hm17_code', hm17_mem', hm17_cost, hm17_reg⟩ :=
      mk_step_reg (by decide) (step_LD m16 .x14 .x5 528#12 (by rw [hm16_code', hm15_code', hm14_code', hm13_code, hm16_pc]; exact hm30) (by rw [hm16_x5]; decide))
    have hm17_pc : m17.pc = CODE_BASE + 124#64 := by rw [hm17_pc', hm16_pc]; rfl
    have hm17_x14 : m17.getReg .x14 = 10#64 := by
      rw [hm17_reg]; simp only [↓reduceIte, hm16_x5, hm16_mem', hm15_mem', hm14_mem', hm13_mem]
      rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact heff_amt
    obtain ⟨m18, hm18_s, hm18_pc', hm18_code', hm18_mem', hm18_cost, hm18_reg⟩ :=
      mk_step_reg (by decide) (step_LUI m17 .x2 0x4000a#20 (by rw [hm17_code', hm16_code', hm15_code', hm14_code', hm13_code, hm17_pc]; exact hm31))
    have hm18_pc : m18.pc = CODE_BASE + 128#64 := by rw [hm18_pc', hm17_pc]; rfl
    have hm18_x2 : m18.getReg .x2 = 0x4000a000#64 := by rw [hm18_reg]; rfl
    obtain ⟨m19, hm19_s, hm19_pc', hm19_code', hm19_mem', hm19_cost, hm19_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI m18 .x2 .x2 0xff0#12 (by rw [hm18_code', hm17_code', hm16_code', hm15_code', hm14_code', hm13_code, hm18_pc]; exact hm32))
    have hm19_pc : m19.pc = CODE_BASE + 132#64 := by rw [hm19_pc', hm18_pc]; rfl
    have hm19_x2 : m19.getReg .x2 = ledgerFrame.spInit := by rw [hm19_reg]; simp only [↓reduceIte, hm18_x2]; rfl
    obtain ⟨m20, hm20_s, hm20_pc', hm20_code', hm20_mem', hm20_cost, hm20_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI m19 .x11 .x0 4#12 (by rw [hm19_code', hm18_code', hm17_code', hm16_code', hm15_code', hm14_code', hm13_code, hm19_pc]; exact hm33))
    have hm20_pc : m20.pc = CODE_BASE + 136#64 := by rw [hm20_pc', hm19_pc]; rfl
    obtain ⟨m21, hm21_s, hm21_pc', hm21_code', hm21_mem', hm21_cost, hm21_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI m20 .x15 .x0 0#12 (by rw [hm20_code', hm19_code', hm18_code', hm17_code', hm16_code', hm15_code', hm14_code', hm13_code, hm20_pc]; exact hm34))
    have hm21_pc : m21.pc = CODE_BASE + 140#64 := by rw [hm21_pc', hm20_pc]; rfl
    have hm21_x10 : m21.getReg .x10 = 0x40009000#64 := by simp [hm21_reg, hm20_reg, hm19_reg, hm18_reg, hm17_reg, hm16_reg, hm15_reg, hm14_reg, hm13_x10]
    obtain ⟨m22, hm22_s, hm22_pc', hm22_code', hm22_mem', hm22_cost, hm22_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI m21 .x16 .x10 256#12 (by rw [hm21_code', hm20_code', hm19_code', hm18_code', hm17_code', hm16_code', hm15_code', hm14_code', hm13_code, hm21_pc]; exact hm35))
    have hm22_pc : m22.pc = CODE_BASE + 144#64 := by rw [hm22_pc', hm21_pc]; rfl
    have hm22_x10 : m22.getReg .x10 = 0x40009000#64 := by simp [hm22_reg, hm21_x10]
    obtain ⟨m23, hm23_s, hm23_pc', hm23_code', hm23_mem', hm23_cost, hm23_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI m22 .x17 .x10 512#12 (by rw [hm22_code', hm21_code', hm20_code', hm19_code', hm18_code', hm17_code', hm16_code', hm15_code', hm14_code', hm13_code, hm22_pc]; exact hm36))
    have hm23_pc : m23.pc = CODE_BASE + 148#64 := by rw [hm23_pc', hm22_pc]; rfl
    have hm23_code : m23.code = loadWords CODE_BASE candidateWords := by
      rw [hm23_code', hm22_code', hm21_code', hm20_code', hm19_code', hm18_code', hm17_code', hm16_code', hm15_code', hm14_code', hm13_code]
    have hm23_mem : m23.mem = m13.mem := by
      rw [hm23_mem', hm22_mem', hm21_mem', hm20_mem', hm19_mem', hm18_mem', hm17_mem', hm16_mem', hm15_mem', hm14_mem']
    have hrun_m23 : stepN 23 s1 = some m23 :=
      stepN_trans hrun_m13 (by
        rw [stepN_cons 9 m13 m14 hm14_s, stepN_cons 8 m14 m15 hm15_s, stepN_cons 7 m15 m16 hm16_s,
            stepN_cons 6 m16 m17 hm17_s, stepN_cons 5 m17 m18 hm18_s, stepN_cons 4 m18 m19 hm19_s,
            stepN_cons 3 m19 m20 hm20_s, stepN_cons 2 m20 m21 hm21_s, stepN_cons 1 m21 m22 hm22_s,
            stepN_cons 0 m22 m23 hm23_s, stepN_zero])
    have hm23_cost' : m23.cost = s1.cost + { alu := 10, mem := 12, branch := 1, mulDiv := 0 } := by
      rw [hm23_cost, hm22_cost, hm21_cost, hm20_cost, hm19_cost, hm18_cost, hm17_cost, hm16_cost, hm15_cost, hm14_cost, hm13_cost']
      repeat rw [CostVec.add_assoc]
      rfl

    -- Words 37..57: zero the 21 non-ABI registers, then word 58: JAL x1, gw_ledger_entry
    obtain ⟨z1, hz1, hz1_pc', hz1_code', hz1_mem', hz1_cost, hz1_reg⟩ := mk_step_reg (by decide) (step_ADDI m23 .x3 .x0 0#12 (by rw [hm23_code, hm23_pc]; exact hm37))
    have hz1_pc : z1.pc = CODE_BASE + 152#64 := by rw [hz1_pc', hm23_pc]; rfl
    obtain ⟨z2, hz2, hz2_pc', hz2_code', hz2_mem', hz2_cost, hz2_reg⟩ := mk_step_reg (by decide) (step_ADDI z1 .x4 .x0 0#12 (by rw [hz1_code', hm23_code, hz1_pc]; exact hm38))
    have hz2_pc : z2.pc = CODE_BASE + 156#64 := by rw [hz2_pc', hz1_pc]; rfl
    obtain ⟨z3, hz3, hz3_pc', hz3_code', hz3_mem', hz3_cost, hz3_reg⟩ := mk_step_reg (by decide) (step_ADDI z2 .x5 .x0 0#12 (by rw [hz2_code', hz1_code', hm23_code, hz2_pc]; exact hm39))
    have hz3_pc : z3.pc = CODE_BASE + 160#64 := by rw [hz3_pc', hz2_pc]; rfl
    obtain ⟨z4, hz4, hz4_pc', hz4_code', hz4_mem', hz4_cost, hz4_reg⟩ := mk_step_reg (by decide) (step_ADDI z3 .x6 .x0 0#12 (by rw [hz3_code', hz2_code', hz1_code', hm23_code, hz3_pc]; exact hm40))
    have hz4_pc : z4.pc = CODE_BASE + 164#64 := by rw [hz4_pc', hz3_pc]; rfl
    obtain ⟨z5, hz5, hz5_pc', hz5_code', hz5_mem', hz5_cost, hz5_reg⟩ := mk_step_reg (by decide) (step_ADDI z4 .x7 .x0 0#12 (by rw [hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz4_pc]; exact hm41))
    have hz5_pc : z5.pc = CODE_BASE + 168#64 := by rw [hz5_pc', hz4_pc]; rfl
    obtain ⟨z6, hz6, hz6_pc', hz6_code', hz6_mem', hz6_cost, hz6_reg⟩ := mk_step_reg (by decide) (step_ADDI z5 .x8 .x0 0#12 (by rw [hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz5_pc]; exact hm42))
    have hz6_pc : z6.pc = CODE_BASE + 172#64 := by rw [hz6_pc', hz5_pc]; rfl
    obtain ⟨z7, hz7, hz7_pc', hz7_code', hz7_mem', hz7_cost, hz7_reg⟩ := mk_step_reg (by decide) (step_ADDI z6 .x9 .x0 0#12 (by rw [hz6_code', hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz6_pc]; exact hm43))
    have hz7_pc : z7.pc = CODE_BASE + 176#64 := by rw [hz7_pc', hz6_pc]; rfl
    obtain ⟨z8, hz8, hz8_pc', hz8_code', hz8_mem', hz8_cost, hz8_reg⟩ := mk_step_reg (by decide) (step_ADDI z7 .x18 .x0 0#12 (by rw [hz7_code', hz6_code', hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz7_pc]; exact hm44))
    have hz8_pc : z8.pc = CODE_BASE + 180#64 := by rw [hz8_pc', hz7_pc]; rfl
    obtain ⟨z9, hz9, hz9_pc', hz9_code', hz9_mem', hz9_cost, hz9_reg⟩ := mk_step_reg (by decide) (step_ADDI z8 .x19 .x0 0#12 (by rw [hz8_code', hz7_code', hz6_code', hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz8_pc]; exact hm45))
    have hz9_pc : z9.pc = CODE_BASE + 184#64 := by rw [hz9_pc', hz8_pc]; rfl
    obtain ⟨z10, hz10, hz10_pc', hz10_code', hz10_mem', hz10_cost, hz10_reg⟩ := mk_step_reg (by decide) (step_ADDI z9 .x20 .x0 0#12 (by rw [hz9_code', hz8_code', hz7_code', hz6_code', hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz9_pc]; exact hm46))
    have hz10_pc : z10.pc = CODE_BASE + 188#64 := by rw [hz10_pc', hz9_pc]; rfl
    obtain ⟨z11, hz11, hz11_pc', hz11_code', hz11_mem', hz11_cost, hz11_reg⟩ := mk_step_reg (by decide) (step_ADDI z10 .x21 .x0 0#12 (by rw [hz10_code', hz9_code', hz8_code', hz7_code', hz6_code', hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code, hz10_pc]; exact hm47))
    have hz11_pc : z11.pc = CODE_BASE + 192#64 := by rw [hz11_pc', hz10_pc]; rfl
    have hz11_code : z11.code = loadWords CODE_BASE candidateWords := by
      rw [hz11_code', hz10_code', hz9_code', hz8_code', hz7_code', hz6_code', hz5_code', hz4_code', hz3_code', hz2_code', hz1_code', hm23_code]
    have hz11_mem : z11.mem = m13.mem := by
      rw [hz11_mem', hz10_mem', hz9_mem', hz8_mem', hz7_mem', hz6_mem', hz5_mem', hz4_mem', hz3_mem', hz2_mem', hz1_mem', hm23_mem]
    have hrun_z11 : stepN 34 s1 = some z11 :=
      stepN_trans hrun_m23 (by
        rw [stepN_cons 10 m23 z1 hz1, stepN_cons 9 z1 z2 hz2, stepN_cons 8 z2 z3 hz3, stepN_cons 7 z3 z4 hz4,
            stepN_cons 6 z4 z5 hz5, stepN_cons 5 z5 z6 hz6, stepN_cons 4 z6 z7 hz7, stepN_cons 3 z7 z8 hz8,
            stepN_cons 2 z8 z9 hz9, stepN_cons 1 z9 z10 hz10, stepN_cons 0 z10 z11 hz11, stepN_zero])
    have hz11_cost' : z11.cost = s1.cost + { alu := 21, mem := 12, branch := 1, mulDiv := 0 } := by
      rw [hz11_cost, hz10_cost, hz9_cost, hz8_cost, hz7_cost, hz6_cost, hz5_cost, hz4_cost, hz3_cost, hz2_cost, hz1_cost, hm23_cost']
      repeat rw [CostVec.add_assoc]
      rfl
    obtain ⟨z12, hz12, hz12_pc', hz12_code', hz12_mem', hz12_cost, hz12_reg⟩ := mk_step_reg (by decide) (step_ADDI z11 .x22 .x0 0#12 (by rw [hz11_code, hz11_pc]; exact hm48))
    have hz12_pc : z12.pc = CODE_BASE + 196#64 := by rw [hz12_pc', hz11_pc]; rfl
    obtain ⟨z13, hz13, hz13_pc', hz13_code', hz13_mem', hz13_cost, hz13_reg⟩ := mk_step_reg (by decide) (step_ADDI z12 .x23 .x0 0#12 (by rw [hz12_code', hz11_code, hz12_pc]; exact hm49))
    have hz13_pc : z13.pc = CODE_BASE + 200#64 := by rw [hz13_pc', hz12_pc]; rfl
    obtain ⟨z14, hz14, hz14_pc', hz14_code', hz14_mem', hz14_cost, hz14_reg⟩ := mk_step_reg (by decide) (step_ADDI z13 .x24 .x0 0#12 (by rw [hz13_code', hz12_code', hz11_code, hz13_pc]; exact hm50))
    have hz14_pc : z14.pc = CODE_BASE + 204#64 := by rw [hz14_pc', hz13_pc]; rfl
    obtain ⟨z15, hz15, hz15_pc', hz15_code', hz15_mem', hz15_cost, hz15_reg⟩ := mk_step_reg (by decide) (step_ADDI z14 .x25 .x0 0#12 (by rw [hz14_code', hz13_code', hz12_code', hz11_code, hz14_pc]; exact hm51))
    have hz15_pc : z15.pc = CODE_BASE + 208#64 := by rw [hz15_pc', hz14_pc]; rfl
    obtain ⟨z16, hz16, hz16_pc', hz16_code', hz16_mem', hz16_cost, hz16_reg⟩ := mk_step_reg (by decide) (step_ADDI z15 .x26 .x0 0#12 (by rw [hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz15_pc]; exact hm52))
    have hz16_pc : z16.pc = CODE_BASE + 212#64 := by rw [hz16_pc', hz15_pc]; rfl
    obtain ⟨z17, hz17, hz17_pc', hz17_code', hz17_mem', hz17_cost, hz17_reg⟩ := mk_step_reg (by decide) (step_ADDI z16 .x27 .x0 0#12 (by rw [hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz16_pc]; exact hm53))
    have hz17_pc : z17.pc = CODE_BASE + 216#64 := by rw [hz17_pc', hz16_pc]; rfl
    obtain ⟨z18, hz18, hz18_pc', hz18_code', hz18_mem', hz18_cost, hz18_reg⟩ := mk_step_reg (by decide) (step_ADDI z17 .x28 .x0 0#12 (by rw [hz17_code', hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz17_pc]; exact hm54))
    have hz18_pc : z18.pc = CODE_BASE + 220#64 := by rw [hz18_pc', hz17_pc]; rfl
    obtain ⟨z19, hz19, hz19_pc', hz19_code', hz19_mem', hz19_cost, hz19_reg⟩ := mk_step_reg (by decide) (step_ADDI z18 .x29 .x0 0#12 (by rw [hz18_code', hz17_code', hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz18_pc]; exact hm55))
    have hz19_pc : z19.pc = CODE_BASE + 224#64 := by rw [hz19_pc', hz18_pc]; rfl
    obtain ⟨z20, hz20, hz20_pc', hz20_code', hz20_mem', hz20_cost, hz20_reg⟩ := mk_step_reg (by decide) (step_ADDI z19 .x30 .x0 0#12 (by rw [hz19_code', hz18_code', hz17_code', hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz19_pc]; exact hm56))
    have hz20_pc : z20.pc = CODE_BASE + 228#64 := by rw [hz20_pc', hz19_pc]; rfl
    obtain ⟨z21, hz21, hz21_pc', hz21_code', hz21_mem', hz21_cost, hz21_reg⟩ := mk_step_reg (by decide) (step_ADDI z20 .x31 .x0 0#12 (by rw [hz20_code', hz19_code', hz18_code', hz17_code', hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz20_pc]; exact hm57))
    have hz21_pc : z21.pc = CODE_BASE + 232#64 := by rw [hz21_pc', hz20_pc]; rfl
    obtain ⟨z22, hz22, hz22_pc', hz22_code', hz22_mem', hz22_cost, hz22_reg⟩ :=
      mk_step_reg (by decide) (step_JAL z21 .x1 464#21 (by rw [hz21_code', hz20_code', hz19_code', hz18_code', hz17_code', hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code, hz21_pc]; exact hm58) (by decide) (by rw [hz21_pc]; rfl))
    have hz22_pc : z22.pc = ledgerFrame.codeBase := by rw [hz22_pc', hz21_pc]; rfl
    have hz22_code : z22.code = loadWords CODE_BASE candidateWords := by
      rw [hz22_code', hz21_code', hz20_code', hz19_code', hz18_code', hz17_code', hz16_code', hz15_code', hz14_code', hz13_code', hz12_code', hz11_code]
    have hz22_mem : z22.mem = m13.mem := by
      rw [hz22_mem', hz21_mem', hz20_mem', hz19_mem', hz18_mem', hz17_mem', hz16_mem', hz15_mem', hz14_mem', hz13_mem', hz12_mem', hz11_mem]
    have hrun_z22 : stepN 45 s1 = some z22 :=
      stepN_trans hrun_z11 (by
        rw [stepN_cons 10 z11 z12 hz12, stepN_cons 9 z12 z13 hz13, stepN_cons 8 z13 z14 hz14,
            stepN_cons 7 z14 z15 hz15, stepN_cons 6 z15 z16 hz16, stepN_cons 5 z16 z17 hz17,
            stepN_cons 4 z17 z18 hz18, stepN_cons 3 z18 z19 hz19, stepN_cons 2 z19 z20 hz20,
            stepN_cons 1 z20 z21 hz21, stepN_cons 0 z21 z22 hz22, stepN_zero])
    have hz22_cost' : z22.cost = s1.cost + { alu := 31, mem := 12, branch := 2, mulDiv := 0 } := by
      rw [hz22_cost, hz21_cost, hz20_cost, hz19_cost, hz18_cost, hz17_cost, hz16_cost, hz15_cost, hz14_cost, hz13_cost, hz12_cost, hz11_cost']
      repeat rw [CostVec.add_assoc]
      rfl
    have hz22_regs : ∀ r, z22.getReg r = initMachineRegsAt ledgerFrame [b0, b1, b2, b3].length effTag effBuyer 10#64 0#64 r := by
      intro r
      cases r <;> (
        simp only [hz22_reg, hz21_reg, hz20_reg, hz19_reg, hz18_reg, hz17_reg, hz16_reg, hz15_reg,
                   hz14_reg, hz13_reg, hz12_reg, hz11_reg, hz10_reg, hz9_reg, hz8_reg, hz7_reg,
                   hz6_reg, hz5_reg, hz4_reg, hz3_reg, hz2_reg, hz1_reg, reduceCtorEq, ↓reduceIte]
        try rfl)
      · rw [hz21_pc]; rfl
      · simp only [hm23_reg, hm22_reg, hm21_reg, hm20_reg, reduceCtorEq, ↓reduceIte, hm19_x2]; rfl
      · simp only [hm23_reg, hm22_x10]; rfl
      · simp only [hm23_reg, hm22_reg, hm21_reg, hm20_reg, reduceCtorEq, ↓reduceIte]; rfl
      · simp only [hm23_reg, hm22_reg, hm21_reg, hm20_reg, hm19_reg, hm18_reg, hm17_reg, hm16_reg, reduceCtorEq, ↓reduceIte, hm15_x12]; rfl
      · simp only [hm23_reg, hm22_reg, hm21_reg, hm20_reg, hm19_reg, hm18_reg, hm17_reg, reduceCtorEq, ↓reduceIte, hm16_x13]; rfl
      · simp only [hm23_reg, hm22_reg, hm21_reg, hm20_reg, hm19_reg, hm18_reg, reduceCtorEq, ↓reduceIte, hm17_x14]; rfl
      · simp only [hm23_reg, hm22_reg, hm21_reg, reduceCtorEq, ↓reduceIte]; rfl
      · simp only [hm23_reg, hm22_reg, reduceCtorEq, ↓reduceIte, hm21_x10]; rfl
      · simp only [hm23_reg, ↓reduceIte, hm22_x10]; rfl

    -- === ASSUME-GUARANTEE CHILD CALL 1: gw_ledger via relocatable_call_lemma_getReg ===
    have hz22_clean : ExtStateClean z22 :=
      stepN_preserves_extStateClean hs0_base hs0_clean
        (stepN_trans (stepN_trans hrun_p14 hs1_run) hrun_z22)
    obtain ⟨stL, cL, s2, hs2_run, hs2_pc, hs2_code', hs2_cost, hcL_le, _, _, hledger_sem, hs2_frame⟩ :=
      WrelaCore.Constitution.relocatable_call_lemma_getReg
        gw_ledger_contract (gwLedger_domain_of_four b0 b1 b2 b3) hz22_pc hz22_regs hz22_clean
        (by rw [hz22_code]; exact ledger_code_extends)
        (by rw [hz22_mem, hm13_mem]; exact memAgrees_ledger_in _ b0 b1 b2 b3)
    have hs2_code : s2.code = loadWords CODE_BASE candidateWords := by rw [hs2_code', hz22_code]
    have hs2_pc' : s2.pc = CODE_BASE + 236#64 := hs2_pc
    -- Preserved reads across gw_ledger call (ledgerWriteRegion = [0x40009100, 0x40009400))
    have hs2_in0 : readDword s2.mem IN_BASE = t := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 IN_BASE (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hs1_in0
    have hs2_in1 : readDword s2.mem (IN_BASE + 8#64) = b0 := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 (IN_BASE + 8#64) (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hs1_in1
    have hs2_in2 : readDword s2.mem (IN_BASE + 16#64) = b1 := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 (IN_BASE + 16#64) (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hs1_in2
    have hs2_in3 : readDword s2.mem (IN_BASE + 24#64) = b2 := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 (IN_BASE + 24#64) (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hs1_in3
    have hs2_in4 : readDword s2.mem (IN_BASE + 32#64) = b3 := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 (IN_BASE + 32#64) (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hs1_in4
    have hs2_ra : readDword s2.mem 0x4000a000#64 = HALT_ADDR := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 0x4000a000#64 (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact hs1_ra
    have hs2_srep : readDword s2.mem 0x4000a008#64 = s1.getReg .x11 := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 0x4000a008#64 (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), readDword_writeDword_same]
    have hs2_seats_out : readDword s2.mem 0x40008100#64 = t' := by
      rw [readDword_of_framePreserves hs2_frame (inAddrRange_false_dword 0x40009100#64 0x300 0x40008100#64 (by decide) (by decide)), hz22_mem, hm13_mem,
          rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]
      exact ht'_read

    -- Word 59 (ledger_ret): BNE x10, x0, rollback (116)
    have hbr59_raw := step_BNE s2 .x10 .x0 116#13 (by rw [hs2_code, hs2_pc']; exact hm59) (by decide) (fun _ => by rw [hs2_pc']; rfl)
    by_cases hs2_ok : s2.getReg .x10 = 0#64
    · -- === gw_ledger ACCEPTED! Commit both frames + exposed payment_receipt (words 60..87) ===
      have hne_l : (s2.getReg .x10 != s2.getReg .x0) = false := by rw [hs2_ok]; rfl
      rw [hne_l] at hbr59_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hbr59_raw
      obtain ⟨c0, hc0_s, hc0_pc', hc0_code', hc0_mem', hc0_cost, hc0_reg⟩ := mk_step_pc hbr59_raw
      have hc0_pc : c0.pc = CODE_BASE + 240#64 := by rw [hc0_pc', hs2_pc']; rfl
      have hc0_code : c0.code = loadWords CODE_BASE candidateWords := by rw [hc0_code', hs2_code]
      -- Extract ledger outputs & preserved composite invariant via gwLedger_*_accept_inv!
      have hex_led : ∃ (b0' b1' b2' b3' nb : Word),
          readOutWordsAt ledgerFrame.outBase s2.mem 4 = [b0', b1', b2', b3'] ∧
          readEffectsAt ledgerFrame.effectBase s2.mem (s2.getReg .x12).toNat =
            [{ tag := 0#64, arg0 := effBuyer, arg1 := nb, arg2 := 0#64 }] ∧
          b1' = BitVec.ofNat 64 (popcountNat t') * 10#64 := by
        rcases hseats_cases with ⟨_, rfl, _, s, hs64, hunset, rfl, _⟩ | ⟨_, rfl, _, hs64, hset, rfl, _⟩
        · obtain ⟨b0', b2', b3', nb, hps, heff⟩ := gwLedger_debit_accept_inv b0 b1 b2 b3 effBuyer _ hledger_sem hs2_ok
          exact ⟨b0', b1 + 10#64, b2', b3', nb, hps, heff, inv_preserved_book t b1 s hs64 hunset hinv⟩
        · obtain ⟨b0', b2', b3', nb, hps, heff⟩ := gwLedger_refund_accept_inv b0 b1 b2 b3 effBuyer _ hledger_sem hs2_ok
          exact ⟨b0', b1 - 10#64, b2', b3', nb, hps, heff, inv_preserved_cancel t b1 a0.toNat hs64 hset hinv⟩
      obtain ⟨b0', b1', b2', b3', nb, hled_out, hled_eff, hinv_post⟩ := hex_led
      have hled_out' : readDword s2.mem 0x40009100#64 = b0' ∧ readDword s2.mem 0x40009108#64 = b1' ∧
          readDword s2.mem 0x40009110#64 = b2' ∧ readDword s2.mem 0x40009118#64 = b3' := by
        change [readDword s2.mem 0x40009100#64, readDword s2.mem 0x40009108#64,
                readDword s2.mem 0x40009110#64, readDword s2.mem 0x40009118#64] = [b0', b1', b2', b3'] at hled_out
        simp only [List.cons.injEq, and_true] at hled_out
        exact hled_out
      obtain ⟨_, hled_e0, hled_e1, hled_e2, hled_e3⟩ :=
        readEffectsAt_eq_singleton_elim ledgerFrame.effectBase s2.mem (s2.getReg .x12).toNat _ hled_eff

      -- Words 60..72: copy seats.out[0] & ledger.out[0..3] -> OUT_BASE[0..4]
      obtain ⟨c1, hc1_s, hc1_pc', hc1_code', hc1_mem', hc1_cost, hc1_reg⟩ :=
        mk_step_reg (by decide) (step_LUI c0 .x5 0x40008#20 (by rw [hc0_code, hc0_pc]; exact hm60))
      have hc1_pc : c1.pc = CODE_BASE + 244#64 := by rw [hc1_pc', hc0_pc]; rfl
      have hc1_x5 : c1.getReg .x5 = 0x40008000#64 := by rw [hc1_reg]; rfl
      obtain ⟨c2, hc2_s, hc2_pc', hc2_code', hc2_mem', hc2_cost, hc2_reg⟩ :=
        mk_step_reg (by decide) (step_LUI c1 .x16 0x40004#20 (by rw [hc1_code', hc0_code, hc1_pc]; exact hm61))
      have hc2_pc : c2.pc = CODE_BASE + 248#64 := by rw [hc2_pc', hc1_pc]; rfl
      have hc2_x5 : c2.getReg .x5 = 0x40008000#64 := by simp [hc2_reg, hc1_x5]
      have hc2_x16 : c2.getReg .x16 = OUT_BASE := by rw [hc2_reg]; rfl
      obtain ⟨c3, hc3_s, hc3_pc', hc3_code', hc3_mem', hc3_cost, hc3_reg⟩ :=
        mk_step_reg (by decide) (step_LD c2 .x6 .x5 256#12 (by rw [hc2_code', hc1_code', hc0_code, hc2_pc]; exact hm62) (by rw [hc2_x5]; decide))
      have hc3_pc : c3.pc = CODE_BASE + 252#64 := by rw [hc3_pc', hc2_pc]; rfl
      have hc3_x6 : c3.getReg .x6 = t' := by rw [hc3_reg]; simp only [↓reduceIte, hc2_x5, hc2_mem', hc1_mem', hc0_mem']; exact hs2_seats_out
      have hc3_x16 : c3.getReg .x16 = OUT_BASE := by simp [hc3_reg, hc2_x16]
      obtain ⟨c4, hc4_s, hc4_pc', hc4_code', hc4_mem', hc4_cost, hc4_reg⟩ :=
        mk_step_mem (step_SD c3 .x16 .x6 0#12 (by rw [hc3_code', hc2_code', hc1_code', hc0_code, hc3_pc]; exact hm63) (by rw [hc3_x16]; decide))
      have hc4_pc : c4.pc = CODE_BASE + 256#64 := by rw [hc4_pc', hc3_pc]; rfl
      obtain ⟨c5, hc5_s, hc5_pc', hc5_code', hc5_mem', hc5_cost, hc5_reg⟩ :=
        mk_step_reg (by decide) (step_LUI c4 .x5 0x40009#20 (by rw [hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc4_pc]; exact hm64))
      have hc5_pc : c5.pc = CODE_BASE + 260#64 := by rw [hc5_pc', hc4_pc]; rfl
      have hc5_x5 : c5.getReg .x5 = 0x40009000#64 := by rw [hc5_reg]; rfl
      obtain ⟨c6, hc6_s, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg⟩ :=
        mk_step_reg (by decide) (step_LD c5 .x6 .x5 256#12 (by rw [hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc5_pc]; exact hm65) (by rw [hc5_x5]; decide))
      have hc6_pc : c6.pc = CODE_BASE + 264#64 := by rw [hc6_pc', hc5_pc]; rfl
      have hc6_x6 : c6.getReg .x6 = b0' := by
        rw [hc6_reg]; simp only [↓reduceIte, hc5_x5, hc5_mem', hc4_mem', hc3_mem', hc2_mem', hc1_mem', hc0_mem', hc3_x16]
        rw [rd_wd_step _ _ _ _ (by decide)]; exact hled_out'.1
      have hc6_x16 : c6.getReg .x16 = OUT_BASE := by simp [hc6_reg, hc5_reg, hc4_reg, hc3_x16]
      obtain ⟨c7, hc7_s, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
        mk_step_mem (step_SD c6 .x16 .x6 8#12 (by rw [hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc6_pc]; exact hm66) (by rw [hc6_x16]; decide))
      have hc7_pc : c7.pc = CODE_BASE + 268#64 := by rw [hc7_pc', hc6_pc]; rfl
      have hc7_x5 : c7.getReg .x5 = 0x40009000#64 := by simp [hc7_reg, hc6_reg, hc5_x5]
      obtain ⟨c8, hc8_s, hc8_pc', hc8_code', hc8_mem', hc8_cost, hc8_reg⟩ :=
        mk_step_reg (by decide) (step_LD c7 .x6 .x5 264#12 (by rw [hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc7_pc]; exact hm67) (by rw [hc7_x5]; decide))
      have hc8_pc : c8.pc = CODE_BASE + 272#64 := by rw [hc8_pc', hc7_pc]; rfl
      have hc8_x6 : c8.getReg .x6 = b1' := by
        rw [hc8_reg]; simp only [↓reduceIte, hc7_x5, hc7_mem', hc6_mem', hc5_mem', hc4_mem', hc3_mem', hc2_mem', hc1_mem', hc0_mem', hc6_x16, hc3_x16]
        rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hled_out'.2.1
      have hc8_x16 : c8.getReg .x16 = OUT_BASE := by simp [hc8_reg, hc7_reg, hc6_x16]
      obtain ⟨c9, hc9_s, hc9_pc', hc9_code', hc9_mem', hc9_cost, hc9_reg⟩ :=
        mk_step_mem (step_SD c8 .x16 .x6 16#12 (by rw [hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc8_pc]; exact hm68) (by rw [hc8_x16]; decide))
      have hc9_pc : c9.pc = CODE_BASE + 276#64 := by rw [hc9_pc', hc8_pc]; rfl
      have hc9_x5 : c9.getReg .x5 = 0x40009000#64 := by simp [hc9_reg, hc8_reg, hc7_x5]
      obtain ⟨c10, hc10_s, hc10_pc', hc10_code', hc10_mem', hc10_cost, hc10_reg⟩ :=
        mk_step_reg (by decide) (step_LD c9 .x6 .x5 272#12 (by rw [hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc9_pc]; exact hm69) (by rw [hc9_x5]; decide))
      have hc10_pc : c10.pc = CODE_BASE + 280#64 := by rw [hc10_pc', hc9_pc]; rfl
      have hc10_x6 : c10.getReg .x6 = b2' := by
        rw [hc10_reg]; simp only [↓reduceIte, hc9_x5, hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_mem', hc4_mem', hc3_mem', hc2_mem', hc1_mem', hc0_mem', hc8_x16, hc6_x16, hc3_x16]
        rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hled_out'.2.2.1
      have hc10_x16 : c10.getReg .x16 = OUT_BASE := by simp [hc10_reg, hc9_reg, hc8_x16]
      obtain ⟨c11, hc11_s, hc11_pc', hc11_code', hc11_mem', hc11_cost, hc11_reg⟩ :=
        mk_step_mem (step_SD c10 .x16 .x6 24#12 (by rw [hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc10_pc]; exact hm70) (by rw [hc10_x16]; decide))
      have hc11_pc : c11.pc = CODE_BASE + 284#64 := by rw [hc11_pc', hc10_pc]; rfl
      have hc11_x5 : c11.getReg .x5 = 0x40009000#64 := by simp [hc11_reg, hc10_reg, hc9_x5]
      obtain ⟨c12, hc12_s, hc12_pc', hc12_code', hc12_mem', hc12_cost, hc12_reg⟩ :=
        mk_step_reg (by decide) (step_LD c11 .x6 .x5 280#12 (by rw [hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc11_pc]; exact hm71) (by rw [hc11_x5]; decide))
      have hc12_pc : c12.pc = CODE_BASE + 288#64 := by rw [hc12_pc', hc11_pc]; rfl
      have hc12_x6 : c12.getReg .x6 = b3' := by
        rw [hc12_reg]; simp only [↓reduceIte, hc11_x5, hc11_mem', hc10_mem', hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_mem', hc4_mem', hc3_mem', hc2_mem', hc1_mem', hc0_mem', hc10_x16, hc8_x16, hc6_x16, hc3_x16]
        rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)]; exact hled_out'.2.2.2
      have hc12_x16 : c12.getReg .x16 = OUT_BASE := by simp [hc12_reg, hc11_reg, hc10_x16]
      obtain ⟨c13, hc13_s, hc13_pc', hc13_code', hc13_mem', hc13_cost, hc13_reg⟩ :=
        mk_step_mem (step_SD c12 .x16 .x6 32#12 (by rw [hc12_code', hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code, hc12_pc]; exact hm72) (by rw [hc12_x16]; decide))
      have hc13_pc : c13.pc = CODE_BASE + 292#64 := by rw [hc13_pc', hc12_pc]; rfl
      have hc13_code : c13.code = loadWords CODE_BASE candidateWords := by
        rw [hc13_code', hc12_code', hc11_code', hc10_code', hc9_code', hc8_code', hc7_code', hc6_code', hc5_code', hc4_code', hc3_code', hc2_code', hc1_code', hc0_code]
      have hc13_mem : c13.mem =
          writeDword (writeDword (writeDword (writeDword (writeDword s2.mem
            (OUT_BASE + BitVec.signExtend 64 0#12) t')
            (OUT_BASE + BitVec.signExtend 64 8#12) b0')
            (OUT_BASE + BitVec.signExtend 64 16#12) b1')
            (OUT_BASE + BitVec.signExtend 64 24#12) b2')
            (OUT_BASE + BitVec.signExtend 64 32#12) b3' := by
        rw [hc13_mem', hc12_mem', hc11_mem', hc10_mem', hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_mem', hc4_mem', hc3_mem', hc2_mem', hc1_mem', hc0_mem',
            hc12_x16, hc10_x16, hc8_x16, hc6_x16, hc3_x16, hc12_x6, hc10_x6, hc8_x6, hc6_x6, hc3_x6]
      have hc13_out : readOutWords c13.mem 5 = [t', b0', b1', b2', b3'] := by
        rw [hc13_mem]; exact router_out_five_write s2.mem t' b0' b1' b2' b3'
      have hc13_x5 : c13.getReg .x5 = 0x40009000#64 := by simp [hc13_reg, hc12_reg, hc11_x5]
      have hrun_c13 : stepN 14 s2 = some c13 := by
        rw [stepN_cons 13 s2 c0 hc0_s, stepN_cons 12 c0 c1 hc1_s, stepN_cons 11 c1 c2 hc2_s, stepN_cons 10 c2 c3 hc3_s,
            stepN_cons 9 c3 c4 hc4_s, stepN_cons 8 c4 c5 hc5_s, stepN_cons 7 c5 c6 hc6_s, stepN_cons 6 c6 c7 hc7_s,
            stepN_cons 5 c7 c8 hc8_s, stepN_cons 4 c8 c9 hc9_s, stepN_cons 3 c9 c10 hc10_s, stepN_cons 2 c10 c11 hc11_s,
            stepN_cons 1 c11 c12 hc12_s, stepN_cons 0 c12 c13 hc13_s, stepN_zero]
      have hc13_cost' : c13.cost = s2.cost + { alu := 3, mem := 10, branch := 1, mulDiv := 0 } := by
        rw [hc13_cost, hc12_cost, hc11_cost, hc10_cost, hc9_cost, hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost, hc0_cost]
        repeat rw [CostVec.add_assoc]
        rfl

      -- Words 73..87: copy ledger.eff -> EFFECT_BASE, restore host ra & seats_reply, return (0, seats_reply, 1)
      have hc13_rd_disj : ∀ (addr : Word),
          (addr = 0x40009200#64 ∨ addr = 0x40009208#64 ∨ addr = 0x40009210#64 ∨ addr = 0x40009218#64 ∨ addr = 0x4000a000#64 ∨ addr = 0x4000a008#64) →
          readDword c13.mem addr = readDword s2.mem addr := by
        intro addr ha; rw [hc13_mem]
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> (
          rw [rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
              rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide)])
      obtain ⟨c14, hc14_s, hc14_pc', hc14_code', hc14_mem', hc14_cost, hc14_reg⟩ :=
        mk_step_reg (by decide) (step_LUI c13 .x17 0x40006#20 (by rw [hc13_code, hc13_pc]; exact hm73))
      have hc14_pc : c14.pc = CODE_BASE + 296#64 := by rw [hc14_pc', hc13_pc]; rfl
      have hc14_x5 : c14.getReg .x5 = 0x40009000#64 := by simp [hc14_reg, hc13_x5]
      have hc14_x17 : c14.getReg .x17 = EFFECT_BASE := by rw [hc14_reg]; rfl
      obtain ⟨c15, hc15_s, hc15_pc', hc15_code', hc15_mem', hc15_cost, hc15_reg⟩ :=
        mk_step_reg (by decide) (step_LD c14 .x6 .x5 512#12 (by rw [hc14_code', hc13_code, hc14_pc]; exact hm74) (by rw [hc14_x5]; decide))
      have hc15_pc : c15.pc = CODE_BASE + 300#64 := by rw [hc15_pc', hc14_pc]; rfl
      have hc15_x6 : c15.getReg .x6 = 0#64 := by
        rw [hc15_reg]; simp only [↓reduceIte, hc14_x5, hc14_mem']
        rw [show 0x40009000#64 + BitVec.signExtend 64 512#12 = 0x40009200#64 from rfl, hc13_rd_disj 0x40009200#64 (Or.inl rfl)]; exact hled_e0
      have hc15_x17 : c15.getReg .x17 = EFFECT_BASE := by simp [hc15_reg, hc14_x17]
      obtain ⟨c16, hc16_s, hc16_pc', hc16_code', hc16_mem', hc16_cost, hc16_reg⟩ :=
        mk_step_mem (step_SD c15 .x17 .x6 0#12 (by rw [hc15_code', hc14_code', hc13_code, hc15_pc]; exact hm75) (by rw [hc15_x17]; decide))
      have hc16_pc : c16.pc = CODE_BASE + 304#64 := by rw [hc16_pc', hc15_pc]; rfl
      have hc16_x5 : c16.getReg .x5 = 0x40009000#64 := by simp [hc16_reg, hc15_reg, hc14_x5]
      obtain ⟨c17, hc17_s, hc17_pc', hc17_code', hc17_mem', hc17_cost, hc17_reg⟩ :=
        mk_step_reg (by decide) (step_LD c16 .x6 .x5 520#12 (by rw [hc16_code', hc15_code', hc14_code', hc13_code, hc16_pc]; exact hm76) (by rw [hc16_x5]; decide))
      have hc17_pc : c17.pc = CODE_BASE + 308#64 := by rw [hc17_pc', hc16_pc]; rfl
      have hc17_x6 : c17.getReg .x6 = effBuyer := by
        rw [hc17_reg]; simp only [↓reduceIte, hc16_x5, hc16_mem', hc15_mem', hc14_mem', hc15_x17]
        rw [show 0x40009000#64 + BitVec.signExtend 64 520#12 = 0x40009208#64 from rfl, rd_wd_step _ _ _ _ (by decide), hc13_rd_disj 0x40009208#64 (Or.inr (Or.inl rfl))]; exact hled_e1
      have hc17_x17 : c17.getReg .x17 = EFFECT_BASE := by simp [hc17_reg, hc16_reg, hc15_x17]
      obtain ⟨c18, hc18_s, hc18_pc', hc18_code', hc18_mem', hc18_cost, hc18_reg⟩ :=
        mk_step_mem (step_SD c17 .x17 .x6 8#12 (by rw [hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc17_pc]; exact hm77) (by rw [hc17_x17]; decide))
      have hc18_pc : c18.pc = CODE_BASE + 312#64 := by rw [hc18_pc', hc17_pc]; rfl
      have hc18_x5 : c18.getReg .x5 = 0x40009000#64 := by simp [hc18_reg, hc17_reg, hc16_x5]
      obtain ⟨c19, hc19_s, hc19_pc', hc19_code', hc19_mem', hc19_cost, hc19_reg⟩ :=
        mk_step_reg (by decide) (step_LD c18 .x6 .x5 528#12 (by rw [hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc18_pc]; exact hm78) (by rw [hc18_x5]; decide))
      have hc19_pc : c19.pc = CODE_BASE + 316#64 := by rw [hc19_pc', hc18_pc]; rfl
      have hc19_x6 : c19.getReg .x6 = nb := by
        rw [hc19_reg]; simp only [↓reduceIte, hc18_x5, hc18_mem', hc17_mem', hc16_mem', hc15_mem', hc14_mem', hc17_x17, hc15_x17]
        rw [show 0x40009000#64 + BitVec.signExtend 64 528#12 = 0x40009210#64 from rfl, rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), hc13_rd_disj 0x40009210#64 (Or.inr (Or.inr (Or.inl rfl)))]; exact hled_e2
      have hc19_x17 : c19.getReg .x17 = EFFECT_BASE := by simp [hc19_reg, hc18_reg, hc17_x17]
      obtain ⟨c20, hc20_s, hc20_pc', hc20_code', hc20_mem', hc20_cost, hc20_reg⟩ :=
        mk_step_mem (step_SD c19 .x17 .x6 16#12 (by rw [hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc19_pc]; exact hm79) (by rw [hc19_x17]; decide))
      have hc20_pc : c20.pc = CODE_BASE + 320#64 := by rw [hc20_pc', hc19_pc]; rfl
      have hc20_x5 : c20.getReg .x5 = 0x40009000#64 := by simp [hc20_reg, hc19_reg, hc18_x5]
      obtain ⟨c21, hc21_s, hc21_pc', hc21_code', hc21_mem', hc21_cost, hc21_reg⟩ :=
        mk_step_reg (by decide) (step_LD c20 .x6 .x5 536#12 (by rw [hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc20_pc]; exact hm80) (by rw [hc20_x5]; decide))
      have hc21_pc : c21.pc = CODE_BASE + 324#64 := by rw [hc21_pc', hc20_pc]; rfl
      have hc21_x6 : c21.getReg .x6 = 0#64 := by
        rw [hc21_reg]; simp only [↓reduceIte, hc20_x5, hc20_mem', hc19_mem', hc18_mem', hc17_mem', hc16_mem', hc15_mem', hc14_mem', hc19_x17, hc17_x17, hc15_x17]
        rw [show 0x40009000#64 + BitVec.signExtend 64 536#12 = 0x40009218#64 from rfl,
            rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
            hc13_rd_disj 0x40009218#64 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hled_e3
      have hc21_x17 : c21.getReg .x17 = EFFECT_BASE := by simp [hc21_reg, hc20_reg, hc19_x17]
      obtain ⟨c22, hc22_s, hc22_pc', hc22_code', hc22_mem', hc22_cost, hc22_reg⟩ :=
        mk_step_mem (step_SD c21 .x17 .x6 24#12 (by rw [hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc21_pc]; exact hm81) (by rw [hc21_x17]; decide))
      have hc22_pc : c22.pc = CODE_BASE + 328#64 := by rw [hc22_pc', hc21_pc]; rfl
      obtain ⟨c23, hc23_s, hc23_pc', hc23_code', hc23_mem', hc23_cost, hc23_reg⟩ :=
        mk_step_reg (by decide) (step_LUI c22 .x5 0x4000a#20 (by rw [hc22_code', hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc22_pc]; exact hm82))
      have hc23_pc : c23.pc = CODE_BASE + 332#64 := by rw [hc23_pc', hc22_pc]; rfl
      have hc23_x5 : c23.getReg .x5 = 0x4000a000#64 := by rw [hc23_reg]; rfl
      obtain ⟨c24, hc24_s, hc24_pc', hc24_code', hc24_mem', hc24_cost, hc24_reg⟩ :=
        mk_step_reg (by decide) (step_LD c23 .x1 .x5 0#12 (by rw [hc23_code', hc22_code', hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc23_pc]; exact hm83) (by rw [hc23_x5]; decide))
      have hc24_pc : c24.pc = CODE_BASE + 336#64 := by rw [hc24_pc', hc23_pc]; rfl
      have hc24_x1 : c24.getReg .x1 = HALT_ADDR := by
        rw [hc24_reg]; simp only [↓reduceIte, hc23_x5, hc23_mem', hc22_mem', hc21_mem', hc20_mem', hc19_mem', hc18_mem', hc17_mem', hc16_mem', hc15_mem', hc14_mem', hc21_x17, hc19_x17, hc17_x17, hc15_x17]
        rw [show 0x4000a000#64 + BitVec.signExtend 64 0#12 = 0x4000a000#64 from rfl,
            rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
            hc13_rd_disj 0x4000a000#64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
        exact hs2_ra
      have hc24_x5 : c24.getReg .x5 = 0x4000a000#64 := by simp [hc24_reg, hc23_x5]
      obtain ⟨c25, hc25_s, hc25_pc', hc25_code', hc25_mem', hc25_cost, hc25_reg⟩ :=
        mk_step_reg (by decide) (step_LD c24 .x11 .x5 8#12 (by rw [hc24_code', hc23_code', hc22_code', hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc24_pc]; exact hm84) (by rw [hc24_x5]; decide))
      have hc25_pc : c25.pc = CODE_BASE + 340#64 := by rw [hc25_pc', hc24_pc]; rfl
      have hc25_x11 : c25.getReg .x11 = s1.getReg .x11 := by
        rw [hc25_reg]; simp only [↓reduceIte, hc24_x5, hc24_mem', hc23_mem', hc22_mem', hc21_mem', hc20_mem', hc19_mem', hc18_mem', hc17_mem', hc16_mem', hc15_mem', hc14_mem', hc21_x17, hc19_x17, hc17_x17, hc15_x17]
        rw [show 0x4000a000#64 + BitVec.signExtend 64 8#12 = 0x4000a008#64 from rfl,
            rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide), rd_wd_step _ _ _ _ (by decide),
            hc13_rd_disj 0x4000a008#64 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]
        exact hs2_srep
      obtain ⟨c26, hc26_s, hc26_pc', hc26_code', hc26_mem', hc26_cost, hc26_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI c25 .x10 .x0 0#12 (by rw [hc25_code', hc24_code', hc23_code', hc22_code', hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc25_pc]; exact hm85))
      have hc26_pc : c26.pc = CODE_BASE + 344#64 := by rw [hc26_pc', hc25_pc]; rfl
      obtain ⟨c27, hc27_s, hc27_pc', hc27_code', hc27_mem', hc27_cost, hc27_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI c26 .x12 .x0 1#12 (by rw [hc26_code', hc25_code', hc24_code', hc23_code', hc22_code', hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc26_pc]; exact hm86))
      have hc27_pc : c27.pc = CODE_BASE + 348#64 := by rw [hc27_pc', hc26_pc]; rfl
      have hc27_x1 : c27.getReg .x1 = HALT_ADDR := by simp [hc27_reg, hc26_reg, hc25_reg, hc24_x1]
      have hc28_raw := step_JALR c27 .x0 .x1 0#12 (by rw [hc27_code', hc26_code', hc25_code', hc24_code', hc23_code', hc22_code', hc21_code', hc20_code', hc19_code', hc18_code', hc17_code', hc16_code', hc15_code', hc14_code', hc13_code, hc27_pc]; exact hm87) (by rw [hc27_x1]; rfl)
      simp only [MachineState.setReg_x0] at hc28_raw
      obtain ⟨c28, hc28_s, hc28_pc', _, hc28_mem', hc28_cost, hc28_reg⟩ := mk_step_pc hc28_raw
      have hrun_c28 : stepN 29 s2 = some c28 :=
        stepN_trans hrun_c13 (by
          rw [stepN_cons 14 c13 c14 hc14_s, stepN_cons 13 c14 c15 hc15_s, stepN_cons 12 c15 c16 hc16_s,
              stepN_cons 11 c16 c17 hc17_s, stepN_cons 10 c17 c18 hc18_s, stepN_cons 9 c18 c19 hc19_s,
              stepN_cons 8 c19 c20 hc20_s, stepN_cons 7 c20 c21 hc21_s, stepN_cons 6 c21 c22 hc22_s,
              stepN_cons 5 c22 c23 hc23_s, stepN_cons 4 c23 c24 hc24_s, stepN_cons 3 c24 c25 hc25_s,
              stepN_cons 2 c25 c26 hc26_s, stepN_cons 1 c26 c27 hc27_s, stepN_cons 0 c27 c28 hc28_s, stepN_zero])
      have hc28_cost' : c28.cost = s2.cost + { alu := 7, mem := 20, branch := 2, mulDiv := 0 } := by
        rw [hc28_cost, hc27_cost, hc26_cost, hc25_cost, hc24_cost, hc23_cost, hc22_cost, hc21_cost, hc20_cost, hc19_cost, hc18_cost, hc17_cost, hc16_cost, hc15_cost, hc14_cost, hc13_cost']
        repeat rw [CostVec.add_assoc]
        rfl
      have hc28_mem_fin : readEffects c28.mem 1 = [{ tag := 0#64, arg0 := effBuyer, arg1 := nb, arg2 := 0#64 }] ∧
          readOutWords c28.mem 5 = [t', b0', b1', b2', b3'] := by
        rw [hc28_mem', hc27_mem', hc26_mem', hc25_mem', hc24_mem', hc23_mem', hc22_mem', hc21_mem', hc20_mem', hc19_mem', hc18_mem', hc17_mem', hc16_mem', hc15_mem', hc14_mem',
            hc21_x17, hc19_x17, hc17_x17, hc15_x17, hc21_x6, hc19_x6, hc17_x6, hc15_x6]
        have ⟨he, ho⟩ := router_eff_write c13.mem 0#64 effBuyer nb 0#64
        exact ⟨he, ho.trans hc13_out⟩
      have hc28_x10 : c28.getReg .x10 = 0#64 := by simp only [hc28_reg, hc27_reg, hc26_reg, reduceCtorEq, ↓reduceIte]; rfl
      have hc28_x11 : c28.getReg .x11 = s1.getReg .x11 := by simp only [hc28_reg, hc27_reg, hc26_reg, reduceCtorEq, ↓reduceIte, hc25_x11]
      have hc28_x12 : c28.getReg .x12 = 1#64 := by simp only [hc28_reg, hc27_reg, ↓reduceIte]; rfl
      refine ⟨14 + stS + 45 + stL + 29, c28,
        stepN_trans (stepN_trans (stepN_trans (stepN_trans hrun_p14 hs1_run) hrun_z22) hs2_run) hrun_c28,
        by rw [hc28_pc', hc27_x1]; rfl, ?_, by rw [hc28_x12]; decide,
        by change composeDomain paymentGatewaySpec (readOutWords c28.mem 5); rw [hc28_mem_fin.2]; exact composeDomain_five t' b0' b1' b2' b3' hinv_post, ?_⟩
      · rw [hc28_cost', hs2_cost, hz22_cost', hs1_cost, hp14_cost']
        obtain ⟨sa, sm, sb, sd⟩ := hcS_le
        obtain ⟨la, lm, lb, ld⟩ := hcL_le
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gwSeatsBound, gwLedgerBound, candidateCostBound, AxisBound.eval, ceilDiv, natLog2] at sa sm sb sd la lm lb ld ⊢ <;> omega
      · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] cmd a0 a1 a2
          { status := c28.getReg .x10, reply := c28.getReg .x11,
            postState := readOutWords c28.mem 5, effects := readEffects c28.mem (c28.getReg .x12).toNat }
        rw [hc28_x10, hc28_x11, hc28_x12]
        have h1to : (1#64 : Word).toNat = 1 := rfl
        rw [h1to, hc28_mem_fin.1, hc28_mem_fin.2]
        rcases hseats_cases with ⟨rfl, rfl, rfl, _, _, _, _, hsem0⟩ | ⟨rfl, rfl, rfl, _, _, _, hsem1⟩
        · unfold denoteComposeValid
          refine ⟨_, hsem0, ?_⟩
          simp only [hs1_ok, ↓reduceIte]
          refine ⟨some ([t', b0', b1', b2', b3'], [{ tag := 0#64, arg0 := effBuyer, arg1 := nb, arg2 := 0#64 }]), ?_, rfl⟩
          change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
            [(0, { tag := 0#64, arg0 := effBuyer, arg1 := 10#64, arg2 := 0#64 })]
            [t', b0, b1, b2, b3] [] _
          unfold deliverQueueRelStep
          refine ⟨_, hledger_sem, ?_⟩
          simp only [hs2_ok, ↓reduceIte, hled_eff]
          have hled_out2 : readOutWordsAt ledgerFrame.outBase s2.mem (machineStateLen gwLedgerSpec) = [b0', b1', b2', b3'] := hled_out
          rw [hled_out2]
          change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 2)
            [(1, { tag := 0#64, arg0 := effBuyer, arg1 := nb, arg2 := 0#64 })]
            [t', b0', b1', b2', b3'] [] _
          rfl
        · unfold denoteComposeValid
          refine ⟨_, hsem1, ?_⟩
          simp only [hs1_ok, ↓reduceIte]
          refine ⟨some ([t', b0', b1', b2', b3'], [{ tag := 0#64, arg0 := effBuyer, arg1 := nb, arg2 := 0#64 }]), ?_, rfl⟩
          change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
            [(0, { tag := 1#64, arg0 := effBuyer, arg1 := 10#64, arg2 := 0#64 })]
            [t', b0, b1, b2, b3] [] _
          unfold deliverQueueRelStep
          refine ⟨_, hledger_sem, ?_⟩
          simp only [hs2_ok, ↓reduceIte, hled_eff]
          have hled_out2 : readOutWordsAt ledgerFrame.outBase s2.mem (machineStateLen gwLedgerSpec) = [b0', b1', b2', b3'] := hled_out
          rw [hled_out2]
          change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 2)
            [(1, { tag := 0#64, arg0 := effBuyer, arg1 := nb, arg2 := 0#64 })]
            [t', b0', b1', b2', b3'] [] _
          rfl
    · -- === gw_ledger REJECTED! Rollback to original [t, b0, b1, b2, b3] ===
      have hne_l : (s2.getReg .x10 != s2.getReg .x0) = true := by simp [hs2_ok]
      rw [hne_l] at hbr59_raw; simp only [↓reduceIte] at hbr59_raw
      obtain ⟨rb0, hrb0, hrb0_pc', hrb0_code', hrb0_mem', hrb0_cost, _⟩ := mk_step_pc hbr59_raw
      obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
        hrollback rb0 (by rw [hrb0_code', hs2_code]) (by rw [hrb0_pc', hs2_pc']; rfl)
          (by rw [hrb0_mem']; exact hs2_in0) (by rw [hrb0_mem']; exact hs2_in1)
          (by rw [hrb0_mem']; exact hs2_in2) (by rw [hrb0_mem']; exact hs2_in3)
          (by rw [hrb0_mem']; exact hs2_in4) (by rw [hrb0_mem']; exact hs2_ra)
      refine ⟨14 + stS + 45 + stL + 1 + 18, sf,
        stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hrun_p14 hs1_run) hrun_z22) hs2_run)
          (by rw [stepN_cons 0 s2 rb0 hrb0, stepN_zero])) hrf,
        hsf_pc, ?_, by rw [hsf_x12]; decide,
        by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
      · rw [hsf_cost, hrb0_cost, hs2_cost, hz22_cost', hs1_cost, hp14_cost']
        obtain ⟨sa, sm, sb, sd⟩ := hcS_le
        obtain ⟨la, lm, lb, ld⟩ := hcL_le
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gwSeatsBound, gwLedgerBound, candidateCostBound, AxisBound.eval, ceilDiv, natLog2] at sa sm sb sd la lm lb ld ⊢ <;> omega
      · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] cmd a0 a1 a2
          { status := sf.getReg .x10, reply := sf.getReg .x11,
            postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }
        rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
        rcases hseats_cases with ⟨rfl, rfl, rfl, _, _, _, _, hsem0⟩ | ⟨rfl, rfl, rfl, _, _, _, hsem1⟩
        · unfold denoteComposeValid
          refine ⟨_, hsem0, ?_⟩
          simp only [hs1_ok, ↓reduceIte]
          refine ⟨none, ?_, rfl⟩
          change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
            [(0, { tag := 0#64, arg0 := effBuyer, arg1 := 10#64, arg2 := 0#64 })]
            [t', b0, b1, b2, b3] [] none
          unfold deliverQueueRelStep
          refine ⟨_, hledger_sem, ?_⟩
          simp only [hs2_ok, ↓reduceIte]
        · unfold denoteComposeValid
          refine ⟨_, hsem1, ?_⟩
          simp only [hs1_ok, ↓reduceIte]
          refine ⟨none, ?_, rfl⟩
          change deliverQueueRelStep paymentGatewaySpec (deliverQueueRel paymentGatewaySpec 3)
            [(0, { tag := 1#64, arg0 := effBuyer, arg1 := 10#64, arg2 := 0#64 })]
            [t', b0, b1, b2, b3] [] none
          unfold deliverQueueRelStep
          refine ⟨_, hledger_sem, ?_⟩
          simp only [hs2_ok, ↓reduceIte]
  · -- === gw_seats REJECTED! Rollback immediately ===
    have hne_s : (s1.getReg .x10 != s1.getReg .x0) = true := by simp [hs1_ok]
    rw [hne_s] at hbr14_raw; simp only [↓reduceIte] at hbr14_raw
    obtain ⟨rb0, hrb0, hrb0_pc', hrb0_code', hrb0_mem', hrb0_cost, _⟩ := mk_step_pc hbr14_raw
    obtain ⟨sf, hrf, hsf_pc, hsf_x10, hsf_x11, hsf_x12, hsf_out, hsf_cost⟩ :=
      hrollback rb0 (by rw [hrb0_code', hs1_code]) (by rw [hrb0_pc', hs1_pc']; rfl)
        (by rw [hrb0_mem']; exact hs1_in0) (by rw [hrb0_mem']; exact hs1_in1)
        (by rw [hrb0_mem']; exact hs1_in2) (by rw [hrb0_mem']; exact hs1_in3)
        (by rw [hrb0_mem']; exact hs1_in4) (by rw [hrb0_mem']; exact hs1_ra)
    refine ⟨14 + stS + 1 + 18, sf,
      stepN_trans (stepN_trans (stepN_trans hrun_p14 hs1_run)
        (by rw [stepN_cons 0 s1 rb0 hrb0, stepN_zero])) hrf,
      hsf_pc, ?_, by rw [hsf_x12]; decide,
      by change composeDomain paymentGatewaySpec (readOutWords sf.mem 5); rw [hsf_out]; exact hdom, ?_⟩
    · rw [hsf_cost, hrb0_cost, hs1_cost, hp14_cost']
      obtain ⟨sa, sm, sb, sd⟩ := hcS_le
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gwSeatsBound, candidateCostBound, AxisBound.eval, ceilDiv, natLog2] at sa sm sb sd ⊢ <;> omega
    · change denoteComposeValid paymentGatewaySpec [t, b0, b1, b2, b3] cmd a0 a1 a2
        { status := sf.getReg .x10, reply := sf.getReg .x11,
          postState := readOutWords sf.mem 5, effects := readEffects sf.mem (sf.getReg .x12).toNat }
      rw [hsf_x10, hsf_x11, hsf_x12, hsf_out]
      by_cases hc0 : cmd = 0#64
      · subst hc0
        unfold denoteComposeValid
        refine ⟨_, gwSeats_reserve_a1_indep t a0 a1 0#64 _ hseats_sem, ?_⟩
        simp only [hs1_ok, ↓reduceIte]; rfl
      · by_cases hc1 : cmd = 1#64
        · subst hc1
          unfold denoteComposeValid
          refine ⟨_, hseats_sem, ?_⟩
          simp only [hs1_ok, ↓reduceIte]; rfl
        · exact compose_unknown_reject_valid [t, b0, b1, b2, b3] cmd a0 a1 a2 hc0 hc1

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget __PAYMENT_GATEWAY_SPEC_EXACT__ candidateCostBound := by
  change WithinBudget (.compose paymentGatewaySpec) candidateCostBound
  refine ⟨by decide, by decide, by decide⟩

theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous __PAYMENT_GATEWAY_SPEC_EXACT__ :=
  paymentGateway_non_vacuous_init
"""


def emit_modular_solution_lean(
    words: List[int],
    bound: ConstCostBound,
    layout: Dict[str, int],
) -> str:
    assert layout["seats_ret"] == 14
    assert layout["ledger_ret"] == 59
    assert layout["rollback"] == 88
    assert layout["gw_seats_entry"] == 106
    assert layout["gw_ledger_entry"] == 174
    seats_words, seats_bound = build_gw_seats()
    ledger_words, ledger_bound = build_gw_ledger()
    words_lean = fmt_words_lean(words)
    cost_lean = bound.to_lean_literal()
    body = (
        _MODULAR_PROOF_BODY_LEAN
        .replace("__SEATS_WORDS_LEAN__", fmt_words_lean(seats_words))
        .replace("__SEATS_BOUND_LEAN__", seats_bound.to_lean_literal())
        .replace("__LEDGER_WORDS_LEAN__", fmt_words_lean(ledger_words))
        .replace("__LEDGER_BOUND_LEAN__", ledger_bound.to_lean_literal())
        .replace("__SEATS_ALLBASE_LEAN__", _emit_allbase_and_noseed_block("gwSeatsWords", seats_words))
        .replace("__LEDGER_ALLBASE_LEAN__", _emit_allbase_and_noseed_block("gwLedgerWords", ledger_words))
        .replace("__MOD_ALLBASE_LEAN__", _emit_allbase_and_noseed_block("candidateWords", words))
        .replace("__MOD_WORDS_LEAN__", words_lean)
        .replace("__MOD_BOUND_LEAN__", cost_lean)
        .replace("__PAYMENT_GATEWAY_SPEC_EXACT__", PAYMENT_GATEWAY_SPEC_EXACT)
    )
    return (
        "import WrelaCore.Constitution.Bridge\n\n"
        "open WrelaCore.Semantics\n"
        "open WrelaCore.Isa.Rv64\n"
        "open WrelaCore.Constitution\n\n"
        f"def candidateWords : List (BitVec 32) := {words_lean}\n\n"
        f"def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lean}\n"
        f"{SHARED_SPEC_AND_MATH_LEAN}\n"
        f"{body}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Generate payment_gateway.wrela modular or fused realization")
    parser.add_argument("--mode", choices=["modular", "fused", "self-test"], required=True)
    parser.add_argument("--out", type=Path, help="Output directory for prog.bin, cost.txt, Solution.lean")
    args = parser.parse_args()

    if args.mode == "self-test":
        self_test()
        return

    if args.out is None:
        parser.error("--out is required unless --mode self-test")

    args.out.mkdir(parents=True, exist_ok=True)
    if args.mode == "modular":
        words, bound, layout = build_modular()
        sol_lean = emit_modular_solution_lean(words, bound, layout)
    else:
        words, bound, _ = build_fused()
        sol_lean = emit_fused_solution_lean(words, bound)

    bin_bytes = b"".join(struct.pack("<I", w) for w in words)
    (args.out / "prog.bin").write_bytes(bin_bytes)
    (args.out / "cost.txt").write_text(bound.to_csv8() + "\n", encoding="utf-8")
    (args.out / "Solution.lean").write_text(sol_lean, encoding="utf-8")


if __name__ == "__main__":
    main()
