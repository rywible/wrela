#!/usr/bin/env python3
"""Stage-2 self-hosted verified RV64IM proof checker `K1.bin` generator.

Generates a compact, parametric O(1) RV64IM checker binary (`prog.bin`), its
constant 4-axis `CostBound` (`cost.txt`), and a modular, sorry-free, axiom-free
Lean 4 proof of `Wrela.Constitution.CheckerSound` (`Solution.lean`) passing 6/6
paranoid kernels under `wrela admit-checker`.

Supported parametric pure-spec family:
  - `argmin` and `argmax` with arbitrary `1 <= minLen <= maxLen <= 1024`
  - all 3 `TiePolicy` values (`any`, `smallest`, `largest`)
  - arbitrary `BudgetExpr` satisfying the exact O(1) sufficient `WithinBudget`
    check (`1 <= linDen <= 65536`, `6 * linDen <= linNum`, `3 <= constVal`,
    arbitrary nonnegative `logMul` and `quadMul`)
  - bit-for-bit verification of `WrelaSpec`, 20-word `candBound`, word count,
    and all 15 packed RV64IM candidate instruction words

CLI:
  gen_k1_checker.py --out <out_dir> [--self-test]
"""

from __future__ import annotations

import argparse
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# RV64IM bit-exact encoder (matches Wrela.Isa.Rv64.encode)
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


def enc_u(imm20: int, rd: int, opcode: int = 0x37) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_b(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x63) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"invalid B-type imm: {imm}"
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


def enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"invalid J-type imm: {imm}"
    u = imm & 0x1FFFFF
    return (
        (((u >> 20) & 0x1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 0x1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def split_u32_lui_addi(val32: int) -> Tuple[int, int]:
    """Split a 32-bit unsigned value into `(hi20, lo12)` for `LUI` + `ADDI`."""
    v = val32 & 0xFFFFFFFF
    lo12 = v & 0xFFF
    hi20 = ((v >> 12) + (1 if lo12 >= 0x800 else 0)) & 0xFFFFF
    return hi20, lo12


def bv12_lean(imm: int) -> str:
    return f"{imm & 0xFFF}#12"


def bv13_lean(imm: int) -> str:
    return f"{imm & 0x1FFF}#13"


def bv20_lean(imm: int) -> str:
    return f"{imm & 0xFFFFF}#20"


def bv21_lean(imm: int) -> str:
    return f"{imm & 0x1FFFFF}#21"


@dataclass
class AsmOp:
    kind: str
    word: int
    lean: str
    target_label: Optional[str] = None
    branch_meta: Optional[Tuple[str, int, int, int]] = None  # (op, rs1, rs2, funct3) or ("JAL", rd, 0, 0)


class Asm:
    def __init__(self) -> None:
        self.ops: List[AsmOp] = []
        self.labels: Dict[str, int] = {}

    def pc(self) -> int:
        return len(self.ops)

    def label(self, name: str) -> int:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.ops)
        return len(self.ops)

    def addi(self, rd: int, rs1: int, imm: int) -> None:
        w = enc_i(imm, rs1, 0x0, rd, 0x13)
        self.ops.append(AsmOp("alu", w, f".ADDI .x{rd} .x{rs1} {bv12_lean(imm)}"))

    def xori(self, rd: int, rs1: int, imm: int) -> None:
        w = enc_i(imm, rs1, 0x4, rd, 0x13)
        self.ops.append(AsmOp("alu", w, f".XORI .x{rd} .x{rs1} {bv12_lean(imm)}"))

    def slli(self, rd: int, rs1: int, shamt: int) -> None:
        w = enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
        self.ops.append(AsmOp("alu", w, f".SLLI .x{rd} .x{rs1} {shamt & 0x3F}#6"))

    def xor_(self, rd: int, rs1: int, rs2: int) -> None:
        w = enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
        self.ops.append(AsmOp("alu", w, f".XOR .x{rd} .x{rs1} .x{rs2}"))

    def or_(self, rd: int, rs1: int, rs2: int) -> None:
        w = enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
        self.ops.append(AsmOp("alu", w, f".OR .x{rd} .x{rs1} .x{rs2}"))

    def mul(self, rd: int, rs1: int, rs2: int) -> None:
        w = enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)
        self.ops.append(AsmOp("mulDiv", w, f".MUL .x{rd} .x{rs1} .x{rs2}"))

    def lui(self, rd: int, imm20: int) -> None:
        w = enc_u(imm20, rd, 0x37)
        self.ops.append(AsmOp("alu", w, f".LUI .x{rd} {bv20_lean(imm20)}"))

    def ld(self, rd: int, rs1: int, imm: int) -> None:
        w = enc_i(imm, rs1, 0x3, rd, 0x03)
        self.ops.append(AsmOp("mem", w, f".LD .x{rd} .x{rs1} {bv12_lean(imm)}"))

    def jalr(self, rd: int, rs1: int, imm: int) -> None:
        w = enc_i(imm, rs1, 0x0, rd, 0x67)
        self.ops.append(AsmOp("branch", w, f".JALR .x{rd} .x{rs1} {bv12_lean(imm)}"))

    def _branch(self, op: str, rs1: int, rs2: int, funct3: int, target: str) -> None:
        self.ops.append(AsmOp("branch", 0, "", target_label=target, branch_meta=(op, rs1, rs2, funct3)))

    def beq(self, rs1: int, rs2: int, target: str) -> None:
        self._branch("BEQ", rs1, rs2, 0x0, target)

    def bne(self, rs1: int, rs2: int, target: str) -> None:
        self._branch("BNE", rs1, rs2, 0x1, target)

    def bltu(self, rs1: int, rs2: int, target: str) -> None:
        self._branch("BLTU", rs1, rs2, 0x6, target)

    def bgeu(self, rs1: int, rs2: int, target: str) -> None:
        self._branch("BGEU", rs1, rs2, 0x7, target)

    def jal(self, rd: int, target: str) -> None:
        self.ops.append(AsmOp("branch", 0, "", target_label=target, branch_meta=("JAL", rd, 0, 0)))

    def acc_zero(self, word_idx: int) -> None:
        self.ld(5, 10, 8 * word_idx)
        self.or_(28, 28, 5)

    def acc_imm(self, word_idx: int, val: int) -> None:
        assert 1 <= val < 2048
        self.ld(5, 10, 8 * word_idx)
        self.xori(5, 5, val)
        self.or_(28, 28, 5)

    def acc_u64(self, word_idx: int, lo32: int, hi32: int) -> None:
        assert (lo32 & 0x80000000) == 0, "lo32 must have bit 31 == 0"
        hi_u20, hi_l12 = split_u32_lui_addi(hi32)
        lo_u20, lo_l12 = split_u32_lui_addi(lo32)
        self.ld(5, 10, 8 * word_idx)
        self.lui(6, hi_u20)
        self.addi(6, 6, hi_l12)
        self.slli(6, 6, 32)
        self.lui(7, lo_u20)
        self.addi(7, 7, lo_l12)
        self.or_(6, 6, 7)
        self.xor_(5, 5, 6)
        self.or_(28, 28, 5)

    def acc_u32(self, word_idx: int, lo32: int) -> None:
        assert (lo32 & 0x80000000) == 0
        lo_u20, lo_l12 = split_u32_lui_addi(lo32)
        self.ld(5, 10, 8 * word_idx)
        self.lui(6, lo_u20)
        self.addi(6, 6, lo_l12)
        self.xor_(5, 5, 6)
        self.or_(28, 28, 5)

    def resolve(self) -> List[AsmOp]:
        for idx, op in enumerate(self.ops):
            if op.target_label is not None:
                tgt_idx = self.labels[op.target_label]
                byte_off = 4 * (tgt_idx - idx)
                assert op.branch_meta is not None
                name, a, b, f3 = op.branch_meta
                if name == "JAL":
                    op.word = enc_j(byte_off, a)
                    op.lean = f".JAL .x{a} {bv21_lean(byte_off)}"
                else:
                    op.word = enc_b(byte_off, b, a, f3)
                    op.lean = f".{name} .x{a} .x{b} {bv13_lean(byte_off)}"
        return self.ops


# ---------------------------------------------------------------------------
# Candidate extremum instruction words (exact match with wrela_compiler_v1.py)
# ---------------------------------------------------------------------------

EXT_W = [
    0x00053283,  # 0: LD x5, 0(x10)
    0x00050313,  # 1: ADDI x6, x10, 0
    0x00359593,  # 2: SLLI x11, x11, 3
    0x00b505b3,  # 3: ADD x11, x10, x11
    0x00850393,  # 4: ADDI x7, x10, 8
    0x00b3fe63,  # 5: BGEU x7, x11, 28
    0x0003be83,  # 6: LD x29, 0(x7)
    0x00000000,  # 7: parametric branch (see EXT_W7)
    0x000e8293,  # 8: ADDI x5, x29, 0
    0x00038313,  # 9: ADDI x6, x7, 0
    0x00838393,  # 10: ADDI x7, x7, 8
    0xfeb3e6e3,  # 11: BLTU x7, x11, -20
    0x40a30533,  # 12: SUB x10, x6, x10
    0x00355513,  # 13: SRLI x10, x10, 3
    0x00008067,  # 14: JALR x0, x1, 0
]

EXT_W7 = {
    ("min", "small"): 0x005ef663,  # BGEU x29, x5, 12
    ("min", "large"): 0x01d2e663,  # BLTU x5, x29, 12
    ("max", "small"): 0x01d2f663,  # BGEU x5, x29, 12
    ("max", "large"): 0x005ee663,  # BLTU x29, x5, 12
}


def build_k1_asm() -> Tuple[Asm, Dict[str, int]]:
    a = Asm()
    marks: Dict[str, int] = {}

    # --- Block 0: Header & bounds (w[0..8], len >= 65, 1 <= minLen <= maxLen <= 1024) ---
    marks["start"] = a.pc()
    a.addi(28, 0, 0)              # x28 = 0 (error accumulator)
    a.addi(6, 0, 65)              # x6 = 65
    a.bltu(11, 6, "reject")       # require payload.length >= 65

    marks["hdr_fixed"] = a.pc()
    a.acc_zero(0)                 # w[0] == 0 (pure)
    a.acc_imm(1, 1)               # w[1] == 1 (1 arrayBound)
    a.acc_zero(4)                 # w[4] == 0 (scalarCount = 0)
    a.acc_imm(5, 1)               # w[5] == 1 (outWords = 1)
    a.acc_zero(6)                 # w[6] == 0 (outIsArray = false)
    a.acc_zero(7)                 # w[7] == 0 (requires = [])
    a.acc_imm(8, 2)               # w[8] == 2 (ensures.length = 2)

    marks["hdr_bounds"] = a.pc()
    a.ld(18, 10, 16)              # x18 = w[2] = minLen
    a.ld(19, 10, 24)              # x19 = w[3] = maxLen
    a.beq(18, 0, "reject")        # require 1 <= minLen
    a.bltu(19, 18, "reject")      # require minLen <= maxLen
    a.addi(6, 0, 1025)            # x6 = 1025
    a.bgeu(19, 6, "reject")       # require maxLen <= 1024

    # --- Block 1: Spec ensures fixed words (w[9..23, 25..27, 29]) ---
    marks["spec1"] = a.pc()
    for idx, val in [(9, 2), (10, 2), (11, 4), (12, 0), (13, 2), (14, 0),
                     (15, 8), (16, 0), (17, 0), (18, 2), (19, 0)]:
        if val == 0:
            a.acc_zero(idx)
        else:
            a.acc_imm(idx, val)

    marks["spec2"] = a.pc()
    for idx, val in [(20, 2), (21, 3), (22, 3), (23, 0), (25, 0), (26, 3), (27, 0), (29, 0)]:
        if val == 0:
            a.acc_zero(idx)
        else:
            a.acc_imm(idx, val)

    # --- Block 2: Direction (argmin/argmax) & TiePolicy dispatch + packed[3] (w[60]) ---
    marks["dispatch"] = a.pc()
    a.ld(20, 10, 240)             # x20 = w[30] = tie
    a.addi(6, 0, 3)               # x6 = 3
    a.bgeu(20, 6, "reject")       # require tie < 3
    a.ld(21, 10, 192)             # x21 = w[24]
    a.ld(22, 10, 224)             # x22 = w[28]
    a.addi(6, 0, 4)               # x6 = 4
    a.bne(21, 6, "try_max")       # if w[24] != 4 -> argmax case

    # argmin branch: w[24] == 4, require w[28] == 7
    a.xori(5, 22, 7)
    a.or_(28, 28, 5)
    a.addi(6, 0, 2)
    a.beq(20, 6, "min_large")
    u20, l12 = split_u32_lui_addi(EXT_W7[("min", "small")])
    a.lui(23, u20)
    a.addi(23, 23, l12)
    a.jal(0, "check_p3")

    a.label("min_large")
    marks["min_large"] = a.pc()
    u20, l12 = split_u32_lui_addi(EXT_W7[("min", "large")])
    a.lui(23, u20)
    a.addi(23, 23, l12)
    a.jal(0, "check_p3")

    a.label("try_max")
    marks["try_max"] = a.pc()
    a.xori(5, 21, 7)
    a.or_(28, 28, 5)
    a.xori(5, 22, 4)
    a.or_(28, 28, 5)
    a.addi(6, 0, 2)
    a.beq(20, 6, "max_large")
    u20, l12 = split_u32_lui_addi(EXT_W7[("max", "small")])
    a.lui(23, u20)
    a.addi(23, 23, l12)
    a.jal(0, "check_p3")

    a.label("max_large")
    marks["max_large"] = a.pc()
    u20, l12 = split_u32_lui_addi(EXT_W7[("max", "large")])
    a.lui(23, u20)
    a.addi(23, 23, l12)

    a.label("check_p3")
    marks["check_p3"] = a.pc()
    lo_u20, lo_l12 = split_u32_lui_addi(EXT_W[6])
    a.ld(5, 10, 480)              # w[60] = packed[3] = (w7 << 32) | w6
    a.slli(6, 23, 32)
    a.lui(7, lo_u20)
    a.addi(7, 7, lo_l12)
    a.or_(6, 6, 7)
    a.xor_(5, 5, 6)
    a.or_(28, 28, 5)

    # --- Block 3: O(1) WithinBudget check (w[31..35]: totalLin=6, totalConst=3) ---
    marks["budget"] = a.pc()
    a.ld(5, 10, 248)              # x5 = w[31] = budget.linNum
    a.ld(6, 10, 256)              # x6 = w[32] = budget.linDen
    a.beq(6, 0, "reject")         # require 1 <= linDen
    a.lui(7, 16)                  # x7 = 65536
    a.bgeu(6, 7, "reject")        # require linDen < 65536 (no MUL overflow)
    a.addi(7, 0, 6)               # x7 = 6 (totalLin)
    a.mul(6, 6, 7)                # x6 = 6 * linDen
    a.bltu(5, 6, "reject")        # require 6 * linDen <= linNum
    a.ld(5, 10, 280)              # x5 = w[35] = budget.constVal
    a.addi(6, 0, 3)               # x6 = 3 (totalConst)
    a.bltu(5, 6, "reject")        # require 3 <= constVal

    # --- Block 4: 20-word candBound check (w[36..55]) ---
    cb_vals = [
        3, 1, 0, 0, 3,  # alu
        1, 1, 0, 0, 0,  # mem
        2, 1, 0, 0, 0,  # branch
        0, 1, 0, 0, 0,  # mulDiv
    ]
    marks["cb1"] = a.pc()
    for i in range(10):
        v = cb_vals[i]
        a.acc_zero(36 + i) if v == 0 else a.acc_imm(36 + i, v)
    marks["cb2"] = a.pc()
    for i in range(10, 20):
        v = cb_vals[i]
        a.acc_zero(36 + i) if v == 0 else a.acc_imm(36 + i, v)

    # --- Block 5: candWordCount (w[56]=15) & fixed packed words (w[57..59, 61..64]) ---
    marks["code1"] = a.pc()
    a.acc_imm(56, 15)
    a.acc_u64(57, EXT_W[0], EXT_W[1])
    a.acc_u64(58, EXT_W[2], EXT_W[3])
    a.acc_u64(59, EXT_W[4], EXT_W[5])

    marks["code2"] = a.pc()
    a.acc_u64(61, EXT_W[8], EXT_W[9])
    a.acc_u64(62, EXT_W[10], EXT_W[11])
    a.acc_u64(63, EXT_W[12], EXT_W[13])
    a.acc_u32(64, EXT_W[14])

    # --- Block 6: Final accept / reject ---
    marks["finish"] = a.pc()
    a.bne(28, 0, "reject")
    a.addi(10, 0, 0)
    a.jalr(0, 1, 0)

    a.label("reject")
    marks["reject"] = a.pc()
    a.addi(10, 0, 1)
    a.jalr(0, 1, 0)

    a.resolve()
    return a, marks


# ---------------------------------------------------------------------------
# Lean 4 Solution emitter — Piece A: Core helpers, chunked fetch, AccAt
# ---------------------------------------------------------------------------

MAX_ALU = 180
MAX_MEM = 70
MAX_BR = 16
MAX_MD = 1


def emit_chunked_fetch(ops: List[AsmOp]) -> str:
    chunk_sz = 16
    chunks = [ops[i:i + chunk_sz] for i in range(0, len(ops), chunk_sz)]
    lines: List[str] = []
    for ci, ch in enumerate(chunks):
        ws = ", ".join(f"0x{op.word:08x}#32" for op in ch)
        lines.append(f"private def cwChunk{ci} : List InstWord := [{ws}]")
    m = len(chunks) - 1
    lines.append(f"private def cwTail{m} : List InstWord := cwChunk{m}")
    for ci in range(m - 1, -1, -1):
        lines.append(f"private def cwTail{ci} : List InstWord := cwChunk{ci} ++ cwTail{ci + 1}")
    args16 = " ".join(f"x{i}" for i in range(chunk_sz))
    cons16 = " :: ".join(f"x{i}" for i in range(chunk_sz))
    list16 = ", ".join(f"x{i}" for i in range(chunk_sz))
    lines.append(f"""
private theorem append_16 {{α : Type}} ({args16} : α) (t1 t2 : List α) (h : t1 = t2) :
    {cons16} :: t1 = [{list16}] ++ t2 := by
  subst h; rfl
""")
    # Peel 16 words at a time so isDefEq depth never exceeds 16!
    proof_expr = "rfl"
    for _ in range(m):
        underscores = " ".join("_" for _ in range(chunk_sz))
        proof_expr = f"append_16 {underscores} _ _ ({proof_expr})"
    lines.append(f"private theorem cw_eq_tail0 : checkerWords = cwTail0 :=\n  {proof_expr}")
    tail_names = ", ".join(f"cwTail{ci}" for ci in range(len(chunks)))
    lines.append(
        f"private theorem checkerWords_len : checkerWords.length = {len(ops)} := by\n"
        f"  rw [cw_eq_tail0]; simp only [{tail_names}, List.length_append]; rfl"
    )
    lines.append("""
private theorem getElem?_append_shift {α : Type} (xs ys : List α) (n j : Nat)
    (h : xs.length = n) : (xs ++ ys)[n + j]? = ys[j]? := by
  subst h
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
""")
    lines.append(
        "private theorem cw_tail_0 (j : Nat) : checkerWords[0 + j]? = cwTail0[j]? := by\n"
        "  rw [Nat.zero_add, cw_eq_tail0]"
    )
    for ci in range(1, len(chunks)):
        lines.append(
            f"private theorem cw_tail_{ci} (j : Nat) : checkerWords[{chunk_sz * ci} + j]? = cwTail{ci}[j]? := by\n"
            f"  have h := cw_tail_{ci - 1} ({chunk_sz} + j)\n"
            f"  rw [show {chunk_sz * (ci - 1)} + ({chunk_sz} + j) = {chunk_sz * ci} + j by omega] at h\n"
            f"  rw [h]; exact getElem?_append_shift cwChunk{ci - 1} cwTail{ci} {chunk_sz} j rfl"
        )
    lines.append("""
private theorem fetch_chunk (chunk tail : List InstWord) (base j : Nat) (w : InstWord) (i : Instr)
    (htail : checkerWords[base + j]? = (chunk ++ tail)[j]?)
    (hj : j < chunk.length) (hc : chunk[j]? = some w) (hw : encode i = w)
    (hb : 4 * (base + j) < 2 ^ 64) :
    loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (base + j))) = some (encode i) := by
  rw [loadWords_at CODE_BASE checkerWords (base + j) hb, htail, List.getElem?_append_left hj, hc, hw]

private theorem fetch_last (chunk : List InstWord) (base j : Nat) (w : InstWord) (i : Instr)
    (htail : checkerWords[base + j]? = chunk[j]?)
    (hc : chunk[j]? = some w) (hw : encode i = w)
    (hb : 4 * (base + j) < 2 ^ 64) :
    loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (base + j))) = some (encode i) := by
  rw [loadWords_at CODE_BASE checkerWords (base + j) hb, htail, hc, hw]
""")
    for k, op in enumerate(ops):
        ci = k // chunk_sz
        j = k % chunk_sz
        base = ci * chunk_sz
        if ci < m:
            lines.append(
                f"private theorem hc_{k} : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * {k})) = some (encode ({op.lean})) :=\n"
                f"  fetch_chunk cwChunk{ci} cwTail{ci + 1} {base} {j} _ _ (cw_tail_{ci} {j}) (by decide) rfl rfl (by decide)"
            )
        else:
            lines.append(
                f"private theorem hc_{k} : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * {k})) = some (encode ({op.lean})) :=\n"
                f"  fetch_last cwChunk{ci} {base} {j} _ _ (cw_tail_{ci} {j}) rfl rfl (by decide)"
            )
    return "\n".join(lines) + "\n"


LEAN_CORE_HELPERS = """
private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = s.mem)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = s.mem)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem reg_eq {s s' : MachineState} {rd : Reg} {v : Word}
    (hr : ∀ r, s'.getReg r = if r = rd then v else s.getReg r) : s'.getReg rd = v :=
  (hr rd).trans (ite_eq_left_of_eq_true _ _ (eq_true rfl))

private theorem reg_ne {s s' : MachineState} {rd : Reg} {v : Word}
    (hr : ∀ r, s'.getReg r = if r = rd then v else s.getReg r) (r : Reg) (hne : r ≠ rd) :
    s'.getReg r = s.getReg r :=
  (hr r).trans (ite_eq_right_of_eq_false _ _ (eq_false hne))

private theorem eval_const_bound (c n : Nat) :
    AxisBound.eval { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := c } n = c := by
  unfold AxisBound.eval ceilDiv; simp

private theorem getD_eq {xs : List Word} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#64 = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem or_eq_zero_iff (a b : Word) : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have h0 := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0
      rw [BitVec.getLsbD_zero]; exact h0.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have h0 := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h0
      rw [BitVec.getLsbD_zero]; exact h0.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem xor_eq_zero_iff (a b : Word) : (a ^^^ b) = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have h0 := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h0
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro rfl; exact BitVec.xor_self

private theorem code_pc_add4 (k : Nat) (_hk : k < 1020) :
    (CODE_BASE + BitVec.ofNat 64 (4 * k)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (4#64 : Word).toNat = 4 := rfl
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4, hcb]
  omega

private theorem sext12_small (v : Nat) (hv : v < 2048) :
    BitVec.signExtend 64 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide]
    have hto : (BitVec.ofNat 12 v).toNat = v := Nat.mod_eq_of_lt (by omega)
    rw [hto]; exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte]
  have h1 : (BitVec.ofNat 12 v).toNat = v := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_setWidth, h1, Nat.add_zero, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]

private theorem cost_le_step {c0 c : CostVec} {a1 m1 b1 d1 a2 m2 b2 d2 : Nat}
    (h1 : c.le (c0 + { alu := a1, mem := m1, branch := b1, mulDiv := d1 })) :
    (c + { alu := a2, mem := m2, branch := b2, mulDiv := d2 }).le
      (c0 + { alu := a1 + a2, mem := m1 + m2, branch := b1 + b2, mulDiv := d1 + d2 }) := by
  obtain ⟨ha, hm, hb, hd⟩ := h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega

private inductive AccAt (payload : List Word) (s0 : MachineState)
    (pcIdx : Nat) (P : Prop) (alu mem br md : Nat) : Prop where
  | mk (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcIdx))
      (hcode : s.code = loadWords CODE_BASE checkerWords)
      (hmem : s.mem = initMemWords IN_BASE payload)
      (hx1 : s.getReg .x1 = HALT_ADDR)
      (hx10 : s.getReg .x10 = IN_BASE)
      (hx11 : s.getReg .x11 = BitVec.ofNat 64 payload.length)
      (hcost : s.cost.le (s0.cost + { alu := alu, mem := mem, branch := br, mulDiv := md }))
      (hacc : s.getReg .x28 = 0#64 ↔ P)

private theorem acc_zero {payload : List Word} {s0 : MachineState}
    {k idx alu mem br md : Nat} {P : Prop}
    (h : AccAt payload s0 k P alu mem br md)
    (hk : k < 1000) (hidx256 : idx < 256) (hidx : idx < payload.length)
    (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hf0 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
           some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (hf1 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) =
           some (encode (.OR .x28 .x28 .x5))) :
    AccAt payload s0 (k + 2) (P ∧ payload.getD idx 0#64 = 0#64) (alu + 1) (mem + 1) br md := by
  rcases h with ⟨st, s, hrun, hpc, hcd, hm, hx1, hx10, hx11, hcost, hacc⟩
  have hsext : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) :=
    sext12_small (8 * idx) (by omega)
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 (BitVec.ofNat 12 (8 * idx))
    (by rw [hcd, hpc]; exact hf0)
    (by rw [hx10, hsext]; exact inBase_valid_dword idx (Nat.lt_of_lt_of_le hidx hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 k (by omega)))
  have hx5 : s1.getReg .x5 = payload.getD idx 0#64 :=
    (reg_eq hr1).trans (by rw [hm, hx10, hsext, getD_eq hidx]; exact readDword_initPureMem payload idx hidx hmax)
  rcases mk_step_reg (by decide) (step_OR s1 .x28 .x28 .x5 (by rw [hcd1', hcd, hp1]; exact hf1)) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  refine ⟨st + 2, s2,
    stepN_trans hrun (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]),
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 (k + 1) (by omega))),
    hcd2'.trans (hcd1'.trans hcd), hm2'.trans (hm1'.trans hm),
    (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1),
    (reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10),
    (reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11),
    ?_, ?_⟩
  · rw [hco2, hco1, CostVec.add_assoc]; exact cost_le_step hcost
  · rw [reg_eq hr2, reg_ne hr1 .x28 (by decide), hx5, or_eq_zero_iff, hacc]

private theorem acc_imm {payload : List Word} {s0 : MachineState}
    {k idx val alu mem br md : Nat} {P : Prop}
    (h : AccAt payload s0 k P alu mem br md)
    (hk : k < 1000) (hidx256 : idx < 256) (hval : val < 2048) (hidx : idx < payload.length)
    (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hf0 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
           some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (hf1 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) =
           some (encode (.XORI .x5 .x5 (BitVec.ofNat 12 val))))
    (hf2 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) =
           some (encode (.OR .x28 .x28 .x5))) :
    AccAt payload s0 (k + 3) (P ∧ payload.getD idx 0#64 = BitVec.ofNat 64 val) (alu + 2) (mem + 1) br md := by
  rcases h with ⟨st, s, hrun, hpc, hcd, hm, hx1, hx10, hx11, hcost, hacc⟩
  have hsext : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) :=
    sext12_small (8 * idx) (by omega)
  have hsextv : BitVec.signExtend 64 (BitVec.ofNat 12 val) = BitVec.ofNat 64 val :=
    sext12_small val hval
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 (BitVec.ofNat 12 (8 * idx))
    (by rw [hcd, hpc]; exact hf0)
    (by rw [hx10, hsext]; exact inBase_valid_dword idx (Nat.lt_of_lt_of_le hidx hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 k (by omega)))
  have hx5_1 : s1.getReg .x5 = payload.getD idx 0#64 :=
    (reg_eq hr1).trans (by rw [hm, hx10, hsext, getD_eq hidx]; exact readDword_initPureMem payload idx hidx hmax)
  rcases mk_step_reg (by decide) (step_XORI s1 .x5 .x5 (BitVec.ofNat 12 val)
    (by rw [hcd1', hcd, hp1]; exact hf1)) with ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) :=
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 (k + 1) (by omega)))
  have hx5_2 : s2.getReg .x5 = payload.getD idx 0#64 ^^^ BitVec.ofNat 64 val :=
    (reg_eq hr2).trans (by rw [hx5_1, hsextv])
  rcases mk_step_reg (by decide) (step_OR s2 .x28 .x28 .x5
    (by rw [hcd2', hcd1', hcd, hp2]; exact hf2)) with ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
  refine ⟨st + 3, s3,
    stepN_trans hrun (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]),
    hp3'.trans ((congrArg (· + 4#64) hp2).trans (code_pc_add4 (k + 2) (by omega))),
    hcd3'.trans (hcd2'.trans (hcd1'.trans hcd)), hm3'.trans (hm2'.trans (hm1'.trans hm)),
    (reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)),
    (reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)),
    (reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)),
    ?_, ?_⟩
  · rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; exact cost_le_step hcost
  · rw [reg_eq hr3, reg_ne hr2 .x28 (by decide), reg_ne hr1 .x28 (by decide), hx5_2,
        or_eq_zero_iff, xor_eq_zero_iff, hacc]

private theorem acc_u64 {payload : List Word} {s0 : MachineState}
    {k idx alu mem br md : Nat} {P : Prop}
    {hi_u20 lo_u20 : BitVec 20} {hi_l12 lo_l12 : BitVec 12} {expected : Word}
    (h : AccAt payload s0 k P alu mem br md)
    (hk : k < 1000) (hidx256 : idx < 256) (hidx : idx < payload.length)
    (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hexp : ((immU64 hi_u20 + BitVec.signExtend 64 hi_l12) <<< 32) |||
            (immU64 lo_u20 + BitVec.signExtend 64 lo_l12) = expected)
    (hf0 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
           some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (hf1 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) =
           some (encode (.LUI .x6 hi_u20)))
    (hf2 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) =
           some (encode (.ADDI .x6 .x6 hi_l12)))
    (hf3 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) =
           some (encode (.SLLI .x6 .x6 32#6)))
    (hf4 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 4))) =
           some (encode (.LUI .x7 lo_u20)))
    (hf5 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 5))) =
           some (encode (.ADDI .x7 .x7 lo_l12)))
    (hf6 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 6))) =
           some (encode (.OR .x6 .x6 .x7)))
    (hf7 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 7))) =
           some (encode (.XOR .x5 .x5 .x6)))
    (hf8 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 8))) =
           some (encode (.OR .x28 .x28 .x5))) :
    AccAt payload s0 (k + 9) (P ∧ payload.getD idx 0#64 = expected) (alu + 8) (mem + 1) br md := by
  rcases h with ⟨st, s, hrun, hpc, hcd, hm, hx1, hx10, hx11, hcost, hacc⟩
  have hsext : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) :=
    sext12_small (8 * idx) (by omega)
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 (BitVec.ofNat 12 (8 * idx))
    (by rw [hcd, hpc]; exact hf0)
    (by rw [hx10, hsext]; exact inBase_valid_dword idx (Nat.lt_of_lt_of_le hidx hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 k (by omega)))
  have hcd1 : s1.code = loadWords CODE_BASE checkerWords := hcd1'.trans hcd
  have hx5_1 : s1.getReg .x5 = payload.getD idx 0#64 :=
    (reg_eq hr1).trans (by rw [hm, hx10, hsext, getD_eq hidx]; exact readDword_initPureMem payload idx hidx hmax)
  rcases mk_step_reg (by decide) (step_LUI s1 .x6 hi_u20 (by rw [hcd1, hp1]; exact hf1)) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) :=
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 (k + 1) (by omega)))
  have hcd2 : s2.code = loadWords CODE_BASE checkerWords := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_ADDI s2 .x6 .x6 hi_l12 (by rw [hcd2, hp2]; exact hf2)) with
    ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) :=
    hp3'.trans ((congrArg (· + 4#64) hp2).trans (code_pc_add4 (k + 2) (by omega)))
  have hcd3 : s3.code = loadWords CODE_BASE checkerWords := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_SLLI s3 .x6 .x6 32#6 (by rw [hcd3, hp3]; exact hf3)) with
    ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) :=
    hp4'.trans ((congrArg (· + 4#64) hp3).trans (code_pc_add4 (k + 3) (by omega)))
  have hcd4 : s4.code = loadWords CODE_BASE checkerWords := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_LUI s4 .x7 lo_u20 (by rw [hcd4, hp4]; exact hf4)) with
    ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) :=
    hp5'.trans ((congrArg (· + 4#64) hp4).trans (code_pc_add4 (k + 4) (by omega)))
  have hcd5 : s5.code = loadWords CODE_BASE checkerWords := hcd5'.trans hcd4
  rcases mk_step_reg (by decide) (step_ADDI s5 .x7 .x7 lo_l12 (by rw [hcd5, hp5]; exact hf5)) with
    ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) :=
    hp6'.trans ((congrArg (· + 4#64) hp5).trans (code_pc_add4 (k + 5) (by omega)))
  have hcd6 : s6.code = loadWords CODE_BASE checkerWords := hcd6'.trans hcd5
  rcases mk_step_reg (by decide) (step_OR s6 .x6 .x6 .x7 (by rw [hcd6, hp6]; exact hf6)) with
    ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) :=
    hp7'.trans ((congrArg (· + 4#64) hp6).trans (code_pc_add4 (k + 6) (by omega)))
  have hcd7 : s7.code = loadWords CODE_BASE checkerWords := hcd7'.trans hcd6
  rcases mk_step_reg (by decide) (step_XOR s7 .x5 .x5 .x6 (by rw [hcd7, hp7]; exact hf7)) with
    ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 8)) :=
    hp8'.trans ((congrArg (· + 4#64) hp7).trans (code_pc_add4 (k + 7) (by omega)))
  have hcd8 : s8.code = loadWords CODE_BASE checkerWords := hcd8'.trans hcd7
  rcases mk_step_reg (by decide) (step_OR s8 .x28 .x28 .x5 (by rw [hcd8, hp8]; exact hf8)) with
    ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩
  have hx6_4 : s4.getReg .x6 = (immU64 hi_u20 + BitVec.signExtend 64 hi_l12) <<< 32 := by
    rw [reg_eq hr4, reg_eq hr3, reg_eq hr2]; rfl
  have hx6_6 : s6.getReg .x6 = (immU64 hi_u20 + BitVec.signExtend 64 hi_l12) <<< 32 :=
    (reg_ne hr6 .x6 (by decide)).trans ((reg_ne hr5 .x6 (by decide)).trans hx6_4)
  have hx7_6 : s6.getReg .x7 = immU64 lo_u20 + BitVec.signExtend 64 lo_l12 := by
    rw [reg_eq hr6, reg_eq hr5]
  have hx6_7 : s7.getReg .x6 = expected := (reg_eq hr7).trans (by rw [hx6_6, hx7_6, hexp])
  have hx5_7 : s7.getReg .x5 = payload.getD idx 0#64 :=
    (reg_ne hr7 .x5 (by decide)).trans ((reg_ne hr6 .x5 (by decide)).trans ((reg_ne hr5 .x5 (by decide)).trans
      ((reg_ne hr4 .x5 (by decide)).trans ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans hx5_1)))))
  have hx5_8 : s8.getReg .x5 = payload.getD idx 0#64 ^^^ expected :=
    (reg_eq hr8).trans (by rw [hx5_7, hx6_7])
  have hx28_8 : s8.getReg .x28 = s.getReg .x28 :=
    (reg_ne hr8 .x28 (by decide)).trans ((reg_ne hr7 .x28 (by decide)).trans ((reg_ne hr6 .x28 (by decide)).trans
      ((reg_ne hr5 .x28 (by decide)).trans ((reg_ne hr4 .x28 (by decide)).trans ((reg_ne hr3 .x28 (by decide)).trans
        ((reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide))))))))
  refine ⟨st + 9, s9,
    stepN_trans hrun (by
      rw [stepN_cons 8 s s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3,
          stepN_cons 5 s3 s4 hs4, stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6,
          stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]),
    hp9'.trans ((congrArg (· + 4#64) hp8).trans (code_pc_add4 (k + 8) (by omega))),
    hcd9'.trans hcd8,
    hm9'.trans (hm8'.trans (hm7'.trans (hm6'.trans (hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hm)))))))),
    (reg_ne hr9 .x1 (by decide)).trans ((reg_ne hr8 .x1 (by decide)).trans ((reg_ne hr7 .x1 (by decide)).trans
      ((reg_ne hr6 .x1 (by decide)).trans ((reg_ne hr5 .x1 (by decide)).trans ((reg_ne hr4 .x1 (by decide)).trans
        ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)))))))),
    (reg_ne hr9 .x10 (by decide)).trans ((reg_ne hr8 .x10 (by decide)).trans ((reg_ne hr7 .x10 (by decide)).trans
      ((reg_ne hr6 .x10 (by decide)).trans ((reg_ne hr5 .x10 (by decide)).trans ((reg_ne hr4 .x10 (by decide)).trans
        ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)))))))),
    (reg_ne hr9 .x11 (by decide)).trans ((reg_ne hr8 .x11 (by decide)).trans ((reg_ne hr7 .x11 (by decide)).trans
      ((reg_ne hr6 .x11 (by decide)).trans ((reg_ne hr5 .x11 (by decide)).trans ((reg_ne hr4 .x11 (by decide)).trans
        ((reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)))))))),
    ?_, ?_⟩
  · rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
    simp only [CostVec.add_assoc]; exact cost_le_step hcost
  · rw [reg_eq hr9, hx28_8, hx5_8, or_eq_zero_iff, xor_eq_zero_iff, hacc]

private theorem acc_u32 {payload : List Word} {s0 : MachineState}
    {k idx alu mem br md : Nat} {P : Prop}
    {lo_u20 : BitVec 20} {lo_l12 : BitVec 12} {expected : Word}
    (h : AccAt payload s0 k P alu mem br md)
    (hk : k < 1000) (hidx256 : idx < 256) (hidx : idx < payload.length)
    (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (hexp : immU64 lo_u20 + BitVec.signExtend 64 lo_l12 = expected)
    (hf0 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
           some (encode (.LD .x5 .x10 (BitVec.ofNat 12 (8 * idx)))))
    (hf1 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) =
           some (encode (.LUI .x6 lo_u20)))
    (hf2 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) =
           some (encode (.ADDI .x6 .x6 lo_l12)))
    (hf3 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) =
           some (encode (.XOR .x5 .x5 .x6)))
    (hf4 : loadWords CODE_BASE checkerWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 4))) =
           some (encode (.OR .x28 .x28 .x5))) :
    AccAt payload s0 (k + 5) (P ∧ payload.getD idx 0#64 = expected) (alu + 4) (mem + 1) br md := by
  rcases h with ⟨st, s, hrun, hpc, hcd, hm, hx1, hx10, hx11, hcost, hacc⟩
  have hsext : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * idx)) = BitVec.ofNat 64 (8 * idx) :=
    sext12_small (8 * idx) (by omega)
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 (BitVec.ofNat 12 (8 * idx))
    (by rw [hcd, hpc]; exact hf0)
    (by rw [hx10, hsext]; exact inBase_valid_dword idx (Nat.lt_of_lt_of_le hidx hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 k (by omega)))
  have hcd1 : s1.code = loadWords CODE_BASE checkerWords := hcd1'.trans hcd
  have hx5_1 : s1.getReg .x5 = payload.getD idx 0#64 :=
    (reg_eq hr1).trans (by rw [hm, hx10, hsext, getD_eq hidx]; exact readDword_initPureMem payload idx hidx hmax)
  rcases mk_step_reg (by decide) (step_LUI s1 .x6 lo_u20 (by rw [hcd1, hp1]; exact hf1)) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) :=
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 (k + 1) (by omega)))
  have hcd2 : s2.code = loadWords CODE_BASE checkerWords := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_ADDI s2 .x6 .x6 lo_l12 (by rw [hcd2, hp2]; exact hf2)) with
    ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) :=
    hp3'.trans ((congrArg (· + 4#64) hp2).trans (code_pc_add4 (k + 2) (by omega)))
  have hcd3 : s3.code = loadWords CODE_BASE checkerWords := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_XOR s3 .x5 .x5 .x6 (by rw [hcd3, hp3]; exact hf3)) with
    ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) :=
    hp4'.trans ((congrArg (· + 4#64) hp3).trans (code_pc_add4 (k + 3) (by omega)))
  have hcd4 : s4.code = loadWords CODE_BASE checkerWords := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_OR s4 .x28 .x28 .x5 (by rw [hcd4, hp4]; exact hf4)) with
    ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩
  have hx6_3 : s3.getReg .x6 = expected := (reg_eq hr3).trans (by rw [reg_eq hr2, hexp])
  have hx5_3 : s3.getReg .x5 = payload.getD idx 0#64 :=
    (reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans hx5_1)
  have hx5_4 : s4.getReg .x5 = payload.getD idx 0#64 ^^^ expected :=
    (reg_eq hr4).trans (by rw [hx5_3, hx6_3])
  have hx28_4 : s4.getReg .x28 = s.getReg .x28 :=
    (reg_ne hr4 .x28 (by decide)).trans ((reg_ne hr3 .x28 (by decide)).trans
      ((reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide))))
  refine ⟨st + 5, s5,
    stepN_trans hrun (by
      rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
          stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]),
    hp5'.trans ((congrArg (· + 4#64) hp4).trans (code_pc_add4 (k + 4) (by omega))),
    hcd5'.trans hcd4,
    hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hm)))),
    (reg_ne hr5 .x1 (by decide)).trans ((reg_ne hr4 .x1 (by decide)).trans
      ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)))),
    (reg_ne hr5 .x10 (by decide)).trans ((reg_ne hr4 .x10 (by decide)).trans
      ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)))),
    (reg_ne hr5 .x11 (by decide)).trans ((reg_ne hr4 .x11 (by decide)).trans
      ((reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)))),
    ?_, ?_⟩
  · rw [hco5, hco4, hco3, hco2, hco1]
    simp only [CostVec.add_assoc]; exact cost_le_step hcost
  · rw [reg_eq hr5, hx28_4, hx5_4, or_eq_zero_iff, xor_eq_zero_iff, hacc]

private theorem acc_map {payload : List Word} {s0 : MachineState} {k alu mem br md : Nat} {P Q : Prop}
    (h : AccAt payload s0 k P alu mem br md) (hiff : P ↔ Q) :
    AccAt payload s0 k Q alu mem br md := by
  rcases h with ⟨st, s, hrun, hpc, hcd, hm, hx1, hx10, hx11, hcost, hacc⟩
  exact ⟨st, s, hrun, hpc, hcd, hm, hx1, hx10, hx11, hcost, hacc.trans hiff⟩
"""


def emit_piece_a(asm: Asm, marks: Dict[str, int]) -> str:
    words_lean = "[" + ", ".join(f"0x{op.word:08x}#32" for op in asm.ops) + "]"
    cost_lean = (
        f"{{ alu := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {MAX_ALU} }}, "
        f"mem := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {MAX_MEM} }}, "
        f"branch := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {MAX_BR} }}, "
        f"mulDiv := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {MAX_MD} }} }}"
    )
    return (
        "import Wrela.Constitution.Bridge\n\n"
        "open Wrela.Semantics\nopen Wrela.Isa.Rv64\nopen Wrela.Constitution\n\n"
        f"def checkerWords : List (BitVec 32) := {words_lean}\n\n"
        f"def checkerCostBound : Wrela.Constitution.CostBound := {cost_lean}\n\n"
        f"theorem checker_words_exact : checkerWords = {words_lean} := rfl\n\n"
        f"theorem checker_cost_exact : checkerCostBound = {cost_lean} := rfl\n\n"
        + emit_chunked_fetch(asm.ops)
        + LEAN_CORE_HELPERS
    )


# ---------------------------------------------------------------------------
# Lean 4 Solution emitter — Piece B: Predicates + Block execution theorems
# ---------------------------------------------------------------------------

def emit_acc_chain(
    thm_name: str,
    pred_name: str,
    start_pc: int,
    checks: List[Tuple[str, int, Tuple]],
) -> Tuple[str, int, int, int]:
    """Emit a named Prop predicate + AccAt transition theorem for straight-line word checks."""
    pred_conj: List[str] = []
    step_lines: List[str] = []
    k = start_pc
    d_alu = 0
    d_mem = 0
    for kind, idx, args in checks:
        if kind == "zero":
            pred_conj.append(f"p.getD {idx} 0#64 = 0#64")
            step_lines.append(
                f"  have h := acc_zero h (by decide) (by decide) (Nat.lt_of_lt_of_le (by decide : {idx} < 65) h65) hmax hc_{k} hc_{k+1}"
            )
            k += 2
            d_alu += 1
            d_mem += 1
        elif kind == "imm":
            (val,) = args
            pred_conj.append(f"p.getD {idx} 0#64 = {val}#64")
            step_lines.append(
                f"  have h := acc_imm h (by decide) (by decide) (by decide) (Nat.lt_of_lt_of_le (by decide : {idx} < 65) h65) hmax hc_{k} hc_{k+1} hc_{k+2}"
            )
            k += 3
            d_alu += 2
            d_mem += 1
        elif kind == "u64":
            lo32, hi32 = args
            exp = ((hi32 & 0xFFFFFFFF) << 32) | (lo32 & 0xFFFFFFFF)
            pred_conj.append(f"p.getD {idx} 0#64 = 0x{exp:016x}#64")
            hcs = " ".join(f"hc_{k + j}" for j in range(9))
            step_lines.append(
                f"  have h := acc_u64 (expected := 0x{exp:016x}#64) h (by decide) (by decide) (Nat.lt_of_lt_of_le (by decide : {idx} < 65) h65) hmax rfl {hcs}"
            )
            k += 9
            d_alu += 8
            d_mem += 1
        elif kind == "u32":
            (lo32,) = args
            exp = lo32 & 0xFFFFFFFF
            pred_conj.append(f"p.getD {idx} 0#64 = 0x{exp:016x}#64")
            hcs = " ".join(f"hc_{k + j}" for j in range(5))
            step_lines.append(
                f"  have h := acc_u32 (expected := 0x{exp:016x}#64) h (by decide) (by decide) (Nat.lt_of_lt_of_le (by decide : {idx} < 65) h65) hmax rfl {hcs}"
            )
            k += 5
            d_alu += 4
            d_mem += 1
        else:
            raise ValueError(kind)

    pred_body = " ∧\n  ".join(pred_conj)
    # Build clean iff between left-nested (((P ∧ c0) ∧ c1) ...) and P ∧ pred_name p
    n = len(checks)
    pat = "hp"
    for i in range(n):
        pat = f"⟨{pat}, c{i}⟩"
    rhs_tuple = "⟨" + ", ".join(f"c{i}" for i in range(n)) + "⟩"
    bwd_expr = "hp"
    for i in range(n):
        bwd_expr = f"⟨{bwd_expr}, c{i}⟩"

    code = f"""
private def {pred_name} (p : List Word) : Prop :=
  {pred_body}

private theorem {thm_name} {{p : List Word}} {{s0 : MachineState}} {{P : Prop}} {{alu mem br md : Nat}}
    (h : AccAt p s0 {start_pc} P alu mem br md)
    (h65 : 65 ≤ p.length) (hmax : p.length ≤ MAX_ARRAY_LEN) :
    AccAt p s0 {k} (P ∧ {pred_name} p) (alu + {d_alu}) (mem + {d_mem}) br md := by
{chr(10).join(step_lines)}
  apply acc_map (by simpa only [Nat.add_assoc] using h)
  exact ⟨fun {pat} => ⟨hp, {rhs_tuple}⟩, fun ⟨hp, {rhs_tuple}⟩ => {bwd_expr}⟩
"""
    return code, k, d_alu, d_mem


def emit_piece_b1(marks: Dict[str, int]) -> str:
    rej = marks["reject"]
    fin = marks["finish"]
    parts: List[str] = [f"""
private def tieWire : TiePolicy → Word
  | .any => 0#64
  | .smallest => 1#64
  | .largest => 2#64

private def extW7 : Bool → Bool → BitVec 32
  | false, false => 0x005ef663#32
  | false, true  => 0x01d2e663#32
  | true,  false => 0x01d2f663#32
  | true,  true  => 0x005ee663#32

private def extPack3 (isMax isLargest : Bool) : Word :=
  ((BitVec.zeroExtend 64 (extW7 isMax isLargest)) <<< 32) ||| 0x0003be83#64

private def BoundsOK (p : List Word) : Prop :=
  1 ≤ (p.getD 2 0#64).toNat ∧
  (p.getD 2 0#64).toNat ≤ (p.getD 3 0#64).toNat ∧
  (p.getD 3 0#64).toNat ≤ 1024

private def DirTieP3OK (p : List Word) : Prop :=
  ∃ (isMax : Bool) (tie : TiePolicy),
    p.getD 30 0#64 = tieWire tie ∧
    p.getD 24 0#64 = (if isMax then 7#64 else 4#64) ∧
    p.getD 28 0#64 = (if isMax then 4#64 else 7#64) ∧
    p.getD 60 0#64 = extPack3 isMax (tie == .largest)

private def BudgetOK (p : List Word) : Prop :=
  1 ≤ (p.getD 32 0#64).toNat ∧
  (p.getD 32 0#64).toNat < 65536 ∧
  6 * (p.getD 32 0#64).toNat ≤ (p.getD 31 0#64).toNat ∧
  3 ≤ (p.getD 35 0#64).toNat
"""]

    c_hdr, k_hdr, _, _ = emit_acc_chain(
        "exec_hdr_fixed", "HdrFixedOK", marks["hdr_fixed"],
        [("zero", 0, ()), ("imm", 1, (1,)), ("zero", 4, ()), ("imm", 5, (1,)),
         ("zero", 6, ()), ("zero", 7, ()), ("imm", 8, (2,))],
    )
    assert k_hdr == marks["hdr_bounds"]
    parts.append(c_hdr)

    c_s1, k_s1, _, _ = emit_acc_chain(
        "exec_spec1", "Spec1OK", marks["spec1"],
        [(("zero" if v == 0 else "imm"), idx, (() if v == 0 else (v,)))
         for idx, v in [(9, 2), (10, 2), (11, 4), (12, 0), (13, 2), (14, 0),
                        (15, 8), (16, 0), (17, 0), (18, 2), (19, 0)]],
    )
    assert k_s1 == marks["spec2"]
    parts.append(c_s1)

    c_s2, k_s2, _, _ = emit_acc_chain(
        "exec_spec2", "Spec2OK", marks["spec2"],
        [(("zero" if v == 0 else "imm"), idx, (() if v == 0 else (v,)))
         for idx, v in [(20, 2), (21, 3), (22, 3), (23, 0), (25, 0), (26, 3), (27, 0), (29, 0)]],
    )
    assert k_s2 == marks["dispatch"]
    parts.append(c_s2)

    cb_vals = [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0]
    c_cb1, k_cb1, _, _ = emit_acc_chain(
        "exec_cb1", "Cb1OK", marks["cb1"],
        [(("zero" if cb_vals[i] == 0 else "imm"), 36 + i, (() if cb_vals[i] == 0 else (cb_vals[i],)))
         for i in range(10)],
    )
    assert k_cb1 == marks["cb2"]
    parts.append(c_cb1)

    c_cb2, k_cb2, _, _ = emit_acc_chain(
        "exec_cb2", "Cb2OK", marks["cb2"],
        [(("zero" if cb_vals[i] == 0 else "imm"), 36 + i, (() if cb_vals[i] == 0 else (cb_vals[i],)))
         for i in range(10, 20)],
    )
    assert k_cb2 == marks["code1"]
    parts.append(c_cb2)

    c_cd1, k_cd1, _, _ = emit_acc_chain(
        "exec_code1", "Code1OK", marks["code1"],
        [("imm", 56, (15,)),
         ("u64", 57, (EXT_W[0], EXT_W[1])),
         ("u64", 58, (EXT_W[2], EXT_W[3])),
         ("u64", 59, (EXT_W[4], EXT_W[5]))],
    )
    assert k_cd1 == marks["code2"]
    parts.append(c_cd1)

    c_cd2, k_cd2, _, _ = emit_acc_chain(
        "exec_code2", "Code2OK", marks["code2"],
        [("u64", 61, (EXT_W[8], EXT_W[9])),
         ("u64", 62, (EXT_W[10], EXT_W[11])),
         ("u64", 63, (EXT_W[12], EXT_W[13])),
         ("u32", 64, (EXT_W[14],))],
    )
    assert k_cd2 == marks["finish"]
    parts.append(c_cd2)

    parts.append(f"""
private def AcceptedPayload (p : List Word) : Prop :=
  65 ≤ p.length ∧ HdrFixedOK p ∧ BoundsOK p ∧ Spec1OK p ∧ Spec2OK p ∧
  DirTieP3OK p ∧ BudgetOK p ∧ Cb1OK p ∧ Cb2OK p ∧ Code1OK p ∧ Code2OK p

private inductive K1Result (p : List Word) : Prop where
  | accepted (steps : Nat) (s' : MachineState)
      (hrun : stepN steps (initPureState checkerWords {{ arrays := [p], scalars := [] }}) = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hcost : s'.cost.le (checkerCostBound.eval p.length))
      (hx10 : s'.getReg .x10 = 0#64)
      (hvalid : AcceptedPayload p)
  | rejected (steps : Nat) (s' : MachineState)
      (hrun : stepN steps (initPureState checkerWords {{ arrays := [p], scalars := [] }}) = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hcost : s'.cost.le (checkerCostBound.eval p.length))
      (hx10 : s'.getReg .x10 = 1#64)
      (hnot : ¬ AcceptedPayload p)

private theorem eval_checker_cost (n : Nat) :
    checkerCostBound.eval n = {{ alu := {MAX_ALU}, mem := {MAX_MEM}, branch := {MAX_BR}, mulDiv := {MAX_MD} }} := by
  unfold CostBound.eval checkerCostBound
  simp only [eval_const_bound]

private theorem reject_from {{p : List Word}} {{st alu mem br md : Nat}} {{s : MachineState}}
    (hrun : stepN st (initPureState checkerWords {{ arrays := [p], scalars := [] }}) = some s)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {rej}))
    (hcd : s.code = loadWords CODE_BASE checkerWords)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hcost : s.cost.le (CostVec.zero + {{ alu := alu, mem := mem, branch := br, mulDiv := md }}))
    (ha : alu + 1 ≤ {MAX_ALU}) (hm : mem ≤ {MAX_MEM}) (hb : br + 1 ≤ {MAX_BR}) (hd : md ≤ {MAX_MD})
    (hnot : ¬ AcceptedPayload p) :
    K1Result p := by
  rcases mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hcd, hpc]; exact hc_{rej})) with
    ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {rej + 1}) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 {rej} (by decide)))
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
  have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hcd, hp1]; exact hc_{rej + 1}) (by rw [hx1_1]; rfl)
  rw [MachineState.setReg_x0] at hs2r
  rcases mk_step_pc hs2r with ⟨s2, hs2, hp2', _, _, hco2, hr2⟩
  refine K1Result.rejected (st + 2) s2
    (stepN_trans hrun (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]))
    (by rw [hp2', hx1_1]; rfl) ?_ ((hr2 .x10).trans ((reg_eq hr1).trans rfl)) hnot
  rw [eval_checker_cost, hco2, hco1]
  obtain ⟨ca, cm, cb, cd⟩ := hcost
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ca cm cb cd ⊢ <;> omega

private theorem exec_finish {{p : List Word}} {{alu mem br md : Nat}}
    (h : AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {fin} (AcceptedPayload p) alu mem br md)
    (ha : alu + 1 ≤ {MAX_ALU}) (hm : mem ≤ {MAX_MEM}) (hb : br + 2 ≤ {MAX_BR}) (hd : md ≤ {MAX_MD}) :
    K1Result p := by
  rcases h with ⟨st, s, hrun, hpc, hcd, _, hx1, _, _, hcost, hacc⟩
  have hs1r := step_BNE s .x28 .x0 {4 * (rej - fin)}#13 (by rw [hcd, hpc]; exact hc_{fin})
    (by decide) (fun _ => by rw [hpc]; rfl)
  have ht : s.pc + BitVec.signExtend 64 {4 * (rej - fin)}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by
    rw [hpc]; rfl
  have hf : s.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {fin + 1}) :=
    (congrArg (· + 4#64) hpc).trans (code_pc_add4 {fin} (by decide))
  rw [ht, hf] at hs1r
  by_cases hx28 : s.getReg .x28 = 0#64
  · have hcond : (s.getReg .x28 != s.getReg .x0) = false := by rw [hx28]; rfl
    rw [hcond, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs1r
    rcases mk_step_pc hs1r with ⟨s1, hs1, hp1, hcd1', _, hco1, hr1⟩
    rcases mk_step_reg (by decide) (step_ADDI s1 .x10 .x0 0#12 (by rw [hcd1', hcd, hp1]; exact hc_{fin + 1})) with
      ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩
    have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {fin + 2}) :=
      hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 {fin + 1} (by decide)))
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := (reg_ne hr2 .x1 (by decide)).trans ((hr1 .x1).trans hx1)
    have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hcd, hp2]; exact hc_{fin + 2}) (by rw [hx1_2]; rfl)
    rw [MachineState.setReg_x0] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3', _, _, hco3, hr3⟩
    refine K1Result.accepted (st + 3) s3
      (stepN_trans hrun (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]))
      (by rw [hp3', hx1_2]; rfl) ?_ ((hr3 .x10).trans ((reg_eq hr2).trans rfl)) (hacc.mp hx28)
    rw [eval_checker_cost, hco3, hco2, hco1]
    obtain ⟨ca, cm, cb, cd⟩ := hcost
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ca cm cb cd ⊢ <;> omega
  · have hcond : (s.getReg .x28 != s.getReg .x0) = true := by
      have h0 : s.getReg .x0 = 0#64 := rfl
      rw [h0, bne_iff_ne]; exact hx28
    rw [hcond, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs1r
    rcases mk_step_pc hs1r with ⟨s1, hs1, hp1, hcd1', _, hco1, hr1⟩
    exact reject_from (st := st + 1) (alu := alu) (mem := mem) (br := br + 1) (md := md)
      (stepN_trans hrun (by rw [stepN_cons 0 s s1 hs1, stepN_zero]))
      hp1 (hcd1'.trans hcd) ((hr1 .x1).trans hx1)
      (by rw [hco1]; exact cost_le_step hcost)
      ha hm (by omega) hd (fun hok => hx28 (hacc.mpr hok))
""")
    return "\n".join(parts)


def emit_piece_b2(marks: Dict[str, int]) -> str:
    rej = marks["reject"]
    hb = marks["hdr_bounds"]
    sp1 = marks["spec1"]
    dp = marks["dispatch"]
    ml = marks["min_large"]
    tm = marks["try_max"]
    xl = marks["max_large"]
    p3 = marks["check_p3"]
    bg = marks["budget"]
    cb1 = marks["cb1"]
    lo6_u20, lo6_l12 = split_u32_lui_addi(EXT_W[6])
    w7_ms_u20, w7_ms_l12 = split_u32_lui_addi(EXT_W7[("min", "small")])
    w7_ml_u20, w7_ml_l12 = split_u32_lui_addi(EXT_W7[("min", "large")])
    w7_xs_u20, w7_xs_l12 = split_u32_lui_addi(EXT_W7[("max", "small")])
    w7_xl_u20, w7_xl_l12 = split_u32_lui_addi(EXT_W7[("max", "large")])

    return f"""
private theorem acc_weaken_cost {{p : List Word}} {{s0 : MachineState}} {{k : Nat}} {{P : Prop}}
    {{a1 m1 b1 d1 a2 m2 b2 d2 : Nat}}
    (h : AccAt p s0 k P a1 m1 b1 d1)
    (ha : a1 ≤ a2) (hm : m1 ≤ m2) (hb : b1 ≤ b2) (hd : d1 ≤ d2) :
    AccAt p s0 k P a2 m2 b2 d2 := by
  rcases h with ⟨st, s, hrun, hpc, hcd, hm0, hx1, hx10, hx11, hcost, hacc⟩
  refine ⟨st, s, hrun, hpc, hcd, hm0, hx1, hx10, hx11, ?_, hacc⟩
  obtain ⟨ca, cm, cb, cd⟩ := hcost
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ca cm cb cd ⊢ <;> omega

private theorem ult_iff_lt (a b : Word) : BitVec.ult a b = true ↔ a.toNat < b.toNat := by
  unfold BitVec.ult; simp

private theorem tie_of_lt3 (w : Word) (h : w.toNat < 3) :
    ∃ t : TiePolicy, w = tieWire t := by
  have hcases : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact ⟨.any, BitVec.eq_of_toNat_eq h0⟩
  · exact ⟨.smallest, BitVec.eq_of_toNat_eq h1⟩
  · exact ⟨.largest, BitVec.eq_of_toNat_eq h2⟩

private theorem tieWire_toNat_lt3 (t : TiePolicy) : (tieWire t).toNat < 3 := by
  cases t <;> decide

private theorem exec_hdr (p : List Word) (hmax : p.length ≤ MAX_ARRAY_LEN) :
    K1Result p ∨ (65 ≤ p.length ∧ BoundsOK p ∧
      AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {sp1} (HdrFixedOK p) 13 9 4 0) := by
  let s0 := initPureState checkerWords {{ arrays := [p], scalars := [] }}
  have hm0 : s0.mem = initMemWords IN_BASE p := congrArg (initMemWords IN_BASE) (List.append_nil p)
  rcases mk_step_reg (by decide) (step_ADDI s0 .x28 .x0 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc_0)) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := hp1'
  have hcd1 : s1.code = loadWords CODE_BASE checkerWords := hcd1'
  rcases mk_step_reg (by decide) (step_ADDI s1 .x6 .x0 65#12 (by rw [hcd1, hp1]; exact hc_1)) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := hp2'.trans (by rw [hp1]; rfl)
  have hcd2 : s2.code = loadWords CODE_BASE checkerWords := hcd2'.trans hcd1
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 p.length :=
    (reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans rfl)
  have hx6_2 : s2.getReg .x6 = 65#64 := (reg_eq hr2).trans rfl
  have hs3r := step_BLTU s2 .x11 .x6 {4 * (rej - 2)}#13 (by rw [hcd2, hp2]; exact hc_2)
    (by decide) (fun _ => by rw [hp2]; rfl)
  have ht3 : s2.pc + BitVec.signExtend 64 {4 * (rej - 2)}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp2]; rfl
  have hf3 : s2.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp2]; rfl
  rw [ht3, hf3, hx11_2, hx6_2] at hs3r
  have hplen : (BitVec.ofNat 64 p.length).toNat = p.length :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmax (by decide))
  by_cases h65 : 65 ≤ p.length
  · have hcond : BitVec.ult (BitVec.ofNat 64 p.length) 65#64 = false := by
      unfold BitVec.ult; rw [hplen]; exact decide_eq_false (by change ¬ p.length < 65; omega)
    rw [hcond, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3, hcd3', hm3', hco3, hr3⟩
    have hacc3 : AccAt p s0 3 True 2 0 1 0 :=
      ⟨3, s3, by rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
       hp3, hcd3'.trans hcd2, hm3'.trans (hm2'.trans (hm1'.trans hm0)),
       (hr3 .x1).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans rfl)),
       (hr3 .x10).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans rfl)),
       (hr3 .x11).trans hx11_2,
       by rw [hco3, hco2, hco1, initPureState_cost]; exact ⟨by decide, by decide, by decide, by decide⟩,
       ⟨fun _ => trivial, fun _ => (hr3 .x28).trans ((reg_ne hr2 .x28 (by decide)).trans ((reg_eq hr1).trans rfl))⟩⟩
    have hfx := exec_hdr_fixed hacc3 h65 hmax
    rcases hfx with ⟨st, sb, hrunb, hpcb, hcdb, hmb, hx1b, hx10b, hx11b, hcostb, haccb⟩
    have h2lt : 2 < p.length := Nat.lt_of_lt_of_le (by decide) h65
    have h3lt : 3 < p.length := Nat.lt_of_lt_of_le (by decide) h65
    rcases mk_step_reg (by decide) (step_LD sb .x18 .x10 16#12 (by rw [hcdb, hpcb]; exact hc_{hb})
      (by rw [hx10b, sext12_small 16 (by decide)]; exact inBase_valid_dword 2 (by decide))) with
      ⟨b1, hb1, hp_b1', hcd_b1', hm_b1', hco_b1, hr_b1⟩
    have hp_b1 : b1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {hb + 1}) :=
      hp_b1'.trans ((congrArg (· + 4#64) hpcb).trans (code_pc_add4 {hb} (by decide)))
    have hcd_b1 : b1.code = loadWords CODE_BASE checkerWords := hcd_b1'.trans hcdb
    have hx18_1 : b1.getReg .x18 = p.getD 2 0#64 :=
      (reg_eq hr_b1).trans (by rw [hmb, hx10b, sext12_small 16 (by decide), getD_eq h2lt]; exact readDword_initPureMem p 2 h2lt hmax)
    rcases mk_step_reg (by decide) (step_LD b1 .x19 .x10 24#12 (by rw [hcd_b1, hp_b1]; exact hc_{hb + 1})
      (by rw [reg_ne hr_b1 .x10 (by decide), hx10b, sext12_small 24 (by decide)]; exact inBase_valid_dword 3 (by decide))) with
      ⟨b2, hb2, hp_b2', hcd_b2', hm_b2', hco_b2, hr_b2⟩
    have hp_b2 : b2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {hb + 2}) :=
      hp_b2'.trans ((congrArg (· + 4#64) hp_b1).trans (code_pc_add4 {hb + 1} (by decide)))
    have hcd_b2 : b2.code = loadWords CODE_BASE checkerWords := hcd_b2'.trans hcd_b1
    have hx18_2 : b2.getReg .x18 = p.getD 2 0#64 := (reg_ne hr_b2 .x18 (by decide)).trans hx18_1
    have hx19_2 : b2.getReg .x19 = p.getD 3 0#64 :=
      (reg_eq hr_b2).trans (by rw [hm_b1', hmb, reg_ne hr_b1 .x10 (by decide), hx10b, sext12_small 24 (by decide), getD_eq h3lt]; exact readDword_initPureMem p 3 h3lt hmax)
    have hrun_b2 : stepN (st + 2) s0 = some b2 :=
      stepN_trans hrunb (by rw [stepN_cons 1 sb b1 hb1, stepN_cons 0 b1 b2 hb2, stepN_zero])
    have hcost_b2 : b2.cost.le (CostVec.zero + {{ alu := 12, mem := 9, branch := 1, mulDiv := 0 }}) := by
      rw [hco_b2, hco_b1, CostVec.add_assoc]; exact cost_le_step hcostb
    have hx1_b2 : b2.getReg .x1 = HALT_ADDR := (reg_ne hr_b2 .x1 (by decide)).trans ((reg_ne hr_b1 .x1 (by decide)).trans hx1b)
    have hb3r := step_BEQ b2 .x18 .x0 {4 * (rej - (hb + 2))}#13 (by rw [hcd_b2, hp_b2]; exact hc_{hb + 2})
      (by decide) (fun _ => by rw [hp_b2]; rfl)
    have ht_b3 : b2.pc + BitVec.signExtend 64 {4 * (rej - (hb + 2))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp_b2]; rfl
    have hf_b3 : b2.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {hb + 3}) := by rw [hp_b2]; rfl
    rw [ht_b3, hf_b3, hx18_2] at hb3r
    by_cases hmin0 : p.getD 2 0#64 = 0#64
    · have hc3 : (p.getD 2 0#64 == b2.getReg .x0) = true := by rw [hmin0]; rfl
      rw [hc3, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb3r
      rcases mk_step_pc hb3r with ⟨b3, hb3, hp_b3, hcd_b3', _, hco_b3, hr_b3⟩
      exact Or.inl (reject_from (alu := 12) (mem := 9) (br := 2) (md := 0)
        (stepN_trans hrun_b2 (by rw [stepN_cons 0 b2 b3 hb3, stepN_zero]))
        hp_b3 (hcd_b3'.trans hcd_b2) ((hr_b3 .x1).trans hx1_b2)
        (by rw [hco_b3]; exact cost_le_step hcost_b2) (by decide) (by decide) (by decide) (by decide)
        (fun hok => by have h1 := hok.2.2.1.1; rw [hmin0] at h1; exact absurd h1 (by decide)))
    · have hmin1 : 1 ≤ (p.getD 2 0#64).toNat := by
        have hne : (p.getD 2 0#64).toNat ≠ 0 := fun hz => hmin0 (BitVec.eq_of_toNat_eq hz)
        omega
      have hc3 : (p.getD 2 0#64 == b2.getReg .x0) = false := by
        have h0 : b2.getReg .x0 = 0#64 := rfl; rw [h0, beq_eq_false_iff_ne]; exact hmin0
      rw [hc3, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hb3r
      rcases mk_step_pc hb3r with ⟨b3, hb3, hp_b3, hcd_b3', hm_b3', hco_b3, hr_b3⟩
      have hcd_b3 : b3.code = loadWords CODE_BASE checkerWords := hcd_b3'.trans hcd_b2
      have hrun_b3 : stepN ((st + 2) + 1) s0 = some b3 := stepN_trans hrun_b2 (by rw [stepN_cons 0 b2 b3 hb3, stepN_zero])
      have hcost_b3 : b3.cost.le (CostVec.zero + {{ alu := 12, mem := 9, branch := 2, mulDiv := 0 }}) := by
        rw [hco_b3]; exact cost_le_step hcost_b2
      have hb4r := step_BLTU b3 .x19 .x18 {4 * (rej - (hb + 3))}#13 (by rw [hcd_b3, hp_b3]; exact hc_{hb + 3})
        (by decide) (fun _ => by rw [hp_b3]; rfl)
      have ht_b4 : b3.pc + BitVec.signExtend 64 {4 * (rej - (hb + 3))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp_b3]; rfl
      have hf_b4 : b3.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {hb + 4}) := by rw [hp_b3]; rfl
      rw [ht_b4, hf_b4, hr_b3 .x19, hx19_2, hr_b3 .x18, hx18_2] at hb4r
      by_cases hle : (p.getD 2 0#64).toNat ≤ (p.getD 3 0#64).toNat
      · have hc4 : BitVec.ult (p.getD 3 0#64) (p.getD 2 0#64) = false := by
          unfold BitVec.ult; exact decide_eq_false (by omega)
        rw [hc4, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hb4r
        rcases mk_step_pc hb4r with ⟨b4, hb4, hp_b4, hcd_b4', hm_b4', hco_b4, hr_b4⟩
        have hcd_b4 : b4.code = loadWords CODE_BASE checkerWords := hcd_b4'.trans hcd_b3
        rcases mk_step_reg (by decide) (step_ADDI b4 .x6 .x0 1025#12 (by rw [hcd_b4, hp_b4]; exact hc_{hb + 4})) with
          ⟨b5, hb5, hp_b5', hcd_b5', hm_b5', hco_b5, hr_b5⟩
        have hp_b5 : b5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {hb + 5}) :=
          hp_b5'.trans ((congrArg (· + 4#64) hp_b4).trans (code_pc_add4 {hb + 4} (by decide)))
        have hcd_b5 : b5.code = loadWords CODE_BASE checkerWords := hcd_b5'.trans hcd_b4
        have hrun_b5 : stepN (((st + 2) + 1) + 2) s0 = some b5 :=
          stepN_trans hrun_b3 (by rw [stepN_cons 1 b3 b4 hb4, stepN_cons 0 b4 b5 hb5, stepN_zero])
        have hcost_b5 : b5.cost.le (CostVec.zero + {{ alu := 13, mem := 9, branch := 3, mulDiv := 0 }}) := by
          rw [hco_b5, hco_b4, CostVec.add_assoc]; exact cost_le_step hcost_b3
        have hb6r := step_BGEU b5 .x19 .x6 {4 * (rej - (hb + 5))}#13 (by rw [hcd_b5, hp_b5]; exact hc_{hb + 5})
          (by decide) (fun _ => by rw [hp_b5]; rfl)
        have ht_b6 : b5.pc + BitVec.signExtend 64 {4 * (rej - (hb + 5))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp_b5]; rfl
        have hf_b6 : b5.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {sp1}) := by rw [hp_b5]; rfl
        have hx19_5 : b5.getReg .x19 = p.getD 3 0#64 := (reg_ne hr_b5 .x19 (by decide)).trans ((hr_b4 .x19).trans ((hr_b3 .x19).trans hx19_2))
        have hx6_5 : b5.getReg .x6 = 1025#64 := (reg_eq hr_b5).trans rfl
        rw [ht_b6, hf_b6, hx19_5, hx6_5] at hb6r
        by_cases h1024 : (p.getD 3 0#64).toNat ≤ 1024
        · have hc6 : (!BitVec.ult (p.getD 3 0#64) 1025#64) = false := by
            unfold BitVec.ult; rw [decide_eq_true (by change (p.getD 3 0#64).toNat < 1025; omega)]; rfl
          rw [hc6, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hb6r
          rcases mk_step_pc hb6r with ⟨b6, hb6, hp_b6, hcd_b6', hm_b6', hco_b6, hr_b6⟩
          refine Or.inr ⟨h65, ⟨hmin1, hle, h1024⟩, (((st + 2) + 1) + 2) + 1, b6,
            stepN_trans hrun_b5 (by rw [stepN_cons 0 b5 b6 hb6, stepN_zero]),
            hp_b6, hcd_b6'.trans hcd_b5,
            hm_b6'.trans (hm_b5'.trans (hm_b4'.trans (hm_b3'.trans (hm_b2'.trans (hm_b1'.trans hmb))))),
            (hr_b6 .x1).trans ((reg_ne hr_b5 .x1 (by decide)).trans ((hr_b4 .x1).trans ((hr_b3 .x1).trans hx1_b2))),
            (hr_b6 .x10).trans ((reg_ne hr_b5 .x10 (by decide)).trans ((hr_b4 .x10).trans ((hr_b3 .x10).trans ((reg_ne hr_b2 .x10 (by decide)).trans ((reg_ne hr_b1 .x10 (by decide)).trans hx10b))))),
            (hr_b6 .x11).trans ((reg_ne hr_b5 .x11 (by decide)).trans ((hr_b4 .x11).trans ((hr_b3 .x11).trans ((reg_ne hr_b2 .x11 (by decide)).trans ((reg_ne hr_b1 .x11 (by decide)).trans hx11b))))),
            by rw [hco_b6]; exact cost_le_step hcost_b5,
            ?_⟩
          have hx28_6 : b6.getReg .x28 = sb.getReg .x28 :=
            (hr_b6 .x28).trans ((reg_ne hr_b5 .x28 (by decide)).trans ((hr_b4 .x28).trans ((hr_b3 .x28).trans ((reg_ne hr_b2 .x28 (by decide)).trans (reg_ne hr_b1 .x28 (by decide))))))
          rw [hx28_6]; exact haccb.trans ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
        · have hc6 : (!BitVec.ult (p.getD 3 0#64) 1025#64) = true := by
            unfold BitVec.ult; rw [decide_eq_false (by change ¬ (p.getD 3 0#64).toNat < 1025; omega)]; rfl
          rw [hc6, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb6r
          rcases mk_step_pc hb6r with ⟨b6, hb6, hp_b6, hcd_b6', _, hco_b6, hr_b6⟩
          exact Or.inl (reject_from (alu := 13) (mem := 9) (br := 4) (md := 0)
            (stepN_trans hrun_b5 (by rw [stepN_cons 0 b5 b6 hb6, stepN_zero]))
            hp_b6 (hcd_b6'.trans hcd_b5)
            ((hr_b6 .x1).trans ((reg_ne hr_b5 .x1 (by decide)).trans ((hr_b4 .x1).trans ((hr_b3 .x1).trans hx1_b2))))
            (by rw [hco_b6]; exact cost_le_step hcost_b5) (by decide) (by decide) (by decide) (by decide)
            (fun hok => h1024 hok.2.2.1.2.2))
      · have hc4 : BitVec.ult (p.getD 3 0#64) (p.getD 2 0#64) = true := by
          unfold BitVec.ult; exact decide_eq_true (by omega)
        rw [hc4, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hb4r
        rcases mk_step_pc hb4r with ⟨b4, hb4, hp_b4, hcd_b4', _, hco_b4, hr_b4⟩
        exact Or.inl (reject_from (alu := 12) (mem := 9) (br := 3) (md := 0)
          (stepN_trans hrun_b3 (by rw [stepN_cons 0 b3 b4 hb4, stepN_zero]))
          hp_b4 (hcd_b4'.trans hcd_b3) ((hr_b4 .x1).trans ((hr_b3 .x1).trans hx1_b2))
          (by rw [hco_b4]; exact cost_le_step hcost_b3) (by decide) (by decide) (by decide) (by decide)
          (fun hok => hle hok.2.2.1.2.1))
  · have hcond : BitVec.ult (BitVec.ofNat 64 p.length) 65#64 = true := by
      unfold BitVec.ult; rw [hplen]; exact decide_eq_true (by change p.length < 65; omega)
    rw [hcond, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3, hcd3', _, hco3, hr3⟩
    exact Or.inl (reject_from (alu := 2) (mem := 0) (br := 1) (md := 0)
      (by rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero])
      hp3 (hcd3'.trans hcd2)
      ((hr3 .x1).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans rfl)))
      (by rw [hco3, hco2, hco1, initPureState_cost]; exact ⟨by decide, by decide, by decide, by decide⟩)
      (by decide) (by decide) (by decide) (by decide)
      (fun hok => h65 hok.1))

private theorem exec_check_p3 {{p : List Word}} {{P : Prop}} {{st alu mem br md : Nat}}
    {{s : MachineState}} {{isMax isLargest : Bool}}
    (hrun : stepN st (initPureState checkerWords {{ arrays := [p], scalars := [] }}) = some s)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3}))
    (hcd : s.code = loadWords CODE_BASE checkerWords)
    (hm : s.mem = initMemWords IN_BASE p)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 p.length)
    (hx23 : s.getReg .x23 = BitVec.zeroExtend 64 (extW7 isMax isLargest))
    (hcost : s.cost.le (CostVec.zero + {{ alu := alu, mem := mem, branch := br, mulDiv := md }}))
    (hacc : s.getReg .x28 = 0#64 ↔ P)
    (h65 : 65 ≤ p.length) (hmax : p.length ≤ MAX_ARRAY_LEN) :
    AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {bg}
      (P ∧ p.getD 60 0#64 = extPack3 isMax isLargest) (alu + 6) (mem + 1) br md := by
  have h60 : 60 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 480#12 (by rw [hcd, hpc]; exact hc_{p3})
    (by rw [hx10, sext12_small 480 (by decide)]; exact inBase_valid_dword 60 (by decide))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3 + 1}) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 {p3} (by decide)))
  have hcd1 : s1.code = loadWords CODE_BASE checkerWords := hcd1'.trans hcd
  have hx5_1 : s1.getReg .x5 = p.getD 60 0#64 :=
    (reg_eq hr1).trans (by rw [hm, hx10, sext12_small 480 (by decide), getD_eq h60]; exact readDword_initPureMem p 60 h60 hmax)
  rcases mk_step_reg (by decide) (step_SLLI s1 .x6 .x23 32#6 (by rw [hcd1, hp1]; exact hc_{p3 + 1})) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3 + 2}) :=
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 {p3 + 1} (by decide)))
  have hcd2 : s2.code = loadWords CODE_BASE checkerWords := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_LUI s2 .x7 {lo6_u20}#20 (by rw [hcd2, hp2]; exact hc_{p3 + 2})) with
    ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3 + 3}) :=
    hp3'.trans ((congrArg (· + 4#64) hp2).trans (code_pc_add4 {p3 + 2} (by decide)))
  have hcd3 : s3.code = loadWords CODE_BASE checkerWords := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_ADDI s3 .x7 .x7 {lo6_l12}#12 (by rw [hcd3, hp3]; exact hc_{p3 + 3})) with
    ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3 + 4}) :=
    hp4'.trans ((congrArg (· + 4#64) hp3).trans (code_pc_add4 {p3 + 3} (by decide)))
  have hcd4 : s4.code = loadWords CODE_BASE checkerWords := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_OR s4 .x6 .x6 .x7 (by rw [hcd4, hp4]; exact hc_{p3 + 4})) with
    ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3 + 5}) :=
    hp5'.trans ((congrArg (· + 4#64) hp4).trans (code_pc_add4 {p3 + 4} (by decide)))
  have hcd5 : s5.code = loadWords CODE_BASE checkerWords := hcd5'.trans hcd4
  rcases mk_step_reg (by decide) (step_XOR s5 .x5 .x5 .x6 (by rw [hcd5, hp5]; exact hc_{p3 + 5})) with
    ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {p3 + 6}) :=
    hp6'.trans ((congrArg (· + 4#64) hp5).trans (code_pc_add4 {p3 + 5} (by decide)))
  have hcd6 : s6.code = loadWords CODE_BASE checkerWords := hcd6'.trans hcd5
  rcases mk_step_reg (by decide) (step_OR s6 .x28 .x28 .x5 (by rw [hcd6, hp6]; exact hc_{p3 + 6})) with
    ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩
  have hx6_2 : s2.getReg .x6 = BitVec.zeroExtend 64 (extW7 isMax isLargest) <<< 32 :=
    (reg_eq hr2).trans (by rw [reg_ne hr1 .x23 (by decide), hx23]; rfl)
  have hx6_4 : s4.getReg .x6 = BitVec.zeroExtend 64 (extW7 isMax isLargest) <<< 32 :=
    (reg_ne hr4 .x6 (by decide)).trans ((reg_ne hr3 .x6 (by decide)).trans hx6_2)
  have hx7_4 : s4.getReg .x7 = 0x0003be83#64 := (reg_eq hr4).trans (by rw [reg_eq hr3]; rfl)
  have hx6_5 : s5.getReg .x6 = extPack3 isMax isLargest := (reg_eq hr5).trans (by rw [hx6_4, hx7_4]; rfl)
  have hx5_5 : s5.getReg .x5 = p.getD 60 0#64 :=
    (reg_ne hr5 .x5 (by decide)).trans ((reg_ne hr4 .x5 (by decide)).trans
      ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans hx5_1)))
  have hx5_6 : s6.getReg .x5 = p.getD 60 0#64 ^^^ extPack3 isMax isLargest :=
    (reg_eq hr6).trans (by rw [hx5_5, hx6_5])
  have hx28_6 : s6.getReg .x28 = s.getReg .x28 :=
    (reg_ne hr6 .x28 (by decide)).trans ((reg_ne hr5 .x28 (by decide)).trans ((reg_ne hr4 .x28 (by decide)).trans
      ((reg_ne hr3 .x28 (by decide)).trans ((reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide))))))
  refine ⟨st + 7, s7,
    stepN_trans hrun (by
      rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
          stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
          stepN_cons 0 s6 s7 hs7, stepN_zero]),
    hp7'.trans ((congrArg (· + 4#64) hp6).trans (code_pc_add4 {p3 + 6} (by decide))),
    hcd7'.trans hcd6,
    hm7'.trans (hm6'.trans (hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hm)))))),
    (reg_ne hr7 .x1 (by decide)).trans ((reg_ne hr6 .x1 (by decide)).trans ((reg_ne hr5 .x1 (by decide)).trans
      ((reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)))))),
    (reg_ne hr7 .x10 (by decide)).trans ((reg_ne hr6 .x10 (by decide)).trans ((reg_ne hr5 .x10 (by decide)).trans
      ((reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)))))),
    (reg_ne hr7 .x11 (by decide)).trans ((reg_ne hr6 .x11 (by decide)).trans ((reg_ne hr5 .x11 (by decide)).trans
      ((reg_ne hr4 .x11 (by decide)).trans ((reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)))))),
    ?_, ?_⟩
  · rw [hco7, hco6, hco5, hco4, hco3, hco2, hco1]
    simp only [CostVec.add_assoc]; exact cost_le_step hcost
  · rw [reg_eq hr7, hx28_6, hx5_6, or_eq_zero_iff, xor_eq_zero_iff, hacc]

private theorem exec_dispatch {{p : List Word}} {{P : Prop}} {{alu mem br md : Nat}}
    (h : AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {dp} P alu mem br md)
    (h65 : 65 ≤ p.length) (hmax : p.length ≤ MAX_ARRAY_LEN)
    (ha : alu + 2 ≤ {MAX_ALU}) (hm : mem + 1 ≤ {MAX_MEM}) (hb : br + 2 ≤ {MAX_BR}) (hd : md ≤ {MAX_MD}) :
    K1Result p ∨ AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {bg}
      (P ∧ DirTieP3OK p) (alu + 18) (mem + 4) (br + 4) md := by
  let s0 := initPureState checkerWords {{ arrays := [p], scalars := [] }}
  rcases h with ⟨st, s, hrun, hpc, hcd, hmem, hx1, hx10, hx11, hcost, hacc⟩
  have h30 : 30 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  have h24 : 24 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  have h28 : 28 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  rcases mk_step_reg (by decide) (step_LD s .x20 .x10 240#12 (by rw [hcd, hpc]; exact hc_{dp})
    (by rw [hx10, sext12_small 240 (by decide)]; exact inBase_valid_dword 30 (by decide))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 1}) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 {dp} (by decide)))
  have hcd1 : s1.code = loadWords CODE_BASE checkerWords := hcd1'.trans hcd
  have hx20_1 : s1.getReg .x20 = p.getD 30 0#64 :=
    (reg_eq hr1).trans (by rw [hmem, hx10, sext12_small 240 (by decide), getD_eq h30]; exact readDword_initPureMem p 30 h30 hmax)
  rcases mk_step_reg (by decide) (step_ADDI s1 .x6 .x0 3#12 (by rw [hcd1, hp1]; exact hc_{dp + 1})) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 2}) :=
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 {dp + 1} (by decide)))
  have hcd2 : s2.code = loadWords CODE_BASE checkerWords := hcd2'.trans hcd1
  have hrun2 : stepN (st + 2) s0 = some s2 :=
    stepN_trans hrun (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero])
  have hcost2 : s2.cost.le (CostVec.zero + {{ alu := alu + 1, mem := mem + 1, branch := br, mulDiv := md }}) := by
    rw [hco2, hco1, CostVec.add_assoc]; exact cost_le_step hcost
  have hx20_2 : s2.getReg .x20 = p.getD 30 0#64 := (reg_ne hr2 .x20 (by decide)).trans hx20_1
  have hx6_2 : s2.getReg .x6 = 3#64 := (reg_eq hr2).trans rfl
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
  have hs3r := step_BGEU s2 .x20 .x6 {4 * (rej - (dp + 2))}#13 (by rw [hcd2, hp2]; exact hc_{dp + 2})
    (by decide) (fun _ => by rw [hp2]; rfl)
  have ht3 : s2.pc + BitVec.signExtend 64 {4 * (rej - (dp + 2))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp2]; rfl
  have hf3 : s2.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 3}) := by rw [hp2]; rfl
  rw [ht3, hf3, hx20_2, hx6_2] at hs3r
  by_cases htie3 : (p.getD 30 0#64).toNat < 3
  · have hc3 : (!BitVec.ult (p.getD 30 0#64) 3#64) = false := by
      unfold BitVec.ult; rw [decide_eq_true (by change (p.getD 30 0#64).toNat < 3; exact htie3)]; rfl
    rw [hc3, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3, hcd3', hm3', hco3, hr3⟩
    have hcd3 : s3.code = loadWords CODE_BASE checkerWords := hcd3'.trans hcd2
    have hm3 : s3.mem = initMemWords IN_BASE p := hm3'.trans (hm2'.trans (hm1'.trans hmem))
    have hx10_3 : s3.getReg .x10 = IN_BASE :=
      (hr3 .x10).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10))
    have hx11_3 : s3.getReg .x11 = BitVec.ofNat 64 p.length :=
      (hr3 .x11).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11))
    have hx28_3 : s3.getReg .x28 = s.getReg .x28 :=
      (hr3 .x28).trans ((reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide)))
    rcases tie_of_lt3 (p.getD 30 0#64) htie3 with ⟨tie, htie_eq⟩
    rcases mk_step_reg (by decide) (step_LD s3 .x21 .x10 192#12 (by rw [hcd3, hp3]; exact hc_{dp + 3})
      (by rw [hx10_3, sext12_small 192 (by decide)]; exact inBase_valid_dword 24 (by decide))) with
      ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
    have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 4}) :=
      hp4'.trans ((congrArg (· + 4#64) hp3).trans (code_pc_add4 {dp + 3} (by decide)))
    have hcd4 : s4.code = loadWords CODE_BASE checkerWords := hcd4'.trans hcd3
    have hx21_4 : s4.getReg .x21 = p.getD 24 0#64 :=
      (reg_eq hr4).trans (by rw [hm3, hx10_3, sext12_small 192 (by decide), getD_eq h24]; exact readDword_initPureMem p 24 h24 hmax)
    rcases mk_step_reg (by decide) (step_LD s4 .x22 .x10 224#12 (by rw [hcd4, hp4]; exact hc_{dp + 4})
      (by rw [reg_ne hr4 .x10 (by decide), hx10_3, sext12_small 224 (by decide)]; exact inBase_valid_dword 28 (by decide))) with
      ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩
    have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 5}) :=
      hp5'.trans ((congrArg (· + 4#64) hp4).trans (code_pc_add4 {dp + 4} (by decide)))
    have hcd5 : s5.code = loadWords CODE_BASE checkerWords := hcd5'.trans hcd4
    have hx22_5 : s5.getReg .x22 = p.getD 28 0#64 :=
      (reg_eq hr5).trans (by rw [hm4', hm3, reg_ne hr4 .x10 (by decide), hx10_3, sext12_small 224 (by decide), getD_eq h28]; exact readDword_initPureMem p 28 h28 hmax)
    rcases mk_step_reg (by decide) (step_ADDI s5 .x6 .x0 4#12 (by rw [hcd5, hp5]; exact hc_{dp + 5})) with
      ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩
    have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 6}) :=
      hp6'.trans ((congrArg (· + 4#64) hp5).trans (code_pc_add4 {dp + 5} (by decide)))
    have hcd6 : s6.code = loadWords CODE_BASE checkerWords := hcd6'.trans hcd5
    have hrun6 : stepN ((st + 2) + 4) s0 = some s6 :=
      stepN_trans hrun2 (by rw [stepN_cons 3 s2 s3 hs3, stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero])
    have hcost6 : s6.cost.le (CostVec.zero + {{ alu := alu + 2, mem := mem + 3, branch := br + 1, mulDiv := md }}) := by
      rw [hco6, hco5, hco4, hco3]; simp only [CostVec.add_assoc]; exact cost_le_step hcost2
    have hx21_6 : s6.getReg .x21 = p.getD 24 0#64 := (reg_ne hr6 .x21 (by decide)).trans ((reg_ne hr5 .x21 (by decide)).trans hx21_4)
    have hx22_6 : s6.getReg .x22 = p.getD 28 0#64 := (reg_ne hr6 .x22 (by decide)).trans hx22_5
    have hx20_6 : s6.getReg .x20 = tieWire tie :=
      (reg_ne hr6 .x20 (by decide)).trans ((reg_ne hr5 .x20 (by decide)).trans ((reg_ne hr4 .x20 (by decide)).trans ((hr3 .x20).trans (hx20_2.trans htie_eq))))
    have hx1_6 : s6.getReg .x1 = HALT_ADDR :=
      (reg_ne hr6 .x1 (by decide)).trans ((reg_ne hr5 .x1 (by decide)).trans ((reg_ne hr4 .x1 (by decide)).trans ((hr3 .x1).trans hx1_2)))
    have hx10_6 : s6.getReg .x10 = IN_BASE :=
      (reg_ne hr6 .x10 (by decide)).trans ((reg_ne hr5 .x10 (by decide)).trans ((reg_ne hr4 .x10 (by decide)).trans hx10_3))
    have hx11_6 : s6.getReg .x11 = BitVec.ofNat 64 p.length :=
      (reg_ne hr6 .x11 (by decide)).trans ((reg_ne hr5 .x11 (by decide)).trans ((reg_ne hr4 .x11 (by decide)).trans hx11_3))
    have hx28_6 : s6.getReg .x28 = s.getReg .x28 :=
      (reg_ne hr6 .x28 (by decide)).trans ((reg_ne hr5 .x28 (by decide)).trans ((reg_ne hr4 .x28 (by decide)).trans hx28_3))
    have hm6 : s6.mem = initMemWords IN_BASE p := hm6'.trans (hm5'.trans (hm4'.trans hm3))
    have hs7r := step_BNE s6 .x21 .x6 {4 * (tm - (dp + 6))}#13 (by rw [hcd6, hp6]; exact hc_{dp + 6})
      (by decide) (fun _ => by rw [hp6]; rfl)
    have ht7 : s6.pc + BitVec.signExtend 64 {4 * (tm - (dp + 6))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {tm}) := by rw [hp6]; rfl
    have hf7 : s6.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 7}) := by rw [hp6]; rfl
    have hx6_6 : s6.getReg .x6 = 4#64 := (reg_eq hr6).trans rfl
    rw [ht7, hf7, hx21_6, hx6_6] at hs7r
    by_cases h24eq : p.getD 24 0#64 = 4#64
    · have hc7 : (p.getD 24 0#64 != 4#64) = false := by rw [h24eq]; rfl
      rw [hc7, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs7r
      rcases mk_step_pc hs7r with ⟨s7, hs7, hp7, hcd7', hm7', hco7, hr7⟩
      have hcd7 : s7.code = loadWords CODE_BASE checkerWords := hcd7'.trans hcd6
      rcases mk_step_reg (by decide) (step_XORI s7 .x5 .x22 7#12 (by rw [hcd7, hp7]; exact hc_{dp + 7})) with
        ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩
      have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 8}) :=
        hp8'.trans ((congrArg (· + 4#64) hp7).trans (code_pc_add4 {dp + 7} (by decide)))
      have hcd8 : s8.code = loadWords CODE_BASE checkerWords := hcd8'.trans hcd7
      rcases mk_step_reg (by decide) (step_OR s8 .x28 .x28 .x5 (by rw [hcd8, hp8]; exact hc_{dp + 8})) with
        ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩
      have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 9}) :=
        hp9'.trans ((congrArg (· + 4#64) hp8).trans (code_pc_add4 {dp + 8} (by decide)))
      have hcd9 : s9.code = loadWords CODE_BASE checkerWords := hcd9'.trans hcd8
      rcases mk_step_reg (by decide) (step_ADDI s9 .x6 .x0 2#12 (by rw [hcd9, hp9]; exact hc_{dp + 9})) with
        ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 10}) :=
        hp10'.trans ((congrArg (· + 4#64) hp9).trans (code_pc_add4 {dp + 9} (by decide)))
      have hcd10 : s10.code = loadWords CODE_BASE checkerWords := hcd10'.trans hcd9
      have hrun10 : stepN (((st + 2) + 4) + 4) s0 = some s10 :=
        stepN_trans hrun6 (by rw [stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])
      have hcost10 : s10.cost.le (CostVec.zero + {{ alu := alu + 5, mem := mem + 3, branch := br + 2, mulDiv := md }}) := by
        rw [hco10, hco9, hco8, hco7]; simp only [CostVec.add_assoc]; exact cost_le_step hcost6
      have hacc10 : s10.getReg .x28 = 0#64 ↔ P ∧ p.getD 28 0#64 = 7#64 := by
        rw [reg_ne hr10 .x28 (by decide), reg_eq hr9, reg_ne hr8 .x28 (by decide), hr7 .x28, hx28_6,
            reg_eq hr8, hr7 .x22, hx22_6, sext12_small 7 (by decide), or_eq_zero_iff, xor_eq_zero_iff, hacc]
      have hx20_10 : s10.getReg .x20 = tieWire tie :=
        (reg_ne hr10 .x20 (by decide)).trans ((reg_ne hr9 .x20 (by decide)).trans ((reg_ne hr8 .x20 (by decide)).trans ((hr7 .x20).trans hx20_6)))
      have hx1_10 : s10.getReg .x1 = HALT_ADDR :=
        (reg_ne hr10 .x1 (by decide)).trans ((reg_ne hr9 .x1 (by decide)).trans ((reg_ne hr8 .x1 (by decide)).trans ((hr7 .x1).trans hx1_6)))
      have hx10_10 : s10.getReg .x10 = IN_BASE :=
        (reg_ne hr10 .x10 (by decide)).trans ((reg_ne hr9 .x10 (by decide)).trans ((reg_ne hr8 .x10 (by decide)).trans ((hr7 .x10).trans hx10_6)))
      have hx11_10 : s10.getReg .x11 = BitVec.ofNat 64 p.length :=
        (reg_ne hr10 .x11 (by decide)).trans ((reg_ne hr9 .x11 (by decide)).trans ((reg_ne hr8 .x11 (by decide)).trans ((hr7 .x11).trans hx11_6)))
      have hm10 : s10.mem = initMemWords IN_BASE p := hm10'.trans (hm9'.trans (hm8'.trans (hm7'.trans hm6)))
      have hs11r := step_BEQ s10 .x20 .x6 {4 * (ml - (dp + 10))}#13 (by rw [hcd10, hp10]; exact hc_{dp + 10})
        (by decide) (fun _ => by rw [hp10]; rfl)
      have ht11 : s10.pc + BitVec.signExtend 64 {4 * (ml - (dp + 10))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {ml}) := by rw [hp10]; rfl
      have hf11 : s10.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 11}) := by rw [hp10]; rfl
      have hx6_10 : s10.getReg .x6 = 2#64 := (reg_eq hr10).trans rfl
      rw [ht11, hf11, hx20_10, hx6_10] at hs11r
      have hdir_iff : ∀ isL : Bool, isL = (tie == .largest) →
          (((P ∧ p.getD 28 0#64 = 7#64) ∧ p.getD 60 0#64 = extPack3 false isL) ↔ P ∧ DirTieP3OK p) := by
        intro isL hisL; subst hisL
        constructor
        · rintro ⟨⟨hP, h28eq⟩, h60eq⟩
          exact ⟨hP, false, tie, htie_eq, h24eq, h28eq, h60eq⟩
        · rintro ⟨hP, isM, t', ht', h24', h28', h60'⟩
          have hisM : isM = false := by
            cases isM with
            | false => rfl
            | true => rw [h24eq] at h24'; exact absurd h24' (by decide)
          subst hisM
          have htEq : t' = tie := by
            have h := ht'.symm.trans htie_eq
            cases t' <;> cases tie <;> first | rfl | exact absurd h (by decide)
          subst htEq
          exact ⟨⟨hP, h28'⟩, h60'⟩
      cases tie with
      | largest =>
        rw [show (tieWire .largest == 2#64) = true from rfl, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs11r
        rcases mk_step_pc hs11r with ⟨s11, hs11, hp11, hcd11', hm11', hco11, hr11⟩
        have hcd11 : s11.code = loadWords CODE_BASE checkerWords := hcd11'.trans hcd10
        rcases mk_step_reg (by decide) (step_LUI s11 .x23 {w7_ml_u20}#20 (by rw [hcd11, hp11]; exact hc_{ml})) with
          ⟨s12, hs12, hp12', hcd12', hm12', hco12, hr12⟩
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ml + 1}) :=
          hp12'.trans ((congrArg (· + 4#64) hp11).trans (code_pc_add4 {ml} (by decide)))
        have hcd12 : s12.code = loadWords CODE_BASE checkerWords := hcd12'.trans hcd11
        rcases mk_step_reg (by decide) (step_ADDI s12 .x23 .x23 {w7_ml_l12}#12 (by rw [hcd12, hp12]; exact hc_{ml + 1})) with
          ⟨s13, hs13, hp13', hcd13', hm13', hco13, hr13⟩
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ml + 2}) :=
          hp13'.trans ((congrArg (· + 4#64) hp12).trans (code_pc_add4 {ml + 1} (by decide)))
        have hcd13 : s13.code = loadWords CODE_BASE checkerWords := hcd13'.trans hcd12
        have hs14r := step_JAL s13 .x0 {4 * (p3 - (ml + 2))}#21 (by rw [hcd13, hp13]; exact hc_{ml + 2})
          (by decide) (by rw [hp13]; rfl)
        rw [MachineState.setReg_x0] at hs14r
        rcases mk_step_pc hs14r with ⟨s14, hs14, hp14', hcd14', hm14', hco14, hr14⟩
        have hp3_res := exec_check_p3 (P := P ∧ p.getD 28 0#64 = 7#64)
          (alu := alu + 7) (mem := mem + 3) (br := br + 4) (md := md)
          (isMax := false) (isLargest := true)
          (stepN_trans hrun10 (by rw [stepN_cons 3 s10 s11 hs11, stepN_cons 2 s11 s12 hs12, stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero]))
          (by rw [hp14', hp13]; rfl) (hcd14'.trans hcd13) (hm14'.trans (hm13'.trans (hm12'.trans (hm11'.trans hm10))))
          ((hr14 .x1).trans ((reg_ne hr13 .x1 (by decide)).trans ((reg_ne hr12 .x1 (by decide)).trans ((hr11 .x1).trans hx1_10))))
          ((hr14 .x10).trans ((reg_ne hr13 .x10 (by decide)).trans ((reg_ne hr12 .x10 (by decide)).trans ((hr11 .x10).trans hx10_10))))
          ((hr14 .x11).trans ((reg_ne hr13 .x11 (by decide)).trans ((reg_ne hr12 .x11 (by decide)).trans ((hr11 .x11).trans hx11_10))))
          ((hr14 .x23).trans ((reg_eq hr13).trans (by rw [reg_eq hr12]; rfl)))
          (by rw [hco14, hco13, hco12, hco11]; simp only [CostVec.add_assoc]; exact cost_le_step hcost10)
          (by rw [hr14 .x28, reg_ne hr13 .x28 (by decide), reg_ne hr12 .x28 (by decide), hr11 .x28]; exact hacc10)
          h65 hmax
        exact Or.inr (acc_weaken_cost (acc_map hp3_res (hdir_iff true rfl)) (by omega) (by omega) (by omega) (by omega))
      | any | smallest =>
        rw [show (tieWire _ == 2#64) = false from rfl, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs11r
        rcases mk_step_pc hs11r with ⟨s11, hs11, hp11, hcd11', hm11', hco11, hr11⟩
        have hcd11 : s11.code = loadWords CODE_BASE checkerWords := hcd11'.trans hcd10
        rcases mk_step_reg (by decide) (step_LUI s11 .x23 {w7_ms_u20}#20 (by rw [hcd11, hp11]; exact hc_{dp + 11})) with
          ⟨s12, hs12, hp12', hcd12', hm12', hco12, hr12⟩
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 12}) :=
          hp12'.trans ((congrArg (· + 4#64) hp11).trans (code_pc_add4 {dp + 11} (by decide)))
        have hcd12 : s12.code = loadWords CODE_BASE checkerWords := hcd12'.trans hcd11
        rcases mk_step_reg (by decide) (step_ADDI s12 .x23 .x23 {w7_ms_l12}#12 (by rw [hcd12, hp12]; exact hc_{dp + 12})) with
          ⟨s13, hs13, hp13', hcd13', hm13', hco13, hr13⟩
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {dp + 13}) :=
          hp13'.trans ((congrArg (· + 4#64) hp12).trans (code_pc_add4 {dp + 12} (by decide)))
        have hcd13 : s13.code = loadWords CODE_BASE checkerWords := hcd13'.trans hcd12
        have hs14r := step_JAL s13 .x0 {4 * (p3 - (dp + 13))}#21 (by rw [hcd13, hp13]; exact hc_{dp + 13})
          (by decide) (by rw [hp13]; rfl)
        rw [MachineState.setReg_x0] at hs14r
        rcases mk_step_pc hs14r with ⟨s14, hs14, hp14', hcd14', hm14', hco14, hr14⟩
        have hp3_res := exec_check_p3 (P := P ∧ p.getD 28 0#64 = 7#64)
          (alu := alu + 7) (mem := mem + 3) (br := br + 4) (md := md)
          (isMax := false) (isLargest := false)
          (stepN_trans hrun10 (by rw [stepN_cons 3 s10 s11 hs11, stepN_cons 2 s11 s12 hs12, stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero]))
          (by rw [hp14', hp13]; rfl) (hcd14'.trans hcd13) (hm14'.trans (hm13'.trans (hm12'.trans (hm11'.trans hm10))))
          ((hr14 .x1).trans ((reg_ne hr13 .x1 (by decide)).trans ((reg_ne hr12 .x1 (by decide)).trans ((hr11 .x1).trans hx1_10))))
          ((hr14 .x10).trans ((reg_ne hr13 .x10 (by decide)).trans ((reg_ne hr12 .x10 (by decide)).trans ((hr11 .x10).trans hx10_10))))
          ((hr14 .x11).trans ((reg_ne hr13 .x11 (by decide)).trans ((reg_ne hr12 .x11 (by decide)).trans ((hr11 .x11).trans hx11_10))))
          ((hr14 .x23).trans ((reg_eq hr13).trans (by rw [reg_eq hr12]; rfl)))
          (by rw [hco14, hco13, hco12, hco11]; simp only [CostVec.add_assoc]; exact cost_le_step hcost10)
          (by rw [hr14 .x28, reg_ne hr13 .x28 (by decide), reg_ne hr12 .x28 (by decide), hr11 .x28]; exact hacc10)
          h65 hmax
        exact Or.inr (acc_weaken_cost (acc_map hp3_res (hdir_iff false rfl)) (by omega) (by omega) (by omega) (by omega))
    · have hc7 : (p.getD 24 0#64 != 4#64) = true := by rw [bne_iff_ne]; exact h24eq
      rw [hc7, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs7r
      rcases mk_step_pc hs7r with ⟨s7, hs7, hp7, hcd7', hm7', hco7, hr7⟩
      have hcd7 : s7.code = loadWords CODE_BASE checkerWords := hcd7'.trans hcd6
      rcases mk_step_reg (by decide) (step_XORI s7 .x5 .x21 7#12 (by rw [hcd7, hp7]; exact hc_{tm})) with
        ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩
      have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 1}) :=
        hp8'.trans ((congrArg (· + 4#64) hp7).trans (code_pc_add4 {tm} (by decide)))
      have hcd8 : s8.code = loadWords CODE_BASE checkerWords := hcd8'.trans hcd7
      rcases mk_step_reg (by decide) (step_OR s8 .x28 .x28 .x5 (by rw [hcd8, hp8]; exact hc_{tm + 1})) with
        ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩
      have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 2}) :=
        hp9'.trans ((congrArg (· + 4#64) hp8).trans (code_pc_add4 {tm + 1} (by decide)))
      have hcd9 : s9.code = loadWords CODE_BASE checkerWords := hcd9'.trans hcd8
      rcases mk_step_reg (by decide) (step_XORI s9 .x5 .x22 4#12 (by rw [hcd9, hp9]; exact hc_{tm + 2})) with
        ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 3}) :=
        hp10'.trans ((congrArg (· + 4#64) hp9).trans (code_pc_add4 {tm + 2} (by decide)))
      have hcd10 : s10.code = loadWords CODE_BASE checkerWords := hcd10'.trans hcd9
      rcases mk_step_reg (by decide) (step_OR s10 .x28 .x28 .x5 (by rw [hcd10, hp10]; exact hc_{tm + 3})) with
        ⟨s11, hs11, hp11', hcd11', hm11', hco11, hr11⟩
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 4}) :=
        hp11'.trans ((congrArg (· + 4#64) hp10).trans (code_pc_add4 {tm + 3} (by decide)))
      have hcd11 : s11.code = loadWords CODE_BASE checkerWords := hcd11'.trans hcd10
      rcases mk_step_reg (by decide) (step_ADDI s11 .x6 .x0 2#12 (by rw [hcd11, hp11]; exact hc_{tm + 4})) with
        ⟨s12, hs12, hp12', hcd12', hm12', hco12, hr12⟩
      have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 5}) :=
        hp12'.trans ((congrArg (· + 4#64) hp11).trans (code_pc_add4 {tm + 4} (by decide)))
      have hcd12 : s12.code = loadWords CODE_BASE checkerWords := hcd12'.trans hcd11
      have hrun12 : stepN (((st + 2) + 4) + 6) s0 = some s12 :=
        stepN_trans hrun6 (by
          rw [stepN_cons 5 s6 s7 hs7, stepN_cons 4 s7 s8 hs8, stepN_cons 3 s8 s9 hs9,
              stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])
      have hcost12 : s12.cost.le (CostVec.zero + {{ alu := alu + 7, mem := mem + 3, branch := br + 2, mulDiv := md }}) := by
        rw [hco12, hco11, hco10, hco9, hco8, hco7]; simp only [CostVec.add_assoc]; exact cost_le_step hcost6
      have hacc9 : s9.getReg .x28 = 0#64 ↔ P ∧ p.getD 24 0#64 = 7#64 := by
        rw [reg_eq hr9, reg_ne hr8 .x28 (by decide), hr7 .x28, hx28_6,
            reg_eq hr8, hr7 .x21, hx21_6, sext12_small 7 (by decide), or_eq_zero_iff, xor_eq_zero_iff, hacc]
      have hacc12 : s12.getReg .x28 = 0#64 ↔ (P ∧ p.getD 24 0#64 = 7#64) ∧ p.getD 28 0#64 = 4#64 := by
        rw [reg_ne hr12 .x28 (by decide), reg_eq hr11, reg_ne hr10 .x28 (by decide),
            reg_eq hr10, reg_ne hr9 .x22 (by decide), reg_ne hr8 .x22 (by decide), hr7 .x22, hx22_6,
            sext12_small 4 (by decide), or_eq_zero_iff, xor_eq_zero_iff, hacc9]
      have hx20_12 : s12.getReg .x20 = tieWire tie :=
        (reg_ne hr12 .x20 (by decide)).trans ((reg_ne hr11 .x20 (by decide)).trans ((reg_ne hr10 .x20 (by decide)).trans
          ((reg_ne hr9 .x20 (by decide)).trans ((reg_ne hr8 .x20 (by decide)).trans ((hr7 .x20).trans hx20_6)))))
      have hx1_12 : s12.getReg .x1 = HALT_ADDR :=
        (reg_ne hr12 .x1 (by decide)).trans ((reg_ne hr11 .x1 (by decide)).trans ((reg_ne hr10 .x1 (by decide)).trans
          ((reg_ne hr9 .x1 (by decide)).trans ((reg_ne hr8 .x1 (by decide)).trans ((hr7 .x1).trans hx1_6)))))
      have hx10_12 : s12.getReg .x10 = IN_BASE :=
        (reg_ne hr12 .x10 (by decide)).trans ((reg_ne hr11 .x10 (by decide)).trans ((reg_ne hr10 .x10 (by decide)).trans
          ((reg_ne hr9 .x10 (by decide)).trans ((reg_ne hr8 .x10 (by decide)).trans ((hr7 .x10).trans hx10_6)))))
      have hx11_12 : s12.getReg .x11 = BitVec.ofNat 64 p.length :=
        (reg_ne hr12 .x11 (by decide)).trans ((reg_ne hr11 .x11 (by decide)).trans ((reg_ne hr10 .x11 (by decide)).trans
          ((reg_ne hr9 .x11 (by decide)).trans ((reg_ne hr8 .x11 (by decide)).trans ((hr7 .x11).trans hx11_6)))))
      have hm12 : s12.mem = initMemWords IN_BASE p := hm12'.trans (hm11'.trans (hm10'.trans (hm9'.trans (hm8'.trans (hm7'.trans hm6)))))
      have hs13r := step_BEQ s12 .x20 .x6 {4 * (xl - (tm + 5))}#13 (by rw [hcd12, hp12]; exact hc_{tm + 5})
        (by decide) (fun _ => by rw [hp12]; rfl)
      have ht13 : s12.pc + BitVec.signExtend 64 {4 * (xl - (tm + 5))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {xl}) := by rw [hp12]; rfl
      have hf13 : s12.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 6}) := by rw [hp12]; rfl
      have hx6_12 : s12.getReg .x6 = 2#64 := (reg_eq hr12).trans rfl
      rw [ht13, hf13, hx20_12, hx6_12] at hs13r
      have hdir_iff : ∀ isL : Bool, isL = (tie == .largest) →
          ((((P ∧ p.getD 24 0#64 = 7#64) ∧ p.getD 28 0#64 = 4#64) ∧ p.getD 60 0#64 = extPack3 true isL) ↔ P ∧ DirTieP3OK p) := by
        intro isL hisL; subst hisL
        constructor
        · rintro ⟨⟨⟨hP, h24'⟩, h28'⟩, h60'⟩
          exact ⟨hP, true, tie, htie_eq, h24', h28', h60'⟩
        · rintro ⟨hP, isM, t', ht', h24', h28', h60'⟩
          have hisM : isM = true := by
            cases isM with
            | false => exact absurd h24' h24eq
            | true => rfl
          subst hisM
          have htEq : t' = tie := by
            have h := ht'.symm.trans htie_eq
            cases t' <;> cases tie <;> first | rfl | exact absurd h (by decide)
          subst htEq
          exact ⟨⟨⟨hP, h24'⟩, h28'⟩, h60'⟩
      cases tie with
      | largest =>
        rw [show (tieWire .largest == 2#64) = true from rfl, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs13r
        rcases mk_step_pc hs13r with ⟨s13, hs13, hp13, hcd13', hm13', hco13, hr13⟩
        have hcd13 : s13.code = loadWords CODE_BASE checkerWords := hcd13'.trans hcd12
        rcases mk_step_reg (by decide) (step_LUI s13 .x23 {w7_xl_u20}#20 (by rw [hcd13, hp13]; exact hc_{xl})) with
          ⟨s14, hs14, hp14', hcd14', hm14', hco14, hr14⟩
        have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {xl + 1}) :=
          hp14'.trans ((congrArg (· + 4#64) hp13).trans (code_pc_add4 {xl} (by decide)))
        have hcd14 : s14.code = loadWords CODE_BASE checkerWords := hcd14'.trans hcd13
        rcases mk_step_reg (by decide) (step_ADDI s14 .x23 .x23 {w7_xl_l12}#12 (by rw [hcd14, hp14]; exact hc_{xl + 1})) with
          ⟨s15, hs15, hp15', hcd15', hm15', hco15, hr15⟩
        have hp3_res := exec_check_p3 (P := (P ∧ p.getD 24 0#64 = 7#64) ∧ p.getD 28 0#64 = 4#64)
          (alu := alu + 9) (mem := mem + 3) (br := br + 3) (md := md)
          (isMax := true) (isLargest := true)
          (stepN_trans hrun12 (by rw [stepN_cons 2 s12 s13 hs13, stepN_cons 1 s13 s14 hs14, stepN_cons 0 s14 s15 hs15, stepN_zero]))
          (hp15'.trans ((congrArg (· + 4#64) hp14).trans (code_pc_add4 {xl + 1} (by decide))))
          (hcd15'.trans hcd14) (hm15'.trans (hm14'.trans (hm13'.trans hm12)))
          ((reg_ne hr15 .x1 (by decide)).trans ((reg_ne hr14 .x1 (by decide)).trans ((hr13 .x1).trans hx1_12)))
          ((reg_ne hr15 .x10 (by decide)).trans ((reg_ne hr14 .x10 (by decide)).trans ((hr13 .x10).trans hx10_12)))
          ((reg_ne hr15 .x11 (by decide)).trans ((reg_ne hr14 .x11 (by decide)).trans ((hr13 .x11).trans hx11_12)))
          ((reg_eq hr15).trans (by rw [reg_eq hr14]; rfl))
          (by rw [hco15, hco14, hco13]; simp only [CostVec.add_assoc]; exact cost_le_step hcost12)
          (by rw [reg_ne hr15 .x28 (by decide), reg_ne hr14 .x28 (by decide), hr13 .x28]; exact hacc12)
          h65 hmax
        exact Or.inr (acc_weaken_cost (acc_map hp3_res (hdir_iff true rfl)) (by omega) (by omega) (by omega) (by omega))
      | any | smallest =>
        rw [show (tieWire _ == 2#64) = false from rfl, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs13r
        rcases mk_step_pc hs13r with ⟨s13, hs13, hp13, hcd13', hm13', hco13, hr13⟩
        have hcd13 : s13.code = loadWords CODE_BASE checkerWords := hcd13'.trans hcd12
        rcases mk_step_reg (by decide) (step_LUI s13 .x23 {w7_xs_u20}#20 (by rw [hcd13, hp13]; exact hc_{tm + 6})) with
          ⟨s14, hs14, hp14', hcd14', hm14', hco14, hr14⟩
        have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 7}) :=
          hp14'.trans ((congrArg (· + 4#64) hp13).trans (code_pc_add4 {tm + 6} (by decide)))
        have hcd14 : s14.code = loadWords CODE_BASE checkerWords := hcd14'.trans hcd13
        rcases mk_step_reg (by decide) (step_ADDI s14 .x23 .x23 {w7_xs_l12}#12 (by rw [hcd14, hp14]; exact hc_{tm + 7})) with
          ⟨s15, hs15, hp15', hcd15', hm15', hco15, hr15⟩
        have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * {tm + 8}) :=
          hp15'.trans ((congrArg (· + 4#64) hp14).trans (code_pc_add4 {tm + 7} (by decide)))
        have hcd15 : s15.code = loadWords CODE_BASE checkerWords := hcd15'.trans hcd14
        have hs16r := step_JAL s15 .x0 {4 * (p3 - (tm + 8))}#21 (by rw [hcd15, hp15]; exact hc_{tm + 8})
          (by decide) (by rw [hp15]; rfl)
        rw [MachineState.setReg_x0] at hs16r
        rcases mk_step_pc hs16r with ⟨s16, hs16, hp16', hcd16', hm16', hco16, hr16⟩
        have hp3_res := exec_check_p3 (P := (P ∧ p.getD 24 0#64 = 7#64) ∧ p.getD 28 0#64 = 4#64)
          (alu := alu + 9) (mem := mem + 3) (br := br + 4) (md := md)
          (isMax := true) (isLargest := false)
          (stepN_trans hrun12 (by rw [stepN_cons 3 s12 s13 hs13, stepN_cons 2 s13 s14 hs14, stepN_cons 1 s14 s15 hs15, stepN_cons 0 s15 s16 hs16, stepN_zero]))
          (by rw [hp16', hp15]; rfl) (hcd16'.trans hcd15) (hm16'.trans (hm15'.trans (hm14'.trans (hm13'.trans hm12))))
          ((hr16 .x1).trans ((reg_ne hr15 .x1 (by decide)).trans ((reg_ne hr14 .x1 (by decide)).trans ((hr13 .x1).trans hx1_12))))
          ((hr16 .x10).trans ((reg_ne hr15 .x10 (by decide)).trans ((reg_ne hr14 .x10 (by decide)).trans ((hr13 .x10).trans hx10_12))))
          ((hr16 .x11).trans ((reg_ne hr15 .x11 (by decide)).trans ((reg_ne hr14 .x11 (by decide)).trans ((hr13 .x11).trans hx11_12))))
          ((hr16 .x23).trans ((reg_eq hr15).trans (by rw [reg_eq hr14]; rfl)))
          (by rw [hco16, hco15, hco14, hco13]; simp only [CostVec.add_assoc]; exact cost_le_step hcost12)
          (by rw [hr16 .x28, reg_ne hr15 .x28 (by decide), reg_ne hr14 .x28 (by decide), hr13 .x28]; exact hacc12)
          h65 hmax
        exact Or.inr (acc_weaken_cost (acc_map hp3_res (hdir_iff false rfl)) (by omega) (by omega) (by omega) (by omega))
  · have hc3 : (!BitVec.ult (p.getD 30 0#64) 3#64) = true := by
      unfold BitVec.ult; rw [decide_eq_false (by change ¬ (p.getD 30 0#64).toNat < 3; exact htie3)]; rfl
    rw [hc3, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3, hcd3', _, hco3, hr3⟩
    exact Or.inl (reject_from (alu := alu + 1) (mem := mem + 1) (br := br + 1) (md := md)
      (stepN_trans hrun2 (by rw [stepN_cons 0 s2 s3 hs3, stepN_zero]))
      hp3 (hcd3'.trans hcd2) ((hr3 .x1).trans hx1_2)
      (by rw [hco3]; exact cost_le_step hcost2) ha hm hb hd
      (fun hok => by
        rcases hok.2.2.2.2.2.1 with ⟨_, t, ht, _⟩
        have hlt := tieWire_toNat_lt3 t
        rw [← ht] at hlt
        exact htie3 hlt))
"""


def emit_piece_b3(marks: Dict[str, int]) -> str:
    rej = marks["reject"]
    bg = marks["budget"]
    cb1 = marks["cb1"]
    return f"""
private theorem exec_budget {{p : List Word}} {{P : Prop}} {{alu mem br md : Nat}}
    (h : AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {bg} P alu mem br md)
    (h65 : 65 ≤ p.length) (hmax : p.length ≤ MAX_ARRAY_LEN)
    (ha : alu + 4 ≤ {MAX_ALU}) (hm : mem + 3 ≤ {MAX_MEM}) (hb : br + 5 ≤ {MAX_BR}) (hd : md + 1 ≤ {MAX_MD}) :
    K1Result p ∨ (BudgetOK p ∧
      AccAt p (initPureState checkerWords {{ arrays := [p], scalars := [] }}) {cb1} P (alu + 3) (mem + 3) (br + 4) (md + 1)) := by
  let s0 := initPureState checkerWords {{ arrays := [p], scalars := [] }}
  rcases h with ⟨st, s, hrun, hpc, hcd, hmem, hx1, hx10, hx11, hcost, hacc⟩
  have h31 : 31 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  have h32 : 32 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  have h35 : 35 < p.length := Nat.lt_of_lt_of_le (by decide) h65
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 248#12 (by rw [hcd, hpc]; exact hc_{bg})
    (by rw [hx10, sext12_small 248 (by decide)]; exact inBase_valid_dword 31 (by decide))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 1}) :=
    hp1'.trans ((congrArg (· + 4#64) hpc).trans (code_pc_add4 {bg} (by decide)))
  have hcd1 : s1.code = loadWords CODE_BASE checkerWords := hcd1'.trans hcd
  have hx5_1 : s1.getReg .x5 = p.getD 31 0#64 :=
    (reg_eq hr1).trans (by rw [hmem, hx10, sext12_small 248 (by decide), getD_eq h31]; exact readDword_initPureMem p 31 h31 hmax)
  rcases mk_step_reg (by decide) (step_LD s1 .x6 .x10 256#12 (by rw [hcd1, hp1]; exact hc_{bg + 1})
    (by rw [reg_ne hr1 .x10 (by decide), hx10, sext12_small 256 (by decide)]; exact inBase_valid_dword 32 (by decide))) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 2}) :=
    hp2'.trans ((congrArg (· + 4#64) hp1).trans (code_pc_add4 {bg + 1} (by decide)))
  have hcd2 : s2.code = loadWords CODE_BASE checkerWords := hcd2'.trans hcd1
  have hrun2 : stepN (st + 2) s0 = some s2 :=
    stepN_trans hrun (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero])
  have hcost2 : s2.cost.le (CostVec.zero + {{ alu := alu, mem := mem + 2, branch := br, mulDiv := md }}) := by
    rw [hco2, hco1, CostVec.add_assoc]; exact cost_le_step hcost
  have hx5_2 : s2.getReg .x5 = p.getD 31 0#64 := (reg_ne hr2 .x5 (by decide)).trans hx5_1
  have hx6_2 : s2.getReg .x6 = p.getD 32 0#64 :=
    (reg_eq hr2).trans (by rw [hm1', hmem, reg_ne hr1 .x10 (by decide), hx10, sext12_small 256 (by decide), getD_eq h32]; exact readDword_initPureMem p 32 h32 hmax)
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
  have hs3r := step_BEQ s2 .x6 .x0 {4 * (rej - (bg + 2))}#13 (by rw [hcd2, hp2]; exact hc_{bg + 2})
    (by decide) (fun _ => by rw [hp2]; rfl)
  have ht3 : s2.pc + BitVec.signExtend 64 {4 * (rej - (bg + 2))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp2]; rfl
  have hf3 : s2.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 3}) := by rw [hp2]; rfl
  rw [ht3, hf3, hx6_2] at hs3r
  by_cases hden0 : p.getD 32 0#64 = 0#64
  · have hc3 : (p.getD 32 0#64 == s2.getReg .x0) = true := by rw [hden0]; rfl
    rw [hc3, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3, hcd3', _, hco3, hr3⟩
    exact Or.inl (reject_from (alu := alu) (mem := mem + 2) (br := br + 1) (md := md)
      (stepN_trans hrun2 (by rw [stepN_cons 0 s2 s3 hs3, stepN_zero]))
      hp3 (hcd3'.trans hcd2) ((hr3 .x1).trans hx1_2)
      (by rw [hco3]; exact cost_le_step hcost2) (by omega) (by omega) (by omega) (by omega)
      (fun hok => by have h1 := hok.2.2.2.2.2.2.1.1; rw [hden0] at h1; exact absurd h1 (by decide)))
  · have hden1 : 1 ≤ (p.getD 32 0#64).toNat := by
      have hne : (p.getD 32 0#64).toNat ≠ 0 := fun hz => hden0 (BitVec.eq_of_toNat_eq hz)
      omega
    have hc3 : (p.getD 32 0#64 == s2.getReg .x0) = false := by
      have h0 : s2.getReg .x0 = 0#64 := rfl; rw [h0, beq_eq_false_iff_ne]; exact hden0
    rw [hc3, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs3r
    rcases mk_step_pc hs3r with ⟨s3, hs3, hp3, hcd3', hm3', hco3, hr3⟩
    have hcd3 : s3.code = loadWords CODE_BASE checkerWords := hcd3'.trans hcd2
    rcases mk_step_reg (by decide) (step_LUI s3 .x7 16#20 (by rw [hcd3, hp3]; exact hc_{bg + 3})) with
      ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
    have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 4}) :=
      hp4'.trans ((congrArg (· + 4#64) hp3).trans (code_pc_add4 {bg + 3} (by decide)))
    have hcd4 : s4.code = loadWords CODE_BASE checkerWords := hcd4'.trans hcd3
    have hrun4 : stepN ((st + 2) + 2) s0 = some s4 :=
      stepN_trans hrun2 (by rw [stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero])
    have hcost4 : s4.cost.le (CostVec.zero + {{ alu := alu + 1, mem := mem + 2, branch := br + 1, mulDiv := md }}) := by
      rw [hco4, hco3, CostVec.add_assoc]; exact cost_le_step hcost2
    have hx6_4 : s4.getReg .x6 = p.getD 32 0#64 := (reg_ne hr4 .x6 (by decide)).trans ((hr3 .x6).trans hx6_2)
    have hx7_4 : s4.getReg .x7 = 65536#64 := (reg_eq hr4).trans rfl
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := (reg_ne hr4 .x1 (by decide)).trans ((hr3 .x1).trans hx1_2)
    have hs5r := step_BGEU s4 .x6 .x7 {4 * (rej - (bg + 4))}#13 (by rw [hcd4, hp4]; exact hc_{bg + 4})
      (by decide) (fun _ => by rw [hp4]; rfl)
    have ht5 : s4.pc + BitVec.signExtend 64 {4 * (rej - (bg + 4))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp4]; rfl
    have hf5 : s4.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 5}) := by rw [hp4]; rfl
    rw [ht5, hf5, hx6_4, hx7_4] at hs5r
    by_cases hden65k : (p.getD 32 0#64).toNat < 65536
    · have hc5 : (!BitVec.ult (p.getD 32 0#64) 65536#64) = false := by
        unfold BitVec.ult; rw [decide_eq_true (by change (p.getD 32 0#64).toNat < 65536; exact hden65k)]; rfl
      rw [hc5, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs5r
      rcases mk_step_pc hs5r with ⟨s5, hs5, hp5, hcd5', hm5', hco5, hr5⟩
      have hcd5 : s5.code = loadWords CODE_BASE checkerWords := hcd5'.trans hcd4
      rcases mk_step_reg (by decide) (step_ADDI s5 .x7 .x0 6#12 (by rw [hcd5, hp5]; exact hc_{bg + 5})) with
        ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩
      have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 6}) :=
        hp6'.trans ((congrArg (· + 4#64) hp5).trans (code_pc_add4 {bg + 5} (by decide)))
      have hcd6 : s6.code = loadWords CODE_BASE checkerWords := hcd6'.trans hcd5
      rcases mk_step_reg (by decide) (step_MUL s6 .x6 .x6 .x7 (by rw [hcd6, hp6]; exact hc_{bg + 6})) with
        ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩
      have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 7}) :=
        hp7'.trans ((congrArg (· + 4#64) hp6).trans (code_pc_add4 {bg + 6} (by decide)))
      have hcd7 : s7.code = loadWords CODE_BASE checkerWords := hcd7'.trans hcd6
      have hrun7 : stepN (((st + 2) + 2) + 3) s0 = some s7 :=
        stepN_trans hrun4 (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero])
      have hcost7 : s7.cost.le (CostVec.zero + {{ alu := alu + 2, mem := mem + 2, branch := br + 2, mulDiv := md + 1 }}) := by
        rw [hco7, hco6, hco5]; simp only [CostVec.add_assoc]; exact cost_le_step hcost4
      have hx7_6 : s6.getReg .x7 = 6#64 := (reg_eq hr6).trans rfl
      have hx6_7 : s7.getReg .x6 = p.getD 32 0#64 * 6#64 :=
        (reg_eq hr7).trans (by rw [reg_ne hr6 .x6 (by decide), hr5 .x6, hx6_4, hx7_6])
      have hmul_toNat : (p.getD 32 0#64 * 6#64).toNat = 6 * (p.getD 32 0#64).toNat := by
        rw [BitVec.toNat_mul, show (6#64 : Word).toNat = 6 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
      have hx5_7 : s7.getReg .x5 = p.getD 31 0#64 :=
        (reg_ne hr7 .x5 (by decide)).trans ((reg_ne hr6 .x5 (by decide)).trans ((hr5 .x5).trans ((reg_ne hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2))))
      have hx1_7 : s7.getReg .x1 = HALT_ADDR :=
        (reg_ne hr7 .x1 (by decide)).trans ((reg_ne hr6 .x1 (by decide)).trans ((hr5 .x1).trans hx1_4))
      have hs8r := step_BLTU s7 .x5 .x6 {4 * (rej - (bg + 7))}#13 (by rw [hcd7, hp7]; exact hc_{bg + 7})
        (by decide) (fun _ => by rw [hp7]; rfl)
      have ht8 : s7.pc + BitVec.signExtend 64 {4 * (rej - (bg + 7))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp7]; rfl
      have hf8 : s7.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 8}) := by rw [hp7]; rfl
      rw [ht8, hf8, hx5_7, hx6_7] at hs8r
      by_cases hlin : 6 * (p.getD 32 0#64).toNat ≤ (p.getD 31 0#64).toNat
      · have hc8 : BitVec.ult (p.getD 31 0#64) (p.getD 32 0#64 * 6#64) = false := by
          unfold BitVec.ult; rw [hmul_toNat]; exact decide_eq_false (by omega)
        rw [hc8, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs8r
        rcases mk_step_pc hs8r with ⟨s8, hs8, hp8, hcd8', hm8', hco8, hr8⟩
        have hcd8 : s8.code = loadWords CODE_BASE checkerWords := hcd8'.trans hcd7
        have hm8 : s8.mem = initMemWords IN_BASE p := hm8'.trans (hm7'.trans (hm6'.trans (hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hmem)))))))
        have hx10_8 : s8.getReg .x10 = IN_BASE :=
          (hr8 .x10).trans ((reg_ne hr7 .x10 (by decide)).trans ((reg_ne hr6 .x10 (by decide)).trans ((hr5 .x10).trans
            ((reg_ne hr4 .x10 (by decide)).trans ((hr3 .x10).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)))))))
        rcases mk_step_reg (by decide) (step_LD s8 .x5 .x10 280#12 (by rw [hcd8, hp8]; exact hc_{bg + 8})
          (by rw [hx10_8, sext12_small 280 (by decide)]; exact inBase_valid_dword 35 (by decide))) with
          ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩
        have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 9}) :=
          hp9'.trans ((congrArg (· + 4#64) hp8).trans (code_pc_add4 {bg + 8} (by decide)))
        have hcd9 : s9.code = loadWords CODE_BASE checkerWords := hcd9'.trans hcd8
        have hx5_9 : s9.getReg .x5 = p.getD 35 0#64 :=
          (reg_eq hr9).trans (by rw [hm8, hx10_8, sext12_small 280 (by decide), getD_eq h35]; exact readDword_initPureMem p 35 h35 hmax)
        rcases mk_step_reg (by decide) (step_ADDI s9 .x6 .x0 3#12 (by rw [hcd9, hp9]; exact hc_{bg + 9})) with
          ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩
        have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {bg + 10}) :=
          hp10'.trans ((congrArg (· + 4#64) hp9).trans (code_pc_add4 {bg + 9} (by decide)))
        have hcd10 : s10.code = loadWords CODE_BASE checkerWords := hcd10'.trans hcd9
        have hrun10 : stepN ((((st + 2) + 2) + 3) + 3) s0 = some s10 :=
          stepN_trans hrun7 (by rw [stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])
        have hcost10 : s10.cost.le (CostVec.zero + {{ alu := alu + 3, mem := mem + 3, branch := br + 3, mulDiv := md + 1 }}) := by
          rw [hco10, hco9, hco8]; simp only [CostVec.add_assoc]; exact cost_le_step hcost7
        have hx5_10 : s10.getReg .x5 = p.getD 35 0#64 := (reg_ne hr10 .x5 (by decide)).trans hx5_9
        have hx6_10 : s10.getReg .x6 = 3#64 := (reg_eq hr10).trans rfl
        have hx1_10 : s10.getReg .x1 = HALT_ADDR := (reg_ne hr10 .x1 (by decide)).trans ((reg_ne hr9 .x1 (by decide)).trans ((hr8 .x1).trans hx1_7))
        have hs11r := step_BLTU s10 .x5 .x6 {4 * (rej - (bg + 10))}#13 (by rw [hcd10, hp10]; exact hc_{bg + 10})
          (by decide) (fun _ => by rw [hp10]; rfl)
        have ht11 : s10.pc + BitVec.signExtend 64 {4 * (rej - (bg + 10))}#13 = CODE_BASE + BitVec.ofNat 64 (4 * {rej}) := by rw [hp10]; rfl
        have hf11 : s10.pc + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * {cb1}) := by rw [hp10]; rfl
        rw [ht11, hf11, hx5_10, hx6_10] at hs11r
        by_cases hconst : 3 ≤ (p.getD 35 0#64).toNat
        · have hc11 : BitVec.ult (p.getD 35 0#64) 3#64 = false := by
            unfold BitVec.ult; exact decide_eq_false (by change ¬ (p.getD 35 0#64).toNat < 3; omega)
          rw [hc11, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs11r
          rcases mk_step_pc hs11r with ⟨s11, hs11, hp11, hcd11', hm11', hco11, hr11⟩
          refine Or.inr ⟨⟨hden1, hden65k, hlin, hconst⟩, ((((st + 2) + 2) + 3) + 3) + 1, s11,
            stepN_trans hrun10 (by rw [stepN_cons 0 s10 s11 hs11, stepN_zero]),
            hp11, hcd11'.trans hcd10, hm11'.trans (hm10'.trans (hm9'.trans hm8)),
            (hr11 .x1).trans hx1_10,
            (hr11 .x10).trans ((reg_ne hr10 .x10 (by decide)).trans ((reg_ne hr9 .x10 (by decide)).trans hx10_8)),
            (hr11 .x11).trans ((reg_ne hr10 .x11 (by decide)).trans ((reg_ne hr9 .x11 (by decide)).trans ((hr8 .x11).trans ((reg_ne hr7 .x11 (by decide)).trans ((reg_ne hr6 .x11 (by decide)).trans ((hr5 .x11).trans ((reg_ne hr4 .x11 (by decide)).trans ((hr3 .x11).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)))))))))),
            by rw [hco11]; exact cost_le_step hcost10,
            ?_⟩
          have hx28_11 : s11.getReg .x28 = s.getReg .x28 :=
            (hr11 .x28).trans ((reg_ne hr10 .x28 (by decide)).trans ((reg_ne hr9 .x28 (by decide)).trans ((hr8 .x28).trans
              ((reg_ne hr7 .x28 (by decide)).trans ((reg_ne hr6 .x28 (by decide)).trans ((hr5 .x28).trans
                ((reg_ne hr4 .x28 (by decide)).trans ((hr3 .x28).trans ((reg_ne hr2 .x28 (by decide)).trans (reg_ne hr1 .x28 (by decide)))))))))))
          rw [hx28_11]; exact hacc
        · have hc11 : BitVec.ult (p.getD 35 0#64) 3#64 = true := by
            unfold BitVec.ult; exact decide_eq_true (by change (p.getD 35 0#64).toNat < 3; omega)
          rw [hc11, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs11r
          rcases mk_step_pc hs11r with ⟨s11, hs11, hp11, hcd11', _, hco11, hr11⟩
          exact Or.inl (reject_from (alu := alu + 3) (mem := mem + 3) (br := br + 4) (md := md + 1)
            (stepN_trans hrun10 (by rw [stepN_cons 0 s10 s11 hs11, stepN_zero]))
            hp11 (hcd11'.trans hcd10) ((hr11 .x1).trans hx1_10)
            (by rw [hco11]; exact cost_le_step hcost10) (by omega) (by omega) (by omega) (by omega)
            (fun hok => hconst hok.2.2.2.2.2.2.1.2.2.2))
      · have hc8 : BitVec.ult (p.getD 31 0#64) (p.getD 32 0#64 * 6#64) = true := by
          unfold BitVec.ult; rw [hmul_toNat]; exact decide_eq_true (by omega)
        rw [hc8, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs8r
        rcases mk_step_pc hs8r with ⟨s8, hs8, hp8, hcd8', _, hco8, hr8⟩
        exact Or.inl (reject_from (alu := alu + 2) (mem := mem + 2) (br := br + 3) (md := md + 1)
          (stepN_trans hrun7 (by rw [stepN_cons 0 s7 s8 hs8, stepN_zero]))
          hp8 (hcd8'.trans hcd7) ((hr8 .x1).trans hx1_7)
          (by rw [hco8]; exact cost_le_step hcost7) (by omega) (by omega) (by omega) (by omega)
          (fun hok => hlin hok.2.2.2.2.2.2.1.2.2.1))
    · have hc5 : (!BitVec.ult (p.getD 32 0#64) 65536#64) = true := by
        unfold BitVec.ult; rw [decide_eq_false (by change ¬ (p.getD 32 0#64).toNat < 65536; exact hden65k)]; rfl
      rw [hc5, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs5r
      rcases mk_step_pc hs5r with ⟨s5, hs5, hp5, hcd5', _, hco5, hr5⟩
      exact Or.inl (reject_from (alu := alu + 1) (mem := mem + 2) (br := br + 2) (md := md)
        (stepN_trans hrun4 (by rw [stepN_cons 0 s4 s5 hs5, stepN_zero]))
        hp5 (hcd5'.trans hcd4) ((hr5 .x1).trans hx1_4)
        (by rw [hco5]; exact cost_le_step hcost4) (by omega) (by omega) (by omega) (by omega)
        (fun hok => hden65k hok.2.2.2.2.2.2.1.2.1))

private theorem k1_exec (p : List Word) (hmax : p.length ≤ MAX_ARRAY_LEN) : K1Result p := by
  rcases exec_hdr p hmax with hrej | ⟨h65, hbounds, h0⟩
  · exact hrej
  have h1 := exec_spec1 h0 h65 hmax
  have h2 := exec_spec2 h1 h65 hmax
  rcases exec_dispatch h2 h65 hmax (by decide) (by decide) (by decide) (by decide) with hrej | h3
  · exact hrej
  rcases exec_budget h3 h65 hmax (by decide) (by decide) (by decide) (by decide) with hrej | ⟨hbud, h4⟩
  · exact hrej
  have h5 := exec_cb1 h4 h65 hmax
  have h6 := exec_cb2 h5 h65 hmax
  have h7 := exec_code1 h6 h65 hmax
  have h8 := exec_code2 h7 h65 hmax
  have h9 := acc_map h8 (Q := AcceptedPayload p)
    ⟨fun ⟨⟨⟨⟨⟨⟨⟨hf, hs1⟩, hs2⟩, hdt⟩, hc1⟩, hc2⟩, hcd1⟩, hcd2⟩ =>
       ⟨h65, hf, hbounds, hs1, hs2, hdt, hbud, hc1, hc2, hcd1, hcd2⟩,
     fun ⟨_, hf, _, hs1, hs2, hdt, _, hc1, hc2, hcd1, hcd2⟩ =>
       ⟨⟨⟨⟨⟨⟨⟨hf, hs1⟩, hs2⟩, hdt⟩, hc1⟩, hc2⟩, hcd1⟩, hcd2⟩⟩
  exact exec_finish h9 (by decide) (by decide) (by decide) (by decide)
"""


# ---------------------------------------------------------------------------
# Lean 4 Solution emitter — Piece C1: Wire decode, WithinBudget, NonVacuous
# ---------------------------------------------------------------------------

def emit_piece_c1() -> str:
    # Build the 65-step payload decomposition using drop_step (O(65), zero simp)
    decomp_lines = ["  have hd : p.drop 65 = p.drop 65 := rfl"]
    # Known word expressions for indices 0..64:
    word_exprs: Dict[int, str] = {
        0: "0#64", 1: "1#64", 2: "p.getD 2 0#64", 3: "p.getD 3 0#64", 4: "0#64",
        5: "1#64", 6: "0#64", 7: "0#64", 8: "2#64",
        9: "2#64", 10: "2#64", 11: "4#64", 12: "0#64", 13: "2#64", 14: "0#64",
        15: "8#64", 16: "0#64", 17: "0#64", 18: "2#64", 19: "0#64",
        20: "2#64", 21: "3#64", 22: "3#64", 23: "0#64",
        24: "(if isMax then 7#64 else 4#64)", 25: "0#64",
        26: "3#64", 27: "0#64",
        28: "(if isMax then 4#64 else 7#64)", 29: "0#64",
        30: "tieWire tie",
        31: "p.getD 31 0#64", 32: "p.getD 32 0#64", 33: "p.getD 33 0#64",
        34: "p.getD 34 0#64", 35: "p.getD 35 0#64",
        36: "3#64", 37: "1#64", 38: "0#64", 39: "0#64", 40: "3#64",
        41: "1#64", 42: "1#64", 43: "0#64", 44: "0#64", 45: "0#64",
        46: "2#64", 47: "1#64", 48: "0#64", 49: "0#64", 50: "0#64",
        51: "0#64", 52: "1#64", 53: "0#64", 54: "0#64", 55: "0#64",
        56: "15#64",
        57: f"0x{((EXT_W[1] << 32) | EXT_W[0]):016x}#64",
        58: f"0x{((EXT_W[3] << 32) | EXT_W[2]):016x}#64",
        59: f"0x{((EXT_W[5] << 32) | EXT_W[4]):016x}#64",
        60: "extPack3 isMax (tie == .largest)",
        61: f"0x{((EXT_W[9] << 32) | EXT_W[8]):016x}#64",
        62: f"0x{((EXT_W[11] << 32) | EXT_W[10]):016x}#64",
        63: f"0x{((EXT_W[13] << 32) | EXT_W[12]):016x}#64",
        64: f"0x{EXT_W[14]:016x}#64",
    }
    proof_of_idx: Dict[int, str] = {
        0: "hw0", 1: "hw1", 2: "rfl", 3: "rfl", 4: "hw4", 5: "hw5", 6: "hw6", 7: "hw7", 8: "hw8",
        9: "hs9", 10: "hs10", 11: "hs11", 12: "hs12", 13: "hs13", 14: "hs14",
        15: "hs15", 16: "hs16", 17: "hs17", 18: "hs18", 19: "hs19",
        20: "hs20", 21: "hs21", 22: "hs22", 23: "hs23", 24: "h24", 25: "hs25",
        26: "hs26", 27: "hs27", 28: "h28", 29: "hs29", 30: "h30",
        31: "rfl", 32: "rfl", 33: "rfl", 34: "rfl", 35: "rfl",
        36: "hc36", 37: "hc37", 38: "hc38", 39: "hc39", 40: "hc40",
        41: "hc41", 42: "hc42", 43: "hc43", 44: "hc44", 45: "hc45",
        46: "hc46", 47: "hc47", 48: "hc48", 49: "hc49", 50: "hc50",
        51: "hc51", 52: "hc52", 53: "hc53", 54: "hc54", 55: "hc55",
        56: "hk56", 57: "hk57", 58: "hk58", 59: "hk59", 60: "h60",
        61: "hk61", 62: "hk62", 63: "hk63", 64: "hk64",
    }
    for k in range(64, -1, -1):
        decomp_lines.append(
            f"  have hd := drop_step p {k} ({word_exprs[k]}) _ (Nat.lt_of_lt_of_le (by decide : {k} < 65) h65) {proof_of_idx[k]} hd"
        )
    decomp_block = "\n".join(decomp_lines)

    p57 = f"0x{((EXT_W[1] << 32) | EXT_W[0]):016x}#64"
    p58 = f"0x{((EXT_W[3] << 32) | EXT_W[2]):016x}#64"
    p59 = f"0x{((EXT_W[5] << 32) | EXT_W[4]):016x}#64"
    p61 = f"0x{((EXT_W[9] << 32) | EXT_W[8]):016x}#64"
    p62 = f"0x{((EXT_W[11] << 32) | EXT_W[10]):016x}#64"
    p63 = f"0x{((EXT_W[13] << 32) | EXT_W[12]):016x}#64"
    p64 = f"0x{EXT_W[14]:016x}#64"

    return f"""
private def extremumSpec (minLen maxLen : Nat) (isMax : Bool) (tie : TiePolicy)
    (budget : BudgetExpr) : PureSpecDef :=
  {{ arrayBounds := [{{ minLen := minLen, maxLen := maxLen }}]
    scalarCount := 0
    outWords := 1
    outIsArray := false
    requires := []
    ensures := [
      .cmp .lt (.outWord 0) (.arrLen 0),
      .forallR (.lit 0#64) (.arrLen 0)
        (.cmp .le
          (.arrElem 0 (if isMax then .bvar 0 else .outWord 0))
          (.arrElem 0 (if isMax then .outWord 0 else .bvar 0)))
    ]
    tie := tie
    budget := budget }}

private def extremumCandBound : CostBound :=
  {{ alu := {{ linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }}
    mem := {{ linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }}
    branch := {{ linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }}
    mulDiv := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }} }}

private def extremumCandWords (isMax isLargest : Bool) : List InstWord :=
  [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32,
   0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, extW7 isMax isLargest,
   0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32,
   0x40a30533#32, 0x00355513#32, 0x00008067#32]

private theorem drop_step (xs : List Word) (k : Nat) (v : Word) (rest : List Word)
    (hk : k < xs.length) (hv : xs.getD k 0#64 = v) (hrest : xs.drop (k + 1) = rest) :
    xs.drop k = v :: rest := by
  rw [List.drop_eq_getElem_cons hk, ← getD_eq hk, hv, hrest]

private theorem decodeCountedList_pos {{α : Type}} (dec : List Word → Option (α × List Word))
    (nW : Word) (rest : List Word) (h : nW.toNat ≤ rest.length) :
    decodeCountedListWirePrefix dec (nW :: rest) = decodeListWirePrefix dec nW.toNat rest := by
  unfold decodeCountedListWirePrefix; dsimp only; simp only [h, ↓reduceIte]

private theorem decode_ens0 (f : Nat) (rest : List Word) :
    decodeWPredWirePrefix (f + 4) (2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: rest) =
      some (.cmp .lt (.outWord 0) (.arrLen 0), rest) := rfl

private theorem decode_ens1 (f : Nat) (isMax : Bool) (rest : List Word) :
    decodeWPredWirePrefix (f + 5)
      (8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
       3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
       3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 :: rest) =
      some (.forallR (.lit 0#64) (.arrLen 0)
        (.cmp .le
          (.arrElem 0 (if isMax then .bvar 0 else .outWord 0))
          (.arrElem 0 (if isMax then .outWord 0 else .bvar 0))), rest) := by
  cases isMax <;> rfl

private theorem decode_tie_eq (t : TiePolicy) : decodeTiePolicyWire (tieWire t) = some t := by
  cases t <;> rfl

private theorem decode_budget_pos (a b c d e : Word) (rest : List Word) (h : 1 ≤ b.toNat) :
    decodeBudgetExprWirePrefix (a :: b :: c :: d :: e :: rest) =
      some ({{ linNum := a.toNat, linDen := b.toNat, logMul := c.toNat,
              quadMul := d.toNat, constVal := e.toNat }}, rest) := by
  unfold decodeBudgetExprWirePrefix; dsimp only; simp only [h, ↓reduceIte]

private theorem decode_cb_exact (rest : List Word) :
    decodeCostBoundWirePrefix
      (3#64 :: 1#64 :: 0#64 :: 0#64 :: 3#64 ::
       1#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       2#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       0#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 :: rest) =
      some (extremumCandBound, rest) := rfl

private theorem unpack_ext_exact (isMax isLargest : Bool) (tail : List Word) :
    unpackInstWords 15
      ({p57} :: {p58} :: {p59} :: extPack3 isMax isLargest ::
       {p61} :: {p62} :: {p63} :: {p64} :: tail) =
      some (extremumCandWords isMax isLargest, tail) := by
  cases isMax <;> cases isLargest <;> rfl

private theorem decodeSpecWirePrefix_pure (rest : List Word) :
    decodeSpecWirePrefix (0#64 :: rest) =
      match decodePureSpecDefWirePrefix (rest.length + 1) rest with
      | some (d, tail) => some (.pure d, tail)
      | none => none := rfl

private theorem decode_wire_core
    (minW maxW linNumW linDenW logW quadW constW : Word) (tail : List Word)
    (isMax : Bool) (tie : TiePolicy) (hden1 : 1 ≤ linDenW.toNat) :
    decodeCheckerInputWire
      (0#64 :: 1#64 :: minW :: maxW :: 0#64 :: 1#64 :: 0#64 :: 0#64 :: 2#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
       3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
       3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 ::
       tieWire tie :: linNumW :: linDenW :: logW :: quadW :: constW ::
       3#64 :: 1#64 :: 0#64 :: 0#64 :: 3#64 ::
       1#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       2#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       0#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       15#64 ::
       {p57} :: {p58} :: {p59} ::
       extPack3 isMax (tie == .largest) ::
       {p61} :: {p62} :: {p63} :: {p64} :: tail) =
    some (.pure (extremumSpec minW.toNat maxW.toNat isMax tie
            {{ linNum := linNumW.toNat, linDen := linDenW.toNat,
              logMul := logW.toNat, quadMul := quadW.toNat, constVal := constW.toNat }}),
          extremumCandWords isMax (tie == .largest),
          extremumCandBound) := by
  unfold decodeCheckerInputWire
  rw [decodeSpecWirePrefix_pure]
  unfold decodePureSpecDefWirePrefix
  rw [decodeCountedList_pos _ 1#64 _ (by change 1 ≤ tail.length + 63; omega),
      show (1#64 : Word).toNat = 1 from rfl]
  dsimp only [decodeListWirePrefix, decodeArrayBoundWirePrefix]
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]
  dsimp only
  rw [decodeCountedList_pos _ 0#64 _ (Nat.zero_le _),
      show (0#64 : Word).toNat = 0 from rfl]
  dsimp only [decodeListWirePrefix]
  rw [decodeCountedList_pos _ 2#64 _ (by change 2 ≤ tail.length + 56; omega),
      show (2#64 : Word).toNat = 2 from rfl]
  dsimp only [decodeListWirePrefix]
  have hlen : (1#64 :: minW :: maxW :: 0#64 :: 1#64 :: 0#64 :: 0#64 :: 2#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
       3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
       3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 ::
       tieWire tie :: linNumW :: linDenW :: logW :: quadW :: constW ::
       3#64 :: 1#64 :: 0#64 :: 0#64 :: 3#64 ::
       1#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       2#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       0#64 :: 1#64 :: 0#64 :: 0#64 :: 0#64 ::
       15#64 ::
       {p57} :: {p58} :: {p59} ::
       extPack3 isMax (tie == .largest) ::
       {p61} :: {p62} :: {p63} :: {p64} :: tail).length + 1 = tail.length + 65 := rfl
  have hf4 : tail.length + 65 = (tail.length + 61) + 4 := by omega
  have hf5 : tail.length + 65 = (tail.length + 60) + 5 := by omega
  rw [hlen, hf4, decode_ens0]; dsimp only
  rw [← hf4, hf5, decode_ens1]; dsimp only
  rw [decode_tie_eq]; dsimp only
  rw [decode_budget_pos _ _ _ _ _ _ hden1]; dsimp only
  rw [decode_cb_exact]; dsimp only
  rw [show (15#64 : Word).toNat = 15 from rfl]
  simp only [show 15 ≤ MAX_CODE_WORDS by decide, ↓reduceIte, unpack_ext_exact]
  rfl

private theorem decode_accepted_wire (p : List Word) (h : AcceptedPayload p) :
    ∃ (isMax : Bool) (tie : TiePolicy),
      let minLen := (p.getD 2 0#64).toNat
      let maxLen := (p.getD 3 0#64).toNat
      let budget : BudgetExpr :=
        {{ linNum := (p.getD 31 0#64).toNat, linDen := (p.getD 32 0#64).toNat,
          logMul := (p.getD 33 0#64).toNat, quadMul := (p.getD 34 0#64).toNat,
          constVal := (p.getD 35 0#64).toNat }}
      1 ≤ minLen ∧ minLen ≤ maxLen ∧ maxLen ≤ 1024 ∧
      1 ≤ budget.linDen ∧ 6 * budget.linDen ≤ budget.linNum ∧ 3 ≤ budget.constVal ∧
      decodeCheckerInputWire p =
        some (.pure (extremumSpec minLen maxLen isMax tie budget),
              extremumCandWords isMax (tie == .largest),
              extremumCandBound) := by
  rcases h with ⟨h65, ⟨hw0, hw1, hw4, hw5, hw6, hw7, hw8⟩, ⟨hmin1, hle, hmax1024⟩,
    ⟨hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19⟩,
    ⟨hs20, hs21, hs22, hs23, hs25, hs26, hs27, hs29⟩,
    ⟨isMax, tie, h30, h24, h28, h60⟩,
    ⟨hden1, _, hlin, hconst⟩,
    ⟨hc36, hc37, hc38, hc39, hc40, hc41, hc42, hc43, hc44, hc45⟩,
    ⟨hc46, hc47, hc48, hc49, hc50, hc51, hc52, hc53, hc54, hc55⟩,
    ⟨hk56, hk57, hk58, hk59⟩, ⟨hk61, hk62, hk63, hk64⟩⟩
  refine ⟨isMax, tie, hmin1, hle, hmax1024, hden1, hlin, hconst, ?_⟩
{decomp_block}
  rw [show p = p.drop 0 from rfl, hd]
  exact decode_wire_core _ _ _ _ _ _ _ _ isMax tie hden1

private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

private theorem extremum_within_budget (minLen maxLen : Nat) (isMax : Bool) (tie : TiePolicy)
    (b : BudgetExpr) (hden1 : 1 ≤ b.linDen) (hlin : 6 * b.linDen ≤ b.linNum) (hconst : 3 ≤ b.constVal) :
    WithinBudget (.pure (extremumSpec minLen maxLen isMax tie b)) extremumCandBound := by
  unfold WithinBudget; dsimp only [extremumSpec, pureSizeRange]
  refine ⟨by decide, ⟨hden1, by omega⟩, fun n _ _ => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    extremumCandBound, ceilDiv_one, Nat.zero_mul, Nat.add_zero]
  unfold BudgetExpr.eval ceilDiv
  have hne : (b.linDen == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hmul : 6 * n = (6 * n * b.linDen) / b.linDen :=
    (Nat.mul_div_cancel (6 * n) (by omega)).symm
  have hnum : 6 * n * b.linDen ≤ b.linNum * n + b.linDen - 1 := by
    have h1 : 6 * b.linDen * n ≤ b.linNum * n := Nat.mul_le_mul_right n hlin
    have h2 : 6 * n * b.linDen = 6 * b.linDen * n := by rw [Nat.mul_right_comm]
    omega
  have hdiv : 6 * n ≤ (b.linNum * n + b.linDen - 1) / b.linDen := by
    rw [hmul]; exact Nat.div_le_div_right hnum
  omega

private theorem extremum_non_vacuous (minLen maxLen : Nat) (isMax : Bool) (tie : TiePolicy)
    (b : BudgetExpr) (hmin1 : 1 ≤ minLen) (hle : minLen ≤ maxLen) (hmax1024 : maxLen ≤ MAX_ARRAY_LEN) :
    NonVacuous (.pure (extremumSpec minLen maxLen isMax tie b)) := by
  apply Wrela.Semantics.pureSpecNonVacuous_of_witness _
    {{ arrays := [List.replicate minLen 0#64], scalars := [] }}
  · unfold pureDomain extremumSpec
    refine ⟨by show 1 ≥ 1; decide, by show 1 ≤ MAX_ARRAY_LEN; decide, fun _ => rfl, by show 1 + 0 ≤ 5; decide, rfl, rfl, ?_, ?_, fun _ hp => by cases hp⟩
    · intro i hi _
      cases i with
      | zero =>
        change 1 ≤ minLen ∧ minLen ≤ (List.replicate minLen 0#64).length ∧
          (List.replicate minLen 0#64).length ≤ maxLen ∧ maxLen ≤ MAX_ARRAY_LEN
        rw [List.length_replicate]
        exact ⟨hmin1, Nat.le_refl _, hle, hmax1024⟩
      | succ _ => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _)
    · change (List.replicate minLen 0#64).length + 0 ≤ MAX_ARRAY_LEN
      rw [List.length_replicate, Nat.add_zero]
      exact Nat.le_trans hle hmax1024
  · intro inp _
    refine ⟨[BitVec.ofNat 64 (inp.arrays.getD 0 []).length], rfl, fun hens => ?_⟩
    have h1 := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
    exact Nat.lt_irrefl _ (of_decide_eq_true h1)
"""


# ---------------------------------------------------------------------------
# Lean 4 Solution emitter — Piece C2 + D: Parametric TotalCorrect + CheckerSound
# ---------------------------------------------------------------------------

LEAN_PIECE_C2_AND_D = """
private theorem eval_lin_bound (m c n : Nat) :
    AxisBound.eval { linNum := m, linDen := 1, logMul := 0, quadMul := 0, constVal := c } n = m * n + c := by
  unfold AxisBound.eval
  rw [ceilDiv_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt x.isLt

private theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  have h1 : 8 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hk) (by decide)
  have h2 : IN_BASE.toNat + 8 * k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hk) _) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have h2 : IN_BASE.toNat + 8 * k + 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) _) 8) (by decide)
  rw [BitVec.toNat_add, ptr_toNat k (Nat.le_of_lt hk), h8, ptr_toNat (k + 1) hk, Nat.mod_eq_of_lt h2, Nat.mul_succ, Nat.add_assoc]

private theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) = decide (k < n) := by
  unfold BitVec.ult; rw [ptr_toNat k hk, ptr_toNat n hn]
  exact decide_eq_decide.mpr ⟨fun h => Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left h),
    fun h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (by decide)) _⟩

private theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hn (by decide)
  have h2 : 8 * n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hn) (by decide)
  have h3 : n * 8 < 2 ^ 64 := Nat.mul_comm 8 n ▸ h2
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h2, Nat.mul_comm]

private theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have h1 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk (by decide)
  have h8 : 8 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hk) (by decide)
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    rw [BitVec.toNat_sub, ptr_toNat k hk]
    have hle : IN_BASE.toNat ≤ 2 ^ 64 := Nat.le_of_lt IN_BASE.isLt
    rw [Nat.add_comm (2 ^ 64 - IN_BASE.toNat), Nat.add_assoc, Nat.add_comm (8 * k), ← Nat.add_assoc,
        Nat.add_sub_of_le hle, Nat.add_mod_left, Nat.mod_eq_of_lt h8]
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
      Nat.shiftRight_eq_div_pow, Nat.mul_div_right k (by decide)]

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))

private def extLe (isMax : Bool) (a b : Word) : Bool :=
  if isMax then BitVec.ule b a else BitVec.ule a b

private def extLt (isMax : Bool) (a b : Word) : Bool :=
  if isMax then BitVec.ult b a else BitVec.ult a b

private theorem extLe_refl (isMax : Bool) (a : Word) : extLe isMax a a = true := by
  cases isMax <;> exact decide_eq_true (Nat.le_refl a.toNat)

private theorem extLe_trans {isMax : Bool} {a b c : Word}
    (hab : extLe isMax a b = true) (hbc : extLe isMax b c = true) : extLe isMax a c = true := by
  cases isMax
  · exact decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · exact decide_eq_true (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab))

private theorem extLe_of_lt {isMax : Bool} {a b : Word} (h : extLt isMax a b = true) : extLe isMax a b = true := by
  cases isMax <;> exact decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

private theorem extLe_of_not_lt {isMax : Bool} {a b : Word} (h : extLt isMax a b = false) : extLe isMax b a = true := by
  cases isMax <;> exact decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false h))

private theorem extLt_of_lt_le {isMax : Bool} {a b c : Word}
    (hab : extLt isMax a b = true) (hbc : extLe isMax b c = true) : extLt isMax a c = true := by
  cases isMax
  · exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hab) (of_decide_eq_true hbc))
  · exact decide_eq_true (Nat.lt_of_le_of_lt (of_decide_eq_true hbc) (of_decide_eq_true hab))

private theorem extLt_not_le {isMax : Bool} {a b : Word}
    (hlt : extLt isMax a b = true) (hle : extLe isMax b a = true) : False := by
  cases isMax
  · exact Nat.not_lt_of_ge (of_decide_eq_true hle) (of_decide_eq_true hlt)
  · exact Nat.not_lt_of_ge (of_decide_eq_true hle) (of_decide_eq_true hlt)

private theorem ext_fetch (isMax isLargest : Bool) (k : Nat) (w : InstWord) (i : Instr)
    (hk : (extremumCandWords isMax isLargest)[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE (extremumCandWords isMax isLargest) (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE (extremumCandWords isMax isLargest) k hbound, hk, hw]

private theorem ext_hc0  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) CODE_BASE           = some (encode (.LD   .x5  .x10 0#12)) := ext_fetch m l 0  _ _ rfl rfl (by decide)
private theorem ext_hc1  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 4#64)  = some (encode (.ADDI .x6  .x10 0#12)) := ext_fetch m l 1  _ _ rfl rfl (by decide)
private theorem ext_hc2  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 8#64)  = some (encode (.SLLI .x11 .x11 3#6))  := ext_fetch m l 2  _ _ rfl rfl (by decide)
private theorem ext_hc3  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 12#64) = some (encode (.ADD  .x11 .x10 .x11)) := ext_fetch m l 3  _ _ rfl rfl (by decide)
private theorem ext_hc4  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 16#64) = some (encode (.ADDI .x7  .x10 8#12)) := ext_fetch m l 4  _ _ rfl rfl (by decide)
private theorem ext_hc5  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 20#64) = some (encode (.BGEU .x7  .x11 28#13)) := ext_fetch m l 5  _ _ rfl rfl (by decide)
private theorem ext_hc6  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 24#64) = some (encode (.LD   .x29 .x7  0#12)) := ext_fetch m l 6  _ _ rfl rfl (by decide)
private theorem ext_hc8  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 32#64) = some (encode (.ADDI .x5  .x29 0#12)) := ext_fetch m l 8  _ _ rfl rfl (by decide)
private theorem ext_hc9  (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 36#64) = some (encode (.ADDI .x6  .x7  0#12)) := ext_fetch m l 9  _ _ rfl rfl (by decide)
private theorem ext_hc10 (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 40#64) = some (encode (.ADDI .x7  .x7  8#12)) := ext_fetch m l 10 _ _ rfl rfl (by decide)
private theorem ext_hc11 (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 44#64) = some (encode (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20)))) := ext_fetch m l 11 _ _ rfl rfl (by decide)
private theorem ext_hc12 (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 48#64) = some (encode (.SUB  .x10 .x6  .x10)) := ext_fetch m l 12 _ _ rfl rfl (by decide)
private theorem ext_hc13 (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 52#64) = some (encode (.SRLI .x10 .x10 3#6))  := ext_fetch m l 13 _ _ rfl rfl (by decide)
private theorem ext_hc14 (m l : Bool) : loadWords CODE_BASE (extremumCandWords m l) (CODE_BASE + 56#64) = some (encode (.JALR .x0  .x1  0#12)) := ext_fetch m l 14 _ _ rfl rfl (by decide)

private theorem ext_step7 (isMax isLargest : Bool) (s : MachineState) (cur best : Word)
    (hsc : s.code = loadWords CODE_BASE (extremumCandWords isMax isLargest))
    (hpc : s.pc = CODE_BASE + 28#64)
    (hx29 : s.getReg .x29 = cur) (hx5 : s.getReg .x5 = best) :
    StepPC s
      (if (if isLargest then extLt isMax best cur else !extLt isMax cur best)
       then CODE_BASE + 40#64 else CODE_BASE + 32#64)
      { branch := 1 } := by
  have ht : s.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hpc]; rfl
  have hf : s.pc + 4#64 = CODE_BASE + 32#64 := by rw [hpc]; rfl
  cases isMax <;> cases isLargest
  · have h := step_BGEU s .x29 .x5 12#13 (by rw [hsc, hpc]; exact ext_fetch false false 7 _ _ rfl rfl (by decide)) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf, hx29, hx5] at h; exact mk_step_pc h
  · have h := step_BLTU s .x5 .x29 12#13 (by rw [hsc, hpc]; exact ext_fetch false true 7 _ _ rfl rfl (by decide)) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf, hx29, hx5] at h; exact mk_step_pc h
  · have h := step_BGEU s .x5 .x29 12#13 (by rw [hsc, hpc]; exact ext_fetch true false 7 _ _ rfl rfl (by decide)) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf, hx29, hx5] at h; exact mk_step_pc h
  · have h := step_BLTU s .x29 .x5 12#13 (by rw [hsc, hpc]; exact ext_fetch true true 7 _ _ rfl rfl (by decide)) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf, hx29, hx5] at h; exact mk_step_pc h

private def extTieInv (isMax isLargest : Bool) (xs : List Word) (k bi : Nat) : Prop :=
  if isLargest then
    ∀ j, bi < j → j < k → extLt isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true
  else
    ∀ j, j < bi → extLt isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true

private inductive ExtEpiRes (s : MachineState) (bi : Nat) : Prop where
  | mk (s' : MachineState)
      (hrun : stepN 3 s = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = BitVec.ofNat 64 bi)
      (hcost : s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 })

private theorem ext_epi (isMax isLargest : Bool) (s : MachineState) (bi : Nat)
    (hsc : s.code = loadWords CODE_BASE (extremumCandWords isMax isLargest))
    (hpc : s.pc = CODE_BASE + 48#64)
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx10 : s.getReg .x10 = IN_BASE)
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hbi : bi ≤ MAX_ARRAY_LEN) : ExtEpiRes s bi := by
  rcases mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact ext_hc12 isMax isLargest)) with
    ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 52#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  rcases mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact ext_hc13 isMax isLargest)) with
    ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + 56#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hx1' : s2.getReg .x1 = HALT_ADDR := (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
  have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact ext_hc14 isMax isLargest) (by rw [hx1']; rfl)
  rw [MachineState.setReg_x0] at hs3r
  rcases mk_step_pc hs3r with ⟨s3, hs3, hp3', _, _, hco3, hr3⟩
  refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
    by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
  have hx10_1 : s1.getReg .x10 = (IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE :=
    (reg_eq hr1).trans (by rw [hx6, hx10])
  have hx10_2 : s2.getReg .x10 = BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE) 3 :=
    (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  exact (hr3 .x10).trans (hx10_2.trans (epilogue_index_of_ptr bi hbi))

private inductive ExtJoinRes (isMax isLargest : Bool) (xs : List Word) (s : MachineState) (k : Nat) : Prop where
  | mk (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (hbi1 : bi1 < k + 1)
      (hrun : stepN st_mid s = some s_skip)
      (hpc : s_skip.pc = CODE_BASE + 40#64)
      (hcode : s_skip.code = loadWords CODE_BASE (extremumCandWords isMax isLargest))
      (hmem : s_skip.mem = initMemWords IN_BASE xs)
      (hx1 : s_skip.getReg .x1 = HALT_ADDR)
      (hx10 : s_skip.getReg .x10 = IN_BASE)
      (hx11 : s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
      (hx6 : s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1))
      (hx5 : s_skip.getReg .x5 = xs.getD bi1 0#64)
      (hcost : s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }))
      (hle : ∀ j, j < k + 1 → extLe isMax (xs.getD bi1 0#64) (xs.getD j 0#64) = true)
      (hst : extTieInv isMax isLargest xs (k + 1) bi1)

private theorem ext_iter_join (isMax isLargest : Bool) (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN)
    (s : MachineState) (k bi : Nat) (hk : k < xs.length) (hbi : bi < k)
    (hsc : s.code = loadWords CODE_BASE (extremumCandWords isMax isLargest))
    (hsm : s.mem = initMemWords IN_BASE xs) (hpc : s.pc = CODE_BASE + 24#64)
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx10 : s.getReg .x10 = IN_BASE)
    (hx11 : s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
    (hx7 : s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hx5 : s.getReg .x5 = xs.getD bi 0#64)
    (hinv_le : ∀ j, j < k → extLe isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true)
    (hinv_st : extTieInv isMax isLargest xs k bi) :
    ExtJoinRes isMax isLargest xs s k := by
  rcases mk_step_reg (by decide) (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact ext_hc6 isMax isLargest)
    (by rw [hx7, add_zero_imm]; exact inBase_valid_dword k (Nat.lt_of_lt_of_le hk hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 28#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  have hcd1 : s1.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd1'.trans hsc
  have hm1 : s1.mem = initMemWords IN_BASE xs := hm1'.trans hsm
  have hx29 : s1.getReg .x29 = xs.getD k 0#64 :=
    (reg_eq hr1).trans (by rw [hsm, hx7, add_zero_imm, getD_eq hk]; exact readDword_initPureMem xs k hk hmax)
  have hx5_1 : s1.getReg .x5 = xs.getD bi 0#64 := (reg_ne hr1 .x5 (by decide)).trans hx5
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
  have hx10_1 : s1.getReg .x10 = IN_BASE := (reg_ne hr1 .x10 (by decide)).trans hx10
  have hx11_1 : s1.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := (reg_ne hr1 .x11 (by decide)).trans hx11
  have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) := (reg_ne hr1 .x7 (by decide)).trans hx7
  have hx6_1 : s1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) := (reg_ne hr1 .x6 (by decide)).trans hx6
  rcases ext_step7 isMax isLargest s1 (xs.getD k 0#64) (xs.getD bi 0#64) hcd1 hp1 hx29 hx5_1 with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  cases hcond : (if isLargest then extLt isMax (xs.getD bi 0#64) (xs.getD k 0#64) else !extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64)) with
  | true =>
    rw [hcond, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hp2'
    refine ⟨2, s2, bi, Nat.lt_succ_of_lt hbi,
      by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
      hp2', hcd2'.trans hcd1, hm2'.trans hm1,
      (hr2 .x1).trans hx1_1, (hr2 .x10).trans hx10_1, (hr2 .x11).trans hx11_1,
      (hr2 .x7).trans hx7_1, (hr2 .x6).trans hx6_1, (hr2 .x5).trans hx5_1,
      by rw [hco2, hco1, CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩,
      ?_, ?_⟩
    · intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk => exact hinv_le j hjk
      | inr hjeq =>
        subst hjeq
        cases isLargest
        · exact extLe_of_not_lt (by cases h : extLt isMax (xs.getD j 0#64) (xs.getD bi 0#64) <;> simp_all)
        · exact extLe_of_lt hcond
    · cases isLargest
      · exact hinv_st
      · intro j hgt hj
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hjk => exact hinv_st j hgt hjk
        | inr hjeq => subst hjeq; exact hcond
  | false =>
    rw [hcond, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hp2'
    have hcd2 : s2.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd2'.trans hcd1
    rcases mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact ext_hc8 isMax isLargest)) with
      ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
    have hp3 : s3.pc = CODE_BASE + 36#64 := hp3'.trans (congrArg (· + 4#64) hp2')
    have hcd3 : s3.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd3'.trans hcd2
    rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact ext_hc9 isMax isLargest)) with
      ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
    have hx7_3 : s3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) :=
      (reg_ne hr3 .x7 (by decide)).trans ((hr2 .x7).trans hx7_1)
    refine ⟨4, s4, k, Nat.lt_succ_self k,
      by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
      hp4'.trans (congrArg (· + 4#64) hp3), hcd4'.trans hcd3, hm4'.trans (hm3'.trans (hm2'.trans hm1)),
      (reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans hx1_1)),
      (reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans hx10_1)),
      (reg_ne hr4 .x11 (by decide)).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans hx11_1)),
      (reg_ne hr4 .x7 (by decide)).trans hx7_3,
      (reg_eq hr4).trans (by rw [hx7_3, add_zero_imm]),
      (reg_ne hr4 .x5 (by decide)).trans ((reg_eq hr3).trans (by rw [(hr2 .x29).trans hx29, add_zero_imm])),
      by rw [hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; exact CostVec.le_refl _,
      ?_, ?_⟩
    · intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk =>
        cases isLargest
        · have hst : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) = true := by
            cases h : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) <;> simp_all
          exact extLe_trans (extLe_of_lt hst) (hinv_le j hjk)
        · exact extLe_trans (extLe_of_not_lt hcond) (hinv_le j hjk)
      | inr hjeq => subst hjeq; exact extLe_refl isMax _
    · cases isLargest
      · dsimp only [extTieInv] at hcond ⊢
        have hst : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) = true := by
          cases h : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) <;> simp_all
        intro j hjk
        exact extLt_of_lt_le hst (hinv_le j hjk)
      · intro j hgt hj; omega

private inductive ExtLoopRes (isMax isLargest : Bool) (xs : List Word) (s : MachineState) (rem : Nat) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = CODE_BASE + 48#64)
      (hcode : s'.code = loadWords CODE_BASE (extremumCandWords isMax isLargest))
      (hx1 : s'.getReg .x1 = HALT_ADDR) (hx10 : s'.getReg .x10 = IN_BASE)
      (hcost : s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }))
      (bi' : Nat) (hbi' : bi' < xs.length)
      (hx6 : s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi'))
      (hle : ∀ j, j < xs.length → extLe isMax (xs.getD bi' 0#64) (xs.getD j 0#64) = true)
      (hst : extTieInv isMax isLargest xs xs.length bi')

private theorem ext_cost_step_add (r : Nat) :
    (({ alu := 3, mem := 1, branch := 2, mulDiv := 0 } : CostVec) +
     ({ alu := 3 * r, mem := r, branch := 2 * r, mulDiv := 0 } : CostVec)).le
    { alu := 3 * (r + 1), mem := r + 1, branch := 2 * (r + 1), mulDiv := 0 } :=
  ⟨Nat.le_of_eq (by change 3 + 3 * r = 3 * (r + 1); rw [Nat.mul_succ, Nat.add_comm]),
   Nat.le_of_eq (Nat.add_comm 1 r),
   Nat.le_of_eq (by change 2 + 2 * r = 2 * (r + 1); rw [Nat.mul_succ, Nat.add_comm]),
   Nat.le_refl 0⟩

private theorem ext_loop (isMax isLargest : Bool) (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) →
      s.mem = initMemWords IN_BASE xs → s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      bi < k → s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs.getD bi 0#64 →
      (∀ j, j < k → extLe isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true) →
      extTieInv isMax isLargest xs k bi →
      ExtLoopRes isMax isLargest xs s rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1r; exact absurd h1r (by decide)
  | succ rem' ih =>
    intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
    have hk_lt : k < xs.length := hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem')
    rcases ext_iter_join isMax isLargest xs hmax s k bi hk_lt hbi hsc hsm hpc hx1 hx10 hx11 hx7 hx6 hx5 hinv_le hinv_st with
      ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
       hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩
    rcases mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact ext_hc10 isMax isLargest)) with
      ⟨s_inc, hs_inc, hp_inc', hcd_inc', hm_inc', hco_inc, hr_inc⟩
    have hp_inc : s_inc.pc = CODE_BASE + 44#64 := hp_inc'.trans (congrArg (· + 4#64) hsk_pc)
    have hcd_inc : s_inc.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd_inc'.trans hsk_code
    have hx7_inc : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) :=
      (reg_eq hr_inc).trans (by rw [hsk_x7]; exact ptr_add8 k (Nat.lt_of_lt_of_le hk_lt hmax))
    have hx11_inc : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
      (reg_ne hr_inc .x11 (by decide)).trans hsk_x11
    rcases mk_step_pc
      (step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd_inc, hp_inc]; exact ext_hc11 isMax isLargest)
        (by decide) (fun _ => by rw [hp_inc]; rfl)) with
      ⟨s_br, hs_br, hp_br', hcd_br', hm_br', hco_br, hr_br⟩
    have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
      rw [hx7_inc, hx11_inc]; exact ptr_ult_iff (k + 1) xs.length (Nat.le_trans hk_lt hmax) hmax
    have hrun_iter : stepN (st_mid + 2) s = some s_br :=
      stepN_trans hrun_mid (by rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero])
    have hcost_br : s_br.cost.le (s.cost + { alu := 3, mem := 1, branch := 2, mulDiv := 0 }) := by
      rw [hco_br, hco_inc, CostVec.add_assoc]
      exact CostVec.le_trans (CostVec.add_le_add hsk_cost (CostVec.le_refl _)) (by rw [CostVec.add_assoc]; exact CostVec.le_refl _)
    cases rem' with
    | zero =>
      have hk1_eq : k + 1 = xs.length := hsum
      refine ⟨st_mid + 2, s_br, hrun_iter,
        by rw [hp_br', hult_br, decide_eq_false (hk1_eq ▸ Nat.lt_irrefl _), ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hp_inc]; rfl,
        hcd_br'.trans hcd_inc,
        (hr_br .x1).trans ((reg_ne hr_inc .x1 (by decide)).trans hsk_x1),
        (hr_br .x10).trans ((reg_ne hr_inc .x10 (by decide)).trans hsk_x10),
        hcost_br, bi1, hk1_eq ▸ hbi1,
        (hr_br .x6).trans ((reg_ne hr_inc .x6 (by decide)).trans hsk_x6),
        fun j hj => hinv1_le j (hk1_eq.symm ▸ hj),
        hk1_eq ▸ hinv1_st⟩
    | succ rem'' =>
      have hsum' : (k + 1) + (rem'' + 1) = xs.length := by rw [← hsum, Nat.add_assoc, Nat.add_comm 1]
      have hlt_rem : k + 1 < xs.length := hsum' ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem'')
      rcases ih s_br (k + 1) bi1 hsum' (Nat.succ_pos rem'')
          (hcd_br'.trans hcd_inc) (hm_br'.trans (hm_inc'.trans hsk_mem))
          (by rw [hp_br', hult_br, decide_eq_true hlt_rem, ite_eq_left_of_eq_true _ _ (eq_true rfl), hp_inc]; rfl)
          ((hr_br .x1).trans ((reg_ne hr_inc .x1 (by decide)).trans hsk_x1))
          ((hr_br .x10).trans ((reg_ne hr_inc .x10 (by decide)).trans hsk_x10))
          ((hr_br .x11).trans hx11_inc) ((hr_br .x7).trans hx7_inc) hbi1
          ((hr_br .x6).trans ((reg_ne hr_inc .x6 (by decide)).trans hsk_x6))
          ((hr_br .x5).trans ((reg_ne hr_inc .x5 (by decide)).trans hsk_x5))
          hinv1_le hinv1_st with
        ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩
      refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
        hend_pc, hend_code, hend_x1, hend_x10, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
      exact CostVec.le_trans hend_cost
        (CostVec.le_trans (CostVec.add_le_add hcost_br (CostVec.le_refl _))
          (by rw [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) (ext_cost_step_add (rem'' + 1))))

private inductive ExtProRes (isMax isLargest : Bool) (xs : List Word) : Prop where
  | mk (p6 : MachineState)
      (hrun : stepN 6 (initPureState (extremumCandWords isMax isLargest) { arrays := [xs], scalars := [] }) = some p6)
      (hpc : p6.pc = if !decide (1 < xs.length) then CODE_BASE + 48#64 else CODE_BASE + 24#64)
      (hcode : p6.code = loadWords CODE_BASE (extremumCandWords isMax isLargest))
      (hmem : p6.mem = initMemWords IN_BASE xs)
      (hx1 : p6.getReg .x1 = HALT_ADDR) (hx10 : p6.getReg .x10 = IN_BASE)
      (hx11 : p6.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : p6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1))
      (hx6 : p6.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0))
      (hx5 : p6.getReg .x5 = xs.getD 0 0#64)
      (hcost : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 })

private theorem ext_pro (isMax isLargest : Bool) (xs : List Word) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ExtProRes isMax isLargest xs := by
  let s0 := initPureState (extremumCandWords isMax isLargest) { arrays := [xs], scalars := [] }
  rcases mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by rw [initPureState_code, initPureState_pc]; exact ext_hc0 isMax isLargest)
      (by rw [initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by decide))) with
    ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
  have hcd1 : p1.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd1'
  rcases mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact ext_hc1 isMax isLargest)) with
    ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : p2.pc = CODE_BASE + 8#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hcd2 : p2.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact ext_hc2 isMax isLargest)) with
    ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : p3.pc = CODE_BASE + 12#64 := hp3'.trans (congrArg (· + 4#64) hp2)
  have hcd3 : p3.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact ext_hc3 isMax isLargest)) with
    ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : p4.pc = CODE_BASE + 16#64 := hp4'.trans (congrArg (· + 4#64) hp3)
  have hcd4 : p4.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact ext_hc4 isMax isLargest)) with
    ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩
  have hp5 : p5.pc = CODE_BASE + 20#64 := hp5'.trans (congrArg (· + 4#64) hp4)
  have hcd5 : p5.code = loadWords CODE_BASE (extremumCandWords isMax isLargest) := hcd5'.trans hcd4
  have hm0 : s0.mem = initMemWords IN_BASE xs := congrArg (initMemWords IN_BASE) (List.append_nil xs)
  have hm5 : p5.mem = initMemWords IN_BASE xs := hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hm0))))
  have hx10_1 : p1.getReg .x10 = IN_BASE := (reg_ne hr1 .x10 (by decide)).trans (initPureState_x10 _ _)
  have hx10_3 : p3.getReg .x10 = IN_BASE := (reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans hx10_1)
  have hx10_4 : p4.getReg .x10 = IN_BASE := (reg_ne hr4 .x10 (by decide)).trans hx10_3
  have hx7_5 : p5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := (reg_eq hr5).trans (by rw [hx10_4]; rfl)
  have hx11_2 : p2.getReg .x11 = BitVec.ofNat 64 xs.length :=
    (reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans rfl)
  have hx11_3 : p3.getReg .x11 = BitVec.ofNat 64 (8 * xs.length) :=
    (reg_eq hr3).trans (by rw [hx11_2]; exact sll3_mul8 xs.length hmax)
  have hx11_5 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
    (reg_ne hr5 .x11 (by decide)).trans ((reg_eq hr4).trans (by rw [hx10_3, hx11_3]))
  have hx5_1 : p1.getReg .x5 = xs.getD 0 0#64 :=
    (reg_eq hr1).trans (by rw [hm0, initPureState_x10, add_zero_imm, getD_eq h1len]; exact readDword_initPureMem xs 0 h1len hmax)
  have hx5_5 : p5.getReg .x5 = xs.getD 0 0#64 :=
    (reg_ne hr5 .x5 (by decide)).trans ((reg_ne hr4 .x5 (by decide)).trans ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans hx5_1)))
  have hx6_2 : p2.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  have hx6_5 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) :=
    (reg_ne hr5 .x6 (by decide)).trans ((reg_ne hr4 .x6 (by decide)).trans ((reg_ne hr3 .x6 (by decide)).trans hx6_2))
  rcases mk_step_pc
    (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact ext_hc5 isMax isLargest) (by decide) (fun _ => by rw [hp5]; rfl)) with
    ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6⟩
  have hult_p : BitVec.ult (p5.getReg .x7) (p5.getReg .x11) = decide (1 < xs.length) := by
    rw [hx7_5, hx11_5]; exact ptr_ult_iff 1 xs.length (by decide) hmax
  refine ⟨p6,
    by rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1s, stepN_cons 3 p2 p3 hp2s,
           stepN_cons 2 p3 p4 hp3s, stepN_cons 1 p4 p5 hp4s, stepN_cons 0 p5 p6 hp5s, stepN_zero],
    by rw [hp6', hult_p, hp5]; rfl,
    hcd6'.trans hcd5, hm6'.trans hm5,
    (hr6 .x1).trans ((reg_ne hr5 .x1 (by decide)).trans ((reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _)))))),
    (hr6 .x10).trans ((reg_ne hr5 .x10 (by decide)).trans hx10_4),
    (hr6 .x11).trans hx11_5, (hr6 .x7).trans hx7_5, (hr6 .x6).trans hx6_5, (hr6 .x5).trans hx5_5,
    by rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl⟩

private theorem ext_cost_fin_le (n : Nat) (h1 : 1 ≤ n) :
    (({ alu := 4, mem := 1, branch := 1, mulDiv := 0 } : CostVec) +
     ({ alu := 3 * (n - 1), mem := n - 1, branch := 2 * (n - 1), mulDiv := 0 } : CostVec) +
     ({ alu := 2, mem := 0, branch := 1, mulDiv := 0 } : CostVec)).le (extremumCandBound.eval n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 4 + 3 * (n - 1) + 2 ≤ AxisBound.eval { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 } n
    rw [eval_lin_bound]; omega
  · change 1 + (n - 1) + 0 ≤ AxisBound.eval { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } n
    rw [eval_lin_bound]; omega
  · change 1 + 2 * (n - 1) + 1 ≤ AxisBound.eval { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } n
    rw [eval_lin_bound]; omega
  · exact Nat.zero_le _

private theorem extremum_total_correct (minLen maxLen : Nat) (isMax : Bool) (tie : TiePolicy)
    (b : BudgetExpr) :
    TotalCorrect (.pure (extremumSpec minLen maxLen isMax tie b))
      (extremumCandWords isMax (tie == .largest)) extremumCandBound := by
  let isL := (tie == .largest)
  refine ⟨by decide, by show 15 ≤ MAX_CODE_WORDS; decide, fun inp hdom => ?_⟩
  rcases inp with ⟨arrays, scalars⟩
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases arrays with
  | nil => exact absurd haLen Nat.zero_ne_one
  | cons xs rest =>
    cases rest with
    | cons _ _ => exact absurd (Nat.succ.inj haLen) (Nat.succ_ne_zero _)
    | nil =>
      cases scalars with
      | cons _ _ => exact absurd hsLen (Nat.succ_ne_zero _)
      | nil =>
        have hb0 := hbounds 0 Nat.zero_lt_one Nat.zero_lt_one
        have h1len : 1 ≤ xs.length := Nat.le_trans hb0.1 hb0.2.1
        have hmax : xs.length ≤ MAX_ARRAY_LEN := Nat.le_trans hb0.2.2.1 hb0.2.2.2
        have hrun_all : ∃ steps s_fin,
            stepN steps (initPureState (extremumCandWords isMax isL) { arrays := [xs], scalars := [] }) = some s_fin ∧
            s_fin.pc = HALT_ADDR ∧ s_fin.cost.le (extremumCandBound.eval xs.length) ∧
            (s_fin.getReg .x10).toNat < xs.length ∧
            (∀ j, j < xs.length → extLe isMax (xs.getD (s_fin.getReg .x10).toNat 0#64) (xs.getD j 0#64) = true) ∧
            extTieInv isMax isL xs xs.length (s_fin.getReg .x10).toNat := by
          rcases ext_pro isMax isL xs h1len hmax with
            ⟨p6, hrun_pro, hp6, hcd6, hm6, hx1_6, hx10_6, hx11_6, hx7_6, hx6_6, hx5_6, hp6_c⟩
          by_cases h1lt : 1 < xs.length
          · rcases ext_loop isMax isL xs hmax (xs.length - 1) p6 1 0 (Nat.add_sub_cancel' h1len)
                (Nat.le_sub_of_add_le (Nat.succ_le_of_lt h1lt)) hcd6 hm6
                (by rw [hp6, decide_eq_true h1lt]; rfl) hx1_6 hx10_6 hx11_6 hx7_6 (by decide) hx6_6 hx5_6
                (fun j hj => by cases j with | zero => exact extLe_refl isMax _ | succ _ => omega)
                (by cases isL <;> intro j <;> omega) with
              ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, bi', hbi', hx6d, hled, hstd⟩
            rcases ext_epi isMax isL sd bi' hcd hpd hx1d hx10d hx6d (Nat.le_trans (Nat.le_of_lt hbi') hmax) with
              ⟨s_fin, hre, hpf, hx10f, hcf⟩
            have hto : (s_fin.getReg .x10).toNat = bi' := hx10f ▸ bv64_toNat_ofNat_lt bi' (Nat.le_trans (Nat.le_of_lt hbi') hmax)
            exact ⟨(6 + stl) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf,
              CostVec.le_trans (by rw [hcf]; rw [hp6_c] at hcod; exact CostVec.add_le_add hcod (CostVec.le_refl _)) (ext_cost_fin_le xs.length h1len),
              hto.symm ▸ hbi', fun j hj => hto.symm ▸ hled j hj, hto.symm ▸ hstd⟩
          · have hlen1 : xs.length = 1 := Nat.le_antisymm (Nat.le_of_not_lt h1lt) h1len
            rcases ext_epi isMax isL p6 0 hcd6 (by rw [hp6, decide_eq_false h1lt]; rfl) hx1_6 hx10_6 hx6_6 (by decide) with
              ⟨s_fin, hre, hpf, hx10f, hcf⟩
            have hto : (s_fin.getReg .x10).toNat = 0 := congrArg BitVec.toNat hx10f
            exact ⟨6 + 3, s_fin, stepN_trans hrun_pro hre, hpf,
              by rw [hcf, hp6_c, hlen1]; exact ⟨by decide, by decide, by decide, by decide⟩,
              hto.symm ▸ h1len,
              fun j hj => by have hj0 : j = 0 := (by omega); rw [hj0, hto]; exact extLe_refl isMax _,
              by rw [hto]; cases isL <;> intro j <;> omega⟩
        rcases hrun_all with ⟨steps, s_fin, hrun, hpc, hcost, hb, hle, hst⟩
        refine ⟨steps, s_fin, hrun, hpc, hcost, ?_⟩
        have hens_ok : denotePureEnsures (extremumSpec minLen maxLen isMax tie b) { arrays := [xs], scalars := [] } [s_fin.getReg .x10] := by
          refine ⟨rfl, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · show BitVec.ult (s_fin.getReg .x10) (BitVec.ofNat 64 xs.length) = true
            unfold BitVec.ult; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hb
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · intro j _ hjlt
              change j < (BitVec.ofNat 64 xs.length).toNat at hjlt
              rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
              have hjnat : (BitVec.ofNat 64 j).toNat = j := bv64_toNat_ofNat_lt j (Nat.le_trans (Nat.le_of_lt hjlt) hmax)
              cases isMax
              · change BitVec.ule (xs.getD (s_fin.getReg .x10).toNat 0#64) (xs.getD (BitVec.ofNat 64 j).toNat 0#64) = true
                rw [hjnat]; exact hle j hjlt
              · change BitVec.ule (xs.getD (BitVec.ofNat 64 j).toNat 0#64) (xs.getD (s_fin.getReg .x10).toNat 0#64) = true
                rw [hjnat]; exact hle j hjlt
            · exact absurd hp'' List.not_mem_nil
        unfold denotePureValid
        cases htie : tie with
        | any => exact hens_ok
        | smallest =>
          refine ⟨rfl, hens_ok, fun v hv hens => ?_⟩
          change v.toNat < (s_fin.getReg .x10).toNat at hv
          have h2 := hens.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            change (s_fin.getReg .x10).toNat < (BitVec.ofNat 64 xs.length).toNat
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          have hbnat : (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat = (s_fin.getReg .x10).toNat :=
            bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax)
          have hst' : extLt isMax (xs.getD (s_fin.getReg .x10).toNat 0#64) (xs.getD v.toNat 0#64) = true := by
            have hL : isL = false := by rw [show isL = (tie == .largest) from rfl, htie]; rfl
            rw [hL] at hst; exact hst v.toNat hv
          cases isMax
          · change BitVec.ule (xs.getD v.toNat 0#64) (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) = true at hbi_ev
            rw [hbnat] at hbi_ev; exact extLt_not_le hst' hbi_ev
          · change BitVec.ule (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) (xs.getD v.toNat 0#64) = true at hbi_ev
            rw [hbnat] at hbi_ev; exact extLt_not_le hst' hbi_ev
        | largest =>
          refine ⟨rfl, hens_ok, fun v hv hens => ?_⟩
          change (s_fin.getReg .x10).toNat < v.toNat at hv
          have h1 := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
          change BitVec.ult v (BitVec.ofNat 64 xs.length) = true at h1
          unfold BitVec.ult at h1; rw [bv64_toNat_ofNat_lt xs.length hmax] at h1
          have hvlt : v.toNat < xs.length := of_decide_eq_true h1
          have h2 := hens.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            change (s_fin.getReg .x10).toNat < (BitVec.ofNat 64 xs.length).toNat
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          have hbnat : (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat = (s_fin.getReg .x10).toNat :=
            bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax)
          have hst' : extLt isMax (xs.getD (s_fin.getReg .x10).toNat 0#64) (xs.getD v.toNat 0#64) = true := by
            have hL : isL = true := by rw [show isL = (tie == .largest) from rfl, htie]; rfl
            rw [hL] at hst; exact hst v.toNat hv hvlt
          cases isMax
          · change BitVec.ule (xs.getD v.toNat 0#64) (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) = true at hbi_ev
            rw [hbnat] at hbi_ev; exact extLt_not_le hst' hbi_ev
          · change BitVec.ule (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) (xs.getD v.toNat 0#64) = true at hbi_ev
            rw [hbnat] at hbi_ev; exact extLt_not_le hst' hbi_ev

private theorem accepted_sound (p : List Word) (h : AcceptedPayload p) :
    ∃ spec candWords candBound,
      decodeCheckerInputWire p = some (spec, candWords, candBound) ∧
      TotalCorrect spec candWords candBound ∧
      WithinBudget spec candBound ∧
      NonVacuous spec := by
  rcases decode_accepted_wire p h with ⟨isMax, tie, hmin1, hle, hmax1024, hden1, hlin, hconst, hdec⟩
  refine ⟨_, _, _, hdec,
    extremum_total_correct _ _ isMax tie _,
    extremum_within_budget _ _ isMax tie _ hden1 hlin hconst,
    extremum_non_vacuous _ _ isMax tie _ hmin1 hle hmax1024⟩

private def acceptPayload : List Word :=
  [0#64, 1#64, 1#64, 1024#64, 0#64, 1#64, 0#64, 0#64, 2#64,
   2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
   8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
   3#64, 0#64, 4#64, 0#64, 3#64, 0#64, 7#64, 0#64,
   1#64, 10#64, 1#64, 0#64, 0#64, 10#64,
   3#64, 1#64, 0#64, 0#64, 3#64,
   1#64, 1#64, 0#64, 0#64, 0#64,
   2#64, 1#64, 0#64, 0#64, 0#64,
   0#64, 1#64, 0#64, 0#64, 0#64,
   15#64,
   0x0005031300053283#64, 0x00b505b300359593#64, 0x00b3fe6300850393#64,
   0x005ef6630003be83#64, 0x00038313000e8293#64, 0xfeb3e6e300838393#64,
   0x0035551340a30533#64, 0x0000000000008067#64]

private theorem acceptPayload_valid : AcceptedPayload acceptPayload :=
  ⟨by decide,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨by decide, by decide, by decide⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨false, .smallest, rfl, rfl, rfl, rfl⟩,
   ⟨by decide, by decide, by decide, by decide⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩⟩

private def rejectPayload : List Word :=
  [0#64,
   1#64, 1#64, 1024#64,
   0#64, 1#64, 0#64, 0#64,
   1#64, 2#64, 0#64, 4#64, 0#64, 0#64, 0#64,
   0#64,
   16#64, 1#64, 0#64, 0#64, 32#64,
   4#64, 1#64, 0#64, 0#64, 8#64,
   2#64, 1#64, 0#64, 0#64, 4#64,
   1#64, 1#64, 0#64, 0#64, 2#64,
   0#64, 1#64, 0#64, 0#64, 0#64,
   1#64, 0x0000000000008067#64, 0xdeadbeef#64]

theorem checker_sound :
    Wrela.Constitution.CheckerSound checkerWords checkerCostBound := by
  refine ⟨by decide, by rw [checkerWords_len]; decide, ?_, ?_, ?_⟩
  · intro payload _ hmax
    rcases k1_exec payload hmax with ⟨steps, s', hrun, hpc, hcost, _, hvalid⟩ | ⟨steps, s', hrun, hpc, hcost, hx10, _⟩
    · exact ⟨steps, s', hrun, hpc, hcost, fun _ => accepted_sound payload hvalid⟩
    · exact ⟨steps, s', hrun, hpc, hcost, fun h0 => absurd (hx10.symm.trans h0) (by decide)⟩
  · rcases k1_exec acceptPayload (by decide) with ⟨steps, s', hrun, hpc, hcost, hx10, hvalid⟩ | ⟨_, _, _, _, _, _, hnot⟩
    · rcases decode_accepted_wire acceptPayload hvalid with ⟨_, _, _, _, _, _, _, _, hdec⟩
      exact ⟨acceptPayload, _, _, _, steps, s', by decide, by decide, hdec, hrun, hpc, hcost, hx10⟩
    · exact absurd acceptPayload_valid hnot
  · rcases k1_exec rejectPayload (by decide) with ⟨_, _, _, _, _, _, hvalid⟩ | ⟨steps, s'', hrun, hpc, hcost, hx10, _⟩
    · exact absurd hvalid.1 (by decide)
    · exact ⟨rejectPayload, _, _, _, steps, s'', by decide, by decide,
        decodeCheckerInputWire_nontrivial, hrun, hpc, hcost, by rw [hx10]; decide⟩
"""


def generate(out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    asm, marks = build_k1_asm()
    cost_csv = (
        f"0,1,0,0,{MAX_ALU},"
        f"0,1,0,0,{MAX_MEM},"
        f"0,1,0,0,{MAX_BR},"
        f"0,1,0,0,{MAX_MD}"
    )
    sol = (
        emit_piece_a(asm, marks)
        + emit_piece_b1(marks)
        + emit_piece_b2(marks)
        + emit_piece_b3(marks)
        + emit_piece_c1()
        + LEAN_PIECE_C2_AND_D
    )
    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", op.word) for op in asm.ops))
    (out_dir / "cost.txt").write_text(cost_csv + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(sol, encoding="utf-8")


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate Stage-2 verified RV64IM proof checker K1.bin")
    ap.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    args = ap.parse_args()
    generate(Path(args.out))


if __name__ == "__main__":
    main()
