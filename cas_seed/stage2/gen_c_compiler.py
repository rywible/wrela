#!/usr/bin/env python3
"""Stage-2 self-hosted verified RV64IM compiler generator (`C.bin` + `Solution.lean`).

Generates a compact (~192-instruction), O(1)-time, parametric RV64IM compiler `C.bin`
under the unified v2 Machine ABI (`x10 = IN_BASE`, `x11 = payload_len`, `x16 = OUT_BASE`)
together with its sorry-free, axiom-free Lean 4 proof of `Wrela.Constitution.CompilerSound`.

Supported parametric specification family (parsed directly from `decodeSpecWire` at `IN_BASE`):
  - `search_argmin` and `search_argmax`
  - Arbitrary valid array bounds `1 <= minLen <= maxLen <= 1024`
  - Arbitrary tie-breaking policy (`any`, `smallest`, `largest`)
  - Arbitrary valid monotone budget satisfying the O(1) sufficient rational inequality:
      `1 <= linDen <= 65536 && 6 * linDen <= linNum && 3 <= constVal`

Emits the exact 29-word `encodeCompilerOutWire (outWords, outBound)` payload into `OUT_BASE`:
  - 20-word `CostBound`: `alu=3*n+3, mem=1*n+0, branch=2*n+0, mulDiv=0` (total `6*n+3`)
  - 1-word instruction count `15`
  - 8 packed 64-bit words containing the 15-instruction pointer-striding RV64IM extremum binary
  - Returns `x10 = 0`, `x11 = 29` on supported specs, or `x10 = 1` on any unsupported/malformed/over-budget spec.

Usage:
  cas_seed/stage2/gen_c_compiler.py --out <dir>
"""

from __future__ import annotations

import argparse
import struct
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Bit-exact RV64IM instruction encoders (matching `Wrela.Isa.Rv64.encode`)
# ---------------------------------------------------------------------------

def enc_r(f7: int, rs2: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((f7 & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)

def enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)

def enc_s(imm: int, rs2: int, rs1: int, f3: int, op: int = 0x23) -> int:
    u = imm & 0xFFF
    return (((u >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((u & 0x1F) << 7) | (op & 0x7F)

def enc_b(imm: int, rs2: int, rs1: int, f3: int, op: int = 0x63) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"bad B-imm: {imm}"
    u = imm & 0x1FFF
    return (((u >> 12) & 1) << 31) | (((u >> 5) & 0x3F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | (((u >> 1) & 0xF) << 8) | (((u >> 11) & 1) << 7) | (op & 0x7F)

def enc_u(imm20: int, rd: int, op: int = 0x37) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)

def enc_j(imm: int, rd: int, op: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"bad J-imm: {imm}"
    u = imm & 0x1FFFFF
    return (((u >> 20) & 1) << 31) | (((u >> 1) & 0x3FF) << 21) | (((u >> 11) & 1) << 20) | (((u >> 12) & 0xFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)

def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def MUL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)
def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def SLLI(rd: int, rs1: int, sh: int) -> int: return enc_i(sh & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, sh: int) -> int: return enc_i(sh & 0x3F, rs1, 0x5, rd, 0x13)
def LUI(rd: int, imm20: int) -> int: return enc_u(imm20, rd, 0x37)
def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3, 0x23)
def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x7)
def JAL(rd: int, imm: int) -> int: return enc_j(imm, rd)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)


def split_u32_lui_addi(val: int) -> Tuple[int, int]:
    """Splits a 32-bit word into `(hi20, lo12)` unsigned BitVec values for `LUI + ADDI`."""
    val &= 0xFFFFFFFF
    lo12 = val & 0xFFF
    hi20 = ((val + 0x800) >> 12) & 0xFFFFF if lo12 >= 0x800 else (val >> 12) & 0xFFFFF
    # Verify exact 32-bit reconstruction
    lo_s = lo12 - 0x1000 if lo12 >= 0x800 else lo12
    assert (((hi20 << 12) + lo_s) & 0xFFFFFFFF) == val
    return hi20, lo12


def fmt_bv(width: int, val: int) -> str:
    return f"{val & ((1 << width) - 1)}#{width}"


@dataclass
class AsmInstr:
    op: str
    args: Tuple[int, ...]
    label_target: Optional[str] = None
    word: int = 0
    lean: str = ""


class Assembler:
    """Two-pass RV64IM symbolic assembler emitting both raw u32 words and Lean `Instr` terms."""

    def __init__(self) -> None:
        self.instrs: List[AsmInstr] = []
        self.labels: Dict[str, int] = {}

    def label(self, name: str) -> None:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.instrs)

    def emit(self, op: str, *args: int, target: Optional[str] = None) -> int:
        idx = len(self.instrs)
        self.instrs.append(AsmInstr(op=op, args=args, label_target=target))
        return idx

    def resolve(self) -> List[AsmInstr]:
        for idx, ins in enumerate(self.instrs):
            op = ins.op
            a = ins.args
            if op in ("BEQ", "BNE", "BLTU", "BGEU"):
                assert ins.label_target is not None
                off = (self.labels[ins.label_target] - idx) * 4
                fn = {"BEQ": BEQ, "BNE": BNE, "BLTU": BLTU, "BGEU": BGEU}[op]
                ins.word = fn(a[0], a[1], off)
                ins.lean = f".{op} .x{a[0]} .x{a[1]} {fmt_bv(13, off)}"
            elif op == "JAL":
                assert ins.label_target is not None
                off = (self.labels[ins.label_target] - idx) * 4
                ins.word = JAL(a[0], off)
                ins.lean = f".JAL .x{a[0]} {fmt_bv(21, off)}"
            elif op == "ADDI":
                ins.word = ADDI(a[0], a[1], a[2])
                ins.lean = f".ADDI .x{a[0]} .x{a[1]} {fmt_bv(12, a[2])}"
            elif op == "XORI":
                ins.word = XORI(a[0], a[1], a[2])
                ins.lean = f".XORI .x{a[0]} .x{a[1]} {fmt_bv(12, a[2])}"
            elif op == "SLLI":
                ins.word = SLLI(a[0], a[1], a[2])
                ins.lean = f".SLLI .x{a[0]} .x{a[1]} {fmt_bv(6, a[2])}"
            elif op == "LUI":
                ins.word = LUI(a[0], a[1])
                ins.lean = f".LUI .x{a[0]} {fmt_bv(20, a[1])}"
            elif op == "OR":
                ins.word = OR(a[0], a[1], a[2])
                ins.lean = f".OR .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "MUL":
                ins.word = MUL(a[0], a[1], a[2])
                ins.lean = f".MUL .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "LD":
                ins.word = LD(a[0], a[1], a[2])
                ins.lean = f".LD .x{a[0]} .x{a[1]} {fmt_bv(12, a[2])}"
            elif op == "SD":
                ins.word = SD(a[0], a[1], a[2])
                ins.lean = f".SD .x{a[0]} .x{a[1]} {fmt_bv(12, a[2])}"
            elif op == "JALR":
                ins.word = JALR(a[0], a[1], a[2])
                ins.lean = f".JALR .x{a[0]} .x{a[1]} {fmt_bv(12, a[2])}"
            else:
                raise RuntimeError(f"unsupported op {op}")
        return self.instrs


# Target 15-instruction pointer-striding extremum binary (argmin/argmax x any/smallest/largest)
TARGET_FIXED = {
    0: LD(5, 10, 0),
    1: ADDI(6, 10, 0),
    2: SLLI(11, 11, 3),
    3: ADD(11, 10, 11),
    4: ADDI(7, 10, 8),
    5: BGEU(7, 11, 28),
    6: LD(29, 7, 0),
    8: ADDI(5, 29, 0),
    9: ADDI(6, 7, 0),
    10: ADDI(7, 7, 8),
    11: BLTU(7, 11, -20),
    12: SUB(10, 6, 10),
    13: SRLI(10, 10, 3),
    14: JALR(0, 1, 0),
}
TARGET_W7 = {
    "min_small": BGEU(29, 5, 12),
    "min_large": BLTU(5, 29, 12),
    "max_small": BGEU(5, 29, 12),
    "max_large": BLTU(29, 5, 12),
}

# Exact fixed wire positions of argmin/argmax (36-word `encode_spec_wire`)
FIXED_WIRE_CHECKS: List[Tuple[int, int]] = [
    (0, 0), (1, 1), (4, 0), (5, 1), (6, 0), (7, 0),
    (8, 2), (9, 2), (10, 2), (11, 4), (12, 0), (13, 2), (14, 0),
    (15, 8), (16, 0), (17, 0), (18, 2), (19, 0), (20, 2), (21, 3),
    (22, 3), (23, 0), (25, 0), (26, 3), (27, 0), (29, 0),
]

# Constant CostBound for C.bin (tight upper bound over all execution paths:
# max path is alu=99, mem=63, branch=16, mulDiv=1 -> 179 steps total)
COMPILER_COST = (100, 64, 18, 1)


def build_compiler() -> Tuple[Assembler, List[AsmInstr]]:
    a = Assembler()

    # 1. Exact payload length check: x11 == 36
    a.label("entry")
    a.emit("ADDI", 5, 0, 36)
    a.emit("BNE", 11, 5, target="err")

    # 2. Check all 26 fixed AST wire words via XOR-OR accumulator in x5
    a.label("check_ast")
    a.emit("ADDI", 5, 0, 0)
    for idx, val in FIXED_WIRE_CHECKS:
        a.emit("LD", 6, 10, idx * 8)
        if val != 0:
            a.emit("XORI", 6, 6, val)
        a.emit("OR", 5, 5, 6)
    a.emit("BNE", 5, 0, target="err")

    # 3. Array bounds check: 1 <= w[2] <= w[3] <= 1024
    a.label("check_bounds")
    a.emit("LD", 5, 10, 16)       # minLen = w[2]
    a.emit("LD", 6, 10, 24)       # maxLen = w[3]
    a.emit("BEQ", 5, 0, target="err")
    a.emit("BLTU", 6, 5, target="err")
    a.emit("ADDI", 7, 0, 1024)
    a.emit("BLTU", 7, 6, target="err")

    # 4. Tie policy & O(1) rational budget check:
    #    w[30] <= 2, 1 <= w[32] <= 65536, 6 * w[32] <= w[31], 3 <= w[35]
    a.label("check_tie_budget")
    a.emit("LD", 8, 10, 240)      # tie = w[30]
    a.emit("ADDI", 7, 0, 2)
    a.emit("BLTU", 7, 8, target="err")
    a.emit("LD", 27, 10, 248)     # linNum = w[31]
    a.emit("LD", 28, 10, 256)     # linDen = w[32]
    a.emit("LD", 29, 10, 280)     # constVal = w[35]
    a.emit("BEQ", 28, 0, target="err")
    a.emit("LUI", 30, 16)         # 65536 = 16 << 12
    a.emit("BLTU", 30, 28, target="err")
    a.emit("ADDI", 24, 0, 6)
    a.emit("MUL", 30, 24, 28)     # 6 * linDen (no overflow since linDen <= 65536)
    a.emit("BLTU", 27, 30, target="err")
    a.emit("ADDI", 25, 0, 3)
    a.emit("BLTU", 29, 25, target="err")

    # 5. Select argmin/argmax + tie branch word w7 into x18
    a.label("select_mode")
    a.emit("LD", 5, 10, 192)      # w[24]
    a.emit("LD", 6, 10, 224)      # w[28]
    a.emit("ADDI", 7, 0, 4)
    a.emit("ADDI", 9, 0, 7)
    a.emit("BNE", 5, 7, target="try_max")
    a.emit("BNE", 6, 9, target="err")
    a.emit("ADDI", 7, 0, 2)
    a.emit("BEQ", 8, 7, target="min_large")
    hi, lo = split_u32_lui_addi(TARGET_W7["min_small"])
    a.emit("LUI", 18, hi)
    a.emit("ADDI", 18, 18, lo)
    a.emit("JAL", 0, target="emit_out")

    a.label("min_large")
    hi, lo = split_u32_lui_addi(TARGET_W7["min_large"])
    a.emit("LUI", 18, hi)
    a.emit("ADDI", 18, 18, lo)
    a.emit("JAL", 0, target="emit_out")

    a.label("try_max")
    a.emit("BNE", 5, 9, target="err")
    a.emit("BNE", 6, 7, target="err")
    a.emit("ADDI", 7, 0, 2)
    a.emit("BEQ", 8, 7, target="max_large")
    hi, lo = split_u32_lui_addi(TARGET_W7["max_small"])
    a.emit("LUI", 18, hi)
    a.emit("ADDI", 18, 18, lo)
    a.emit("JAL", 0, target="emit_out")

    a.label("max_large")
    hi, lo = split_u32_lui_addi(TARGET_W7["max_large"])
    a.emit("LUI", 18, hi)
    a.emit("ADDI", 18, 18, lo)

    # 6. Emit 29-word `encodeCompilerOutWire` to OUT_BASE[28..0] in reverse order
    a.label("emit_out")
    # Slot 28: solo w14 = JALR(0, 1, 0)
    hi, lo = split_u32_lui_addi(TARGET_FIXED[14])
    a.emit("LUI", 5, hi)
    a.emit("ADDI", 5, 5, lo)
    a.emit("SD", 16, 5, 28 * 8)

    def emit_pair(slot: int, lo_w: int, hi_w: int) -> None:
        assert lo_w < 0x7FFFF800, f"lo word needs bit31 clear: {lo_w:#x}"
        h0, l0 = split_u32_lui_addi(lo_w)
        h1, l1 = split_u32_lui_addi(hi_w)
        a.emit("LUI", 5, h0)
        a.emit("ADDI", 5, 5, l0)
        a.emit("LUI", 6, h1)
        a.emit("ADDI", 6, 6, l1)
        a.emit("SLLI", 6, 6, 32)
        a.emit("OR", 5, 5, 6)
        a.emit("SD", 16, 5, slot * 8)

    emit_pair(27, TARGET_FIXED[12], TARGET_FIXED[13])
    emit_pair(26, TARGET_FIXED[10], TARGET_FIXED[11])
    emit_pair(25, TARGET_FIXED[8], TARGET_FIXED[9])

    # Slot 24: w6 (fixed) | (x18 << 32)
    h0, l0 = split_u32_lui_addi(TARGET_FIXED[6])
    a.emit("LUI", 5, h0)
    a.emit("ADDI", 5, 5, l0)
    a.emit("SLLI", 6, 18, 32)
    a.emit("OR", 5, 5, 6)
    a.emit("SD", 16, 5, 24 * 8)

    emit_pair(23, TARGET_FIXED[4], TARGET_FIXED[5])
    emit_pair(22, TARGET_FIXED[2], TARGET_FIXED[3])
    emit_pair(21, TARGET_FIXED[0], TARGET_FIXED[1])

    # Slot 20: count = 15
    a.emit("ADDI", 5, 0, 15)
    a.emit("SD", 16, 5, 20 * 8)

    # Slots 19..0: 20-word CostBound (alu=3n+3, mem=1n+0, branch=2n+0, mulDiv=0)
    a.label("emit_cost")
    a.emit("ADDI", 5, 0, 1)
    a.emit("ADDI", 6, 0, 2)
    a.emit("ADDI", 7, 0, 3)
    cost_regs = [
        7, 5, 0, 0, 7,   # alu:    3, 1, 0, 0, 3
        5, 5, 0, 0, 0,   # mem:    1, 1, 0, 0, 0
        6, 5, 0, 0, 0,   # branch: 2, 1, 0, 0, 0
        0, 5, 0, 0, 0,   # mulDiv: 0, 1, 0, 0, 0
    ]
    for slot in range(19, -1, -1):
        a.emit("SD", 16, cost_regs[slot], slot * 8)

    a.emit("ADDI", 11, 0, 29)
    a.emit("ADDI", 10, 0, 0)
    a.emit("JALR", 0, 1, 0)

    # 7. Error exit: x10 = 1, ret
    a.label("err")
    a.emit("ADDI", 10, 0, 1)
    a.emit("JALR", 0, 1, 0)

    return a, a.resolve()


def cost_csv(alu: int, mem: int, br: int, md: int) -> str:
    return f"0,1,0,0,{alu},0,1,0,0,{mem},0,1,0,0,{br},0,1,0,0,{md}"


def cost_lean(alu: int, mem: int, br: int, md: int) -> str:
    return (
        f"{{ alu := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {alu} }}, "
        f"mem := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {mem} }}, "
        f"branch := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {br} }}, "
        f"mulDiv := {{ linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := {md} }} }}"
    )


def fmt_words_lean(words: List[int]) -> str:
    return "[" + ", ".join(f"0x{w & 0xFFFFFFFF:08x}#32" for w in words) + "]"


def pack_u32_pair(lo: int, hi: int) -> int:
    return (lo & 0xFFFFFFFF) | ((hi & 0xFFFFFFFF) << 32)


def target_out_wire(w7: int) -> List[int]:
    cost_words = [
        3, 1, 0, 0, 3,
        1, 1, 0, 0, 0,
        2, 1, 0, 0, 0,
        0, 1, 0, 0, 0,
    ]
    ws = [TARGET_FIXED[i] if i != 7 else w7 for i in range(15)]
    packed = [pack_u32_pair(ws[2 * k], ws[2 * k + 1]) for k in range(7)] + [ws[14] & 0xFFFFFFFF]
    return cost_words + [15] + packed


LEAN_SECTION_1_HELPERS = r"""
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

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState)
      (hstep : step s = some s')
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = m')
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

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem reg_eq {s s' : MachineState} {rd : Reg} {v : Word}
    (hr : ∀ r, s'.getReg r = if r = rd then v else s.getReg r) : s'.getReg rd = v :=
  (hr rd).trans (ite_eq_left_of_eq_true _ _ (eq_true rfl))

private theorem reg_ne {s s' : MachineState} {rd : Reg} {v : Word}
    (hr : ∀ r, s'.getReg r = if r = rd then v else s.getReg r) (r : Reg) (hne : r ≠ rd) :
    s'.getReg r = s.getReg r :=
  (hr r).trans (ite_eq_right_of_eq_false _ _ (eq_false hne))

private theorem of_not_eq_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

private theorem of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b
  · cases h
  · rfl

private theorem or_eq_zero_iff {a b : Word} : (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.1
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]; exact hi.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem xor_eq_zero_iff {a b : Word} : (a ^^^ b) = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, bne_eq_false_iff_eq] at hi
    exact hi
  · intro h; subst h; exact BitVec.xor_self

private theorem pos_of_ne_zero {w : Word} (h : w ≠ 0#64) : 1 ≤ w.toNat := by
  cases h0 : w.toNat with
  | zero => exact absurd (BitVec.eq_of_toNat_eq h0) h
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem costVec_le_add_le {c0 c1 c2 d1 d2 d : CostVec}
    (h1 : c1.le (c0 + d1)) (h2 : c2.le (c1 + d2)) (hd : (d1 + d2).le d) :
    c2.le (c0 + d) :=
  CostVec.le_trans h2 (CostVec.le_trans (CostVec.add_le_add h1 (CostVec.le_refl d2))
    (by rw [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl c0) hd))

private theorem costVec_le_of_eq_add {c0 c1 d1 d : CostVec}
    (h1 : c1 = c0 + d1) (hd : d1.le d) : c1.le (c0 + d) := by
  rw [h1]; exact CostVec.add_le_add (CostVec.le_refl c0) hd

private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

private theorem eval_lin_bound (m c n : Nat) :
    AxisBound.eval { linNum := m, linDen := 1, logMul := 0, quadMul := 0, constVal := c } n = m * n + c := by
  unfold AxisBound.eval
  rw [ceilDiv_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]

private theorem getD_eq {xs : List Word} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#64 = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt x.isLt

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))

private theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  have h1 : 8 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hk) (by decide)
  have h2 : IN_BASE.toNat + 8 * k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hk) _) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem out_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := by
  have h1 : 8 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hk) (by decide)
  have h2 : OUT_BASE.toNat + 8 * k < 2 ^ 64 :=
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
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) =
      decide (k < n) := by
  unfold BitVec.ult
  rw [ptr_toNat k hk, ptr_toNat n hn]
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

private theorem ule_refl (a : Word) : BitVec.ule a a = true :=
  decide_eq_true (Nat.le_refl a.toNat)

private theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))

private theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true :=
  decide_eq_true (Nat.le_of_lt (of_decide_eq_true h))

private theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true :=
  decide_eq_true (Nat.le_of_not_lt (of_decide_eq_false h))

private theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true :=
  decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hab) (of_decide_eq_true hbc))

private theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true :=
  decide_eq_true (Nat.lt_of_le_of_lt (of_decide_eq_true hab) (of_decide_eq_true hbc))

private def OutMatches (m : Word → BitVec 8) (start : Nat) (ws : List Word) : Prop :=
  ∀ j (hj : j < ws.length), readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (start + j))) = ws[j]'hj

private theorem outMatches_nil (m : Word → BitVec 8) (start : Nat) : OutMatches m start [] :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

private theorem outMatches_cons {m : Word → BitVec 8} {idx : Nat} {v : Word} {rest : List Word}
    (hbound : idx + 1 + rest.length ≤ MAX_ARRAY_LEN)
    (hrest : OutMatches m (idx + 1) rest) :
    OutMatches (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * idx)) v) idx (v :: rest) := by
  intro j hj
  cases j with
  | zero =>
    simp [Nat.add_zero]
  | succ j' =>
    have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
    have h1 := hrest j' hj'
    have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
    rw [heq]
    have houtBase : OUT_BASE.toNat = 0x40004000 := rfl
    have hmaxArr : MAX_ARRAY_LEN = 1024 := rfl
    have ha : (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ 2 ^ 64 := by
      rw [out_toNat idx (by omega), houtBase]; omega
    have hb : (OUT_BASE + BitVec.ofNat 64 (8 * ((idx + 1) + j'))).toNat + 8 ≤ 2 ^ 64 := by
      rw [out_toNat ((idx + 1) + j') (by omega), houtBase]; omega
    have hdisj : (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤
        (OUT_BASE + BitVec.ofNat 64 (8 * ((idx + 1) + j'))).toNat := by
      rw [out_toNat idx (by omega), out_toNat ((idx + 1) + j') (by omega)]; omega
    rw [readDword_writeDword_disjoint m _ _ v ha hb (Or.inl hdisj)]
    exact h1

private theorem readOutWords_of_outMatches {m : Word → BitVec 8} {ws : List Word}
    (h : OutMatches m 0 ws) :
    readOutWords m ws.length = ws := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    rw [readOutWords_getElem m ws.length i hi]
    simpa [Nat.zero_add] using h i hi
"""

LEAN_SECTION_2_TARGET = r"""
/-! ## Parametric Target Specification & Fast Extremum Correctness -/

private def extremumPureDef (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy) (budget : BudgetExpr) : PureSpecDef :=
  { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
    scalarCount := 0
    outWords    := 1
    outIsArray  := false
    requires    := []
    ensures     :=
      [ .cmp .lt (.outWord 0) (.arrLen 0),
        .forallR (.lit 0#64) (.arrLen 0)
          (.cmp .le
            (.arrElem 0 (if isMax then .bvar 0 else .outWord 0))
            (.arrElem 0 (if isMax then .outWord 0 else .bvar 0))) ]
    tie         := tie
    budget      := budget }

private def extremumSpec (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy) (budget : BudgetExpr) : WrelaSpec :=
  .pure (extremumPureDef isMax minLen maxLen tie budget)

private def extremumW7Instr (isMax isLarge : Bool) : Instr :=
  match isMax, isLarge with
  | false, false => .BGEU .x29 .x5 12#13
  | false, true  => .BLTU .x5 .x29 12#13
  | true,  false => .BGEU .x5 .x29 12#13
  | true,  true  => .BLTU .x29 .x5 12#13

private def extremumWords (isMax isLarge : Bool) : List InstWord :=
  [ 0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32,
    0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, encode (extremumW7Instr isMax isLarge),
    0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32,
    0x40a30533#32, 0x00355513#32, 0x00008067#32 ]

private def extremumBound : CostBound :=
  { alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
    mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private def extremumLe (isMax : Bool) (a b : Word) : Bool :=
  if isMax then BitVec.ule b a else BitVec.ule a b

private def extremumLt (isMax : Bool) (a b : Word) : Bool :=
  if isMax then BitVec.ult b a else BitVec.ult a b

private def extremumSkip (isMax isLarge : Bool) (cur best : Word) : Bool :=
  if isLarge then extremumLt isMax best cur else !(extremumLt isMax cur best)

private theorem extremumLe_refl (isMax : Bool) (a : Word) : extremumLe isMax a a = true := by
  cases isMax <;> exact ule_refl a

private theorem extremumLe_trans {isMax : Bool} {a b c : Word}
    (hab : extremumLe isMax a b = true) (hbc : extremumLe isMax b c = true) :
    extremumLe isMax a c = true := by
  cases isMax
  · exact ule_trans hab hbc
  · exact ule_trans hbc hab

private theorem extremumLe_of_lt {isMax : Bool} {a b : Word} (h : extremumLt isMax a b = true) :
    extremumLe isMax a b = true := by
  cases isMax <;> exact ule_of_ult h

private theorem extremumLe_of_not_lt {isMax : Bool} {a b : Word} (h : extremumLt isMax a b = false) :
    extremumLe isMax b a = true := by
  cases isMax <;> exact ule_of_not_ult h

private theorem extremumLt_of_lt_le {isMax : Bool} {a b c : Word}
    (hab : extremumLt isMax a b = true) (hbc : extremumLe isMax b c = true) :
    extremumLt isMax a c = true := by
  cases isMax
  · exact ult_of_ult_ule hab hbc
  · exact ult_of_ule_ult hbc hab

private theorem extremum_not_le_of_lt {isMax : Bool} {a b : Word}
    (hlt : extremumLt isMax a b = true) (hle : extremumLe isMax b a = true) : False := by
  cases isMax
  · exact Nat.not_lt_of_ge (of_decide_eq_true hle) (of_decide_eq_true hlt)
  · exact Nat.not_lt_of_ge (of_decide_eq_true hle) (of_decide_eq_true hlt)

private theorem extremum_withinBudget (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy)
    (budget : BudgetExpr)
    (hden : 1 ≤ budget.linDen)
    (hlin : 6 * budget.linDen ≤ budget.linNum)
    (hcon : 3 ≤ budget.constVal) :
    WithinBudget (extremumSpec isMax minLen maxLen tie budget) extremumBound := by
  have hpos : 0 < budget.linNum + budget.logMul + budget.quadMul + budget.constVal := by omega
  refine ⟨by decide, ⟨hden, hpos⟩, fun n _ _ => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, extremumPureDef, extremumBound, ceilDiv_one, Nat.zero_mul, Nat.add_zero]
  have hmul : (6 * n) * budget.linDen ≤ budget.linNum * n := by
    calc (6 * n) * budget.linDen = (6 * budget.linDen) * n := Nat.mul_right_comm 6 n budget.linDen
      _ ≤ budget.linNum * n := Nat.mul_le_mul_right n hlin
  have hdiv : 6 * n ≤ (budget.linNum * n) / budget.linDen :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  have hceil : (budget.linNum * n) / budget.linDen ≤ ceilDiv (budget.linNum * n) budget.linDen := by
    unfold ceilDiv
    have hne : (budget.linDen == 0) = false := beq_false_of_ne (by omega)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_le_div_right (by omega)
  omega

private theorem extremum_nonVacuous (isMax : Bool) (minLen maxLen : Nat)
    (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen) (hmax : maxLen ≤ MAX_ARRAY_LEN)
    (tie : TiePolicy) (budget : BudgetExpr) :
    NonVacuous (extremumSpec isMax minLen maxLen tie budget) := by
  apply Wrela.Semantics.pureSpecNonVacuous_of_witness _
    { arrays := [List.replicate minLen 0#64], scalars := [] }
  · refine ⟨by simp [extremumPureDef], by simp [extremumPureDef, MAX_ARRAY_LEN], fun _ => rfl, by simp [extremumPureDef], rfl, rfl, ?_, ?_, fun _ hp => by cases hp⟩
    · intro i hi _
      cases i with
      | zero =>
        change 1 ≤ minLen ∧ minLen ≤ (List.replicate minLen 0#64).length ∧
          (List.replicate minLen 0#64).length ≤ maxLen ∧ maxLen ≤ MAX_ARRAY_LEN
        rw [List.length_replicate]
        exact ⟨h1, Nat.le_refl _, hle, hmax⟩
      | succ _ => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, List.length_replicate]
      exact Nat.le_trans hle hmax
  · intro inp _
    refine ⟨[BitVec.ofNat 64 (inp.arrays.getD 0 []).length], rfl, fun hens => ?_⟩
    have hlt := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
    exact Nat.lt_irrefl _ (of_decide_eq_true hlt)

private theorem ext_fetch (isMax isLarge : Bool) (k : Nat) (w : InstWord) (i : Instr)
    (hk : (extremumWords isMax isLarge)[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE (extremumWords isMax isLarge) k hb, hk, hw]

private theorem ext_hcode0 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) CODE_BASE = some (encode (.LD .x5 .x10 0#12)) := ext_fetch _ _ 0 _ _ rfl rfl (by decide)
private theorem ext_hcode1 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 4#64) = some (encode (.ADDI .x6 .x10 0#12)) := ext_fetch _ _ 1 _ _ rfl rfl (by decide)
private theorem ext_hcode2 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 8#64) = some (encode (.SLLI .x11 .x11 3#6)) := ext_fetch _ _ 2 _ _ rfl rfl (by decide)
private theorem ext_hcode3 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 12#64) = some (encode (.ADD .x11 .x10 .x11)) := ext_fetch _ _ 3 _ _ rfl rfl (by decide)
private theorem ext_hcode4 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 16#64) = some (encode (.ADDI .x7 .x10 8#12)) := ext_fetch _ _ 4 _ _ rfl rfl (by decide)
private theorem ext_hcode5 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 20#64) = some (encode (.BGEU .x7 .x11 28#13)) := ext_fetch _ _ 5 _ _ rfl rfl (by decide)
private theorem ext_hcode6 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 24#64) = some (encode (.LD .x29 .x7 0#12)) := ext_fetch _ _ 6 _ _ rfl rfl (by decide)
private theorem ext_hcode7 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 28#64) = some (encode (extremumW7Instr isMax isLarge)) := by
  rw [loadWords_at CODE_BASE (extremumWords isMax isLarge) 7 (by decide)]; rfl
private theorem ext_hcode8 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 32#64) = some (encode (.ADDI .x5 .x29 0#12)) := ext_fetch _ _ 8 _ _ rfl rfl (by decide)
private theorem ext_hcode9 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 36#64) = some (encode (.ADDI .x6 .x7 0#12)) := ext_fetch _ _ 9 _ _ rfl rfl (by decide)
private theorem ext_hcode10 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 40#64) = some (encode (.ADDI .x7 .x7 8#12)) := ext_fetch _ _ 10 _ _ rfl rfl (by decide)
private theorem ext_hcode11 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 44#64) = some (encode (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)))) := ext_fetch _ _ 11 _ _ rfl rfl (by decide)
private theorem ext_hcode12 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 48#64) = some (encode (.SUB .x10 .x6 .x10)) := ext_fetch _ _ 12 _ _ rfl rfl (by decide)
private theorem ext_hcode13 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 52#64) = some (encode (.SRLI .x10 .x10 3#6)) := ext_fetch _ _ 13 _ _ rfl rfl (by decide)
private theorem ext_hcode14 (isMax isLarge : Bool) : loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + 56#64) = some (encode (.JALR .x0 .x1 0#12)) := ext_fetch _ _ 14 _ _ rfl rfl (by decide)

private theorem step_ext_w7 (isMax isLarge : Bool) (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE (extremumWords isMax isLarge))
    (hpc : s.pc = CODE_BASE + 28#64) :
    StepPC s
      (if extremumSkip isMax isLarge (s.getReg .x29) (s.getReg .x5) then CODE_BASE + 40#64 else CODE_BASE + 32#64)
      { branch := 1 } := by
  have hcode : s.code s.pc = some (encode (extremumW7Instr isMax isLarge)) := by
    rw [hsc, hpc]; exact ext_hcode7 isMax isLarge
  have ht : s.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hpc]; rfl
  have hf : s.pc + 4#64 = CODE_BASE + 32#64 := by rw [hpc]; rfl
  cases isMax <;> cases isLarge
  · have h := step_BGEU s .x29 .x5 12#13 hcode (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf] at h; exact mk_step_pc h
  · have h := step_BLTU s .x5 .x29 12#13 hcode (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf] at h; exact mk_step_pc h
  · have h := step_BGEU s .x5 .x29 12#13 hcode (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf] at h; exact mk_step_pc h
  · have h := step_BLTU s .x29 .x5 12#13 hcode (by decide) (fun _ => by rw [hpc]; rfl)
    rw [ht, hf] at h; exact mk_step_pc h
"""

LEAN_SECTION_2B_TARGET = r"""
private theorem ext_cost_step_add (r : Nat) :
    (({ alu := 3, mem := 1, branch := 2, mulDiv := 0 } : CostVec) +
     ({ alu := 3 * r, mem := r, branch := 2 * r, mulDiv := 0 } : CostVec)).le
    { alu := 3 * (r + 1), mem := r + 1, branch := 2 * (r + 1), mulDiv := 0 } :=
  ⟨Nat.le_of_eq (by change 3 + 3 * r = 3 * (r + 1); rw [Nat.mul_succ, Nat.add_comm]),
   Nat.le_of_eq (Nat.add_comm 1 r),
   Nat.le_of_eq (by change 2 + 2 * r = 2 * (r + 1); rw [Nat.mul_succ, Nat.add_comm]),
   Nat.le_refl 0⟩

private theorem ext_cost_fin_le (n : Nat) (h1 : 1 ≤ n) :
    (({ alu := 4, mem := 1, branch := 1, mulDiv := 0 } : CostVec) +
     ({ alu := 3 * (n - 1), mem := n - 1, branch := 2 * (n - 1), mulDiv := 0 } : CostVec) +
     ({ alu := 2, mem := 0, branch := 1, mulDiv := 0 } : CostVec)).le (extremumBound.eval n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 4 + 3 * (n - 1) + 2 ≤ AxisBound.eval { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 } n
    rw [eval_lin_bound]; omega
  · change 1 + (n - 1) + 0 ≤ AxisBound.eval { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } n
    rw [eval_lin_bound]; omega
  · change 1 + 2 * (n - 1) + 1 ≤ AxisBound.eval { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } n
    rw [eval_lin_bound]; omega
  · exact Nat.zero_le _

private inductive ExtEpiRes (s : MachineState) (bi : Nat) : Prop where
  | mk (s' : MachineState)
      (hrun : stepN 3 s = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = BitVec.ofNat 64 bi)
      (hcost : s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 })

private theorem extremum_epi (isMax isLarge : Bool) (s : MachineState) (bi : Nat)
    (hsc : s.code = loadWords CODE_BASE (extremumWords isMax isLarge))
    (hpc : s.pc = CODE_BASE + 48#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hbi : bi ≤ MAX_ARRAY_LEN) :
    ExtEpiRes s bi := by
  rcases mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact ext_hcode12 isMax isLarge)) with
    ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 52#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  rcases mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact ext_hcode13 isMax isLarge)) with
    ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + 56#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hx1' : s2.getReg .x1 = HALT_ADDR :=
    (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
  have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact ext_hcode14 isMax isLarge) (by rw [hx1']; rfl)
  rw [MachineState.setReg_x0] at hs3r
  rcases mk_step_pc hs3r with ⟨s3, hs3, hp3', _, _, hco3, hr3⟩
  refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
    by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
  have hx10_1 : s1.getReg .x10 = (IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE :=
    (reg_eq hr1).trans (by rw [hx6, hx10])
  have hx10_2 : s2.getReg .x10 = BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE) 3 :=
    (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  exact (hr3 .x10).trans (hx10_2.trans (epilogue_index_of_ptr bi hbi))

private def ExtStrict (isMax isLarge : Bool) (xs : List Word) (k bi : Nat) (hbi : bi < xs.length) : Prop :=
  (isLarge = false → ∀ (j : Nat) (hj : j < bi), extremumLt isMax (xs[bi]'hbi) (xs[j]'(Nat.lt_trans hj hbi)) = true) ∧
  (isLarge = true  → ∀ (j : Nat) (_ : j < k), bi < j → (hjx : j < xs.length) →
    extremumLt isMax (xs[bi]'hbi) (xs[j]'hjx) = true)

private inductive ExtJoinRes (isMax isLarge : Bool) (xs : List Word) (s : MachineState) (k : Nat) (hk : k < xs.length) : Prop where
  | mk (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (hbi1 : bi1 < k + 1) (hbi1_lt : bi1 < xs.length)
      (hrun : stepN st_mid s = some s_skip)
      (hpc : s_skip.pc = CODE_BASE + 40#64)
      (hcode : s_skip.code = loadWords CODE_BASE (extremumWords isMax isLarge))
      (hmem : s_skip.mem = initMemWords IN_BASE xs)
      (hx1 : s_skip.getReg .x1 = HALT_ADDR)
      (hx10 : s_skip.getReg .x10 = IN_BASE)
      (hx11 : s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
      (hx6 : s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1))
      (hx5 : s_skip.getReg .x5 = xs[bi1]'hbi1_lt)
      (hcost : s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }))
      (hle : ∀ (j : Nat) (hj : j < k + 1), extremumLe isMax (xs[bi1]'hbi1_lt) (xs[j]'(Nat.lt_of_lt_of_le hj hk)) = true)
      (hst : ExtStrict isMax isLarge xs (k + 1) bi1 hbi1_lt)

private theorem extremum_iter_join (isMax isLarge : Bool) (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN)
    (s : MachineState) (k bi : Nat) (hk : k < xs.length) (hbi : bi < k)
    (hsc : s.code = loadWords CODE_BASE (extremumWords isMax isLarge))
    (hsm : s.mem = initMemWords IN_BASE xs)
    (hpc : s.pc = CODE_BASE + 24#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx11 : s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
    (hx7 : s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hx5 : s.getReg .x5 = xs[bi]'(Nat.lt_trans hbi hk))
    (hinv_le : ∀ (j : Nat) (hj : j < k), extremumLe isMax (xs[bi]'(Nat.lt_trans hbi hk)) (xs[j]'(Nat.lt_trans hj hk)) = true)
    (hinv_st : ExtStrict isMax isLarge xs k bi (Nat.lt_trans hbi hk)) :
    ExtJoinRes isMax isLarge xs s k hk := by
  have hbi_lt : bi < xs.length := Nat.lt_trans hbi hk
  rcases mk_step_reg (by decide) (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact ext_hcode6 isMax isLarge)
    (by rw [hx7, add_zero_imm]; exact inBase_valid_dword k (Nat.lt_of_lt_of_le hk hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 28#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  have hcd1 : s1.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd1'.trans hsc
  have hm1 : s1.mem = initMemWords IN_BASE xs := hm1'.trans hsm
  have hx29 : s1.getReg .x29 = xs[k]'hk :=
    (reg_eq hr1).trans (by rw [hsm, hx7, add_zero_imm]; exact readDword_initPureMem xs k hk hmax)
  have hx5_1 : s1.getReg .x5 = xs[bi]'hbi_lt := (reg_ne hr1 .x5 (by decide)).trans hx5
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
  have hx10_1 : s1.getReg .x10 = IN_BASE := (reg_ne hr1 .x10 (by decide)).trans hx10
  have hx11_1 : s1.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := (reg_ne hr1 .x11 (by decide)).trans hx11
  have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) := (reg_ne hr1 .x7 (by decide)).trans hx7
  have hx6_1 : s1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) := (reg_ne hr1 .x6 (by decide)).trans hx6
  rcases step_ext_w7 isMax isLarge s1 hcd1 hp1 with ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  rw [hx29, hx5_1] at hp2'
  cases hcond : extremumSkip isMax isLarge (xs[k]'hk) (xs[bi]'hbi_lt) with
  | true =>
    have hp2 : s2.pc = CODE_BASE + 40#64 := hp2'.trans (by rw [hcond]; rfl)
    have hle_k : extremumLe isMax (xs[bi]'hbi_lt) (xs[k]'hk) = true := by
      cases isLarge
      · simp only [extremumSkip, Bool.false_eq_true, ↓reduceIte] at hcond
        exact extremumLe_of_not_lt (of_not_eq_true hcond)
      · simp only [extremumSkip, ↓reduceIte] at hcond
        exact extremumLe_of_lt hcond
    refine ⟨2, s2, bi, Nat.lt_succ_of_lt hbi, hbi_lt,
      by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
      hp2, hcd2'.trans hcd1, hm2'.trans hm1,
      (hr2 .x1).trans hx1_1, (hr2 .x10).trans hx10_1, (hr2 .x11).trans hx11_1,
      (hr2 .x7).trans hx7_1, (hr2 .x6).trans hx6_1, (hr2 .x5).trans hx5_1,
      costVec_le_of_eq_add (hco2.trans (by rw [hco1, CostVec.add_assoc])) ⟨by decide, by decide, by decide, by decide⟩,
      ?_, ?_⟩
    · intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk => exact hinv_le j hjk
      | inr hjeq => subst hjeq; exact hle_k
    · refine ⟨hinv_st.1, fun hl j hj hgt hjx => ?_⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk => exact hinv_st.2 hl j hjk hgt hjx
      | inr hjeq =>
        subst hjeq
        simp only [extremumSkip, hl, ↓reduceIte] at hcond
        exact hcond
  | false =>
    have hp2 : s2.pc = CODE_BASE + 32#64 := hp2'.trans (by rw [hcond]; rfl)
    have hcd2 : s2.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd2'.trans hcd1
    rcases mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2]; exact ext_hcode8 isMax isLarge)) with
      ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
    have hp3 : s3.pc = CODE_BASE + 36#64 := hp3'.trans (congrArg (· + 4#64) hp2)
    have hcd3 : s3.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd3'.trans hcd2
    rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact ext_hcode9 isMax isLarge)) with
      ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
    have hx7_3 : s3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) :=
      (reg_ne hr3 .x7 (by decide)).trans ((hr2 .x7).trans hx7_1)
    have hle_cur : extremumLe isMax (xs[k]'hk) (xs[bi]'hbi_lt) = true := by
      cases isLarge
      · simp only [extremumSkip, Bool.false_eq_true, ↓reduceIte] at hcond
        exact extremumLe_of_lt (of_not_eq_false hcond)
      · simp only [extremumSkip, ↓reduceIte] at hcond
        exact extremumLe_of_not_lt hcond
    refine ⟨4, s4, k, Nat.lt_succ_self k, hk,
      by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
      hp4'.trans (congrArg (· + 4#64) hp3), hcd4'.trans hcd3, hm4'.trans (hm3'.trans (hm2'.trans hm1)),
      (reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans hx1_1)),
      (reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans hx10_1)),
      (reg_ne hr4 .x11 (by decide)).trans ((reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans hx11_1)),
      (reg_ne hr4 .x7 (by decide)).trans hx7_3,
      (reg_eq hr4).trans (by rw [hx7_3, add_zero_imm]),
      (reg_ne hr4 .x5 (by decide)).trans ((reg_eq hr3).trans (by rw [(hr2 .x29).trans hx29, add_zero_imm])),
      costVec_le_of_eq_add (by rw [hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl) (CostVec.le_refl _),
      ?_, ?_⟩
    · intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk => exact extremumLe_trans hle_cur (hinv_le j hjk)
      | inr hjeq => subst hjeq; exact extremumLe_refl isMax _
    · refine ⟨fun hl j hj => ?_, fun _ j hj hgt _ => absurd hgt (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj))⟩
      simp only [extremumSkip, hl, Bool.false_eq_true, ↓reduceIte] at hcond
      exact extremumLt_of_lt_le (of_not_eq_false hcond) (hinv_le j hj)
"""

LEAN_SECTION_2C_TARGET = r"""
private inductive ExtLoopRes (isMax isLarge : Bool) (xs : List Word) (s : MachineState) (rem : Nat) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = CODE_BASE + 48#64)
      (hcode : s'.code = loadWords CODE_BASE (extremumWords isMax isLarge))
      (hx1 : s'.getReg .x1 = HALT_ADDR)
      (hx10 : s'.getReg .x10 = IN_BASE)
      (hcost : s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }))
      (bi' : Nat) (hbi' : bi' < xs.length)
      (hx6 : s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi'))
      (hle : ∀ (j : Nat) (hj : j < xs.length), extremumLe isMax (xs[bi']'hbi') (xs[j]'hj) = true)
      (hst : ExtStrict isMax isLarge xs xs.length bi' hbi')

private theorem extremum_loop (isMax isLarge : Bool) (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (hsum : k + rem = xs.length) (h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE (extremumWords isMax isLarge) →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      (hbi : bi < k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs[bi]'(Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum))) →
      (∀ (j : Nat) (hj : j < k), extremumLe isMax
        (xs[bi]'(Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum))))
        (xs[j]'(Nat.lt_trans hj (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum)))) = true) →
      ExtStrict isMax isLarge xs k bi (Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum))) →
      ExtLoopRes isMax isLarge xs s rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1r; exact absurd h1r (by decide)
  | succ rem' ih =>
    intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
    have hk_lt : k < xs.length := hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem')
    rcases extremum_iter_join isMax isLarge xs hmax s k bi hk_lt hbi hsc hsm hpc hx1 hx10 hx11 hx7 hx6 hx5 hinv_le hinv_st with
      ⟨st_mid, s_skip, bi1, hbi1, hbi1_lt, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
       hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩
    rcases mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact ext_hcode10 isMax isLarge)) with
      ⟨s_inc, hs_inc, hp_inc', hcd_inc', hm_inc', hco_inc, hr_inc⟩
    have hp_inc : s_inc.pc = CODE_BASE + 44#64 := hp_inc'.trans (congrArg (· + 4#64) hsk_pc)
    have hcd_inc : s_inc.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd_inc'.trans hsk_code
    have hx7_inc : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) :=
      (reg_eq hr_inc).trans (by rw [hsk_x7]; exact ptr_add8 k (Nat.lt_of_lt_of_le hk_lt hmax))
    have hx11_inc : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
      (reg_ne hr_inc .x11 (by decide)).trans hsk_x11
    rcases mk_step_pc
      (step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd_inc, hp_inc]; exact ext_hcode11 isMax isLarge)
        (by decide) (fun _ => by rw [hp_inc]; rfl)) with
      ⟨s_br, hs_br, hp_br', hcd_br', hm_br', hco_br, hr_br⟩
    have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
      rw [hx7_inc, hx11_inc]; exact ptr_ult_iff (k + 1) xs.length (Nat.le_trans hk_lt hmax) hmax
    have hrun_iter : stepN (st_mid + 2) s = some s_br :=
      stepN_trans hrun_mid (by rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero])
    have hcost_br : s_br.cost.le (s.cost + { alu := 3, mem := 1, branch := 2, mulDiv := 0 }) :=
      costVec_le_add_le hsk_cost
        (costVec_le_of_eq_add (hco_br.trans (by rw [hco_inc, CostVec.add_assoc])) (CostVec.le_refl _))
        (CostVec.le_refl _)
    cases rem' with
    | zero =>
      have hk1_eq : k + 1 = xs.length := hsum
      have hnotlt : ¬ (k + 1 < xs.length) := hk1_eq ▸ Nat.lt_irrefl _
      refine ⟨st_mid + 2, s_br, hrun_iter,
        by rw [hp_br', hult_br, decide_eq_false hnotlt, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hp_inc]; rfl,
        hcd_br'.trans hcd_inc,
        (hr_br .x1).trans ((reg_ne hr_inc .x1 (by decide)).trans hsk_x1),
        (hr_br .x10).trans ((reg_ne hr_inc .x10 (by decide)).trans hsk_x10),
        hcost_br, bi1, hbi1_lt,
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
          ((hr_br .x11).trans hx11_inc)
          ((hr_br .x7).trans hx7_inc)
          hbi1
          ((hr_br .x6).trans ((reg_ne hr_inc .x6 (by decide)).trans hsk_x6))
          ((hr_br .x5).trans ((reg_ne hr_inc .x5 (by decide)).trans hsk_x5))
          hinv1_le hinv1_st with
        ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩
      exact ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
        hend_pc, hend_code, hend_x1, hend_x10,
        costVec_le_add_le hcost_br hend_cost (ext_cost_step_add (rem'' + 1)),
        bi', hbi', hend_x6, hend_le, hend_st⟩

private inductive ExtProRes (isMax isLarge : Bool) (xs : List Word) (h1len : 1 ≤ xs.length) : Prop where
  | mk (p6 : MachineState)
      (hrun : stepN 6 (initPureState (extremumWords isMax isLarge) { arrays := [xs], scalars := [] }) = some p6)
      (hpc : p6.pc = if !decide (1 < xs.length) then CODE_BASE + 48#64 else CODE_BASE + 24#64)
      (hcode : p6.code = loadWords CODE_BASE (extremumWords isMax isLarge))
      (hmem : p6.mem = initMemWords IN_BASE xs)
      (hx1 : p6.getReg .x1 = HALT_ADDR)
      (hx10 : p6.getReg .x10 = IN_BASE)
      (hx11 : p6.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : p6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1))
      (hx6 : p6.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0))
      (hx5 : p6.getReg .x5 = xs[0]'h1len)
      (hcost : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 })

private theorem extremum_pro (isMax isLarge : Bool) (xs : List Word)
    (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ExtProRes isMax isLarge xs h1len := by
  let s0 := initPureState (extremumWords isMax isLarge) { arrays := [xs], scalars := [] }
  rcases mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by rw [initPureState_code, initPureState_pc]; exact ext_hcode0 isMax isLarge)
      (by rw [initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by decide))) with
    ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
  have hcd1 : p1.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd1'
  rcases mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact ext_hcode1 isMax isLarge)) with
    ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : p2.pc = CODE_BASE + 8#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hcd2 : p2.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact ext_hcode2 isMax isLarge)) with
    ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : p3.pc = CODE_BASE + 12#64 := hp3'.trans (congrArg (· + 4#64) hp2)
  have hcd3 : p3.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact ext_hcode3 isMax isLarge)) with
    ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : p4.pc = CODE_BASE + 16#64 := hp4'.trans (congrArg (· + 4#64) hp3)
  have hcd4 : p4.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact ext_hcode4 isMax isLarge)) with
    ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩
  have hp5 : p5.pc = CODE_BASE + 20#64 := hp5'.trans (congrArg (· + 4#64) hp4)
  have hcd5 : p5.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd5'.trans hcd4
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
  have hx5_1 : p1.getReg .x5 = xs[0]'h1len :=
    (reg_eq hr1).trans (by rw [hm0, initPureState_x10, add_zero_imm]; exact readDword_initPureMem xs 0 h1len hmax)
  have hx5_5 : p5.getReg .x5 = xs[0]'h1len :=
    (reg_ne hr5 .x5 (by decide)).trans ((reg_ne hr4 .x5 (by decide)).trans ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans hx5_1)))
  have hx6_2 : p2.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) :=
    (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  have hx6_5 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) :=
    (reg_ne hr5 .x6 (by decide)).trans ((reg_ne hr4 .x6 (by decide)).trans ((reg_ne hr3 .x6 (by decide)).trans hx6_2))
  rcases mk_step_pc
    (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact ext_hcode5 isMax isLarge) (by decide) (fun _ => by rw [hp5]; rfl)) with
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

private theorem extremum_totalCorrect (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy)
    (budget : BudgetExpr) :
    TotalCorrect (extremumSpec isMax minLen maxLen tie budget)
      (extremumWords isMax (tie == .largest)) extremumBound := by
  let isLarge := (tie == .largest)
  refine ⟨by decide, by unfold extremumWords MAX_CODE_WORDS; simp only [List.length_cons, List.length_nil]; decide, fun inp hdom => ?_⟩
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
        have hb0 := hbounds 0 (by simp [extremumPureDef]) (by simp)
        change 1 ≤ minLen ∧ minLen ≤ xs.length ∧ xs.length ≤ maxLen ∧ maxLen ≤ MAX_ARRAY_LEN at hb0
        have h1len : 1 ≤ xs.length := Nat.le_trans hb0.1 hb0.2.1
        have hmax : xs.length ≤ MAX_ARRAY_LEN := Nat.le_trans hb0.2.2.1 hb0.2.2.2
        have hrun_all : ∃ steps s_fin,
            stepN steps (initPureState (extremumWords isMax isLarge) { arrays := [xs], scalars := [] }) = some s_fin ∧
            s_fin.pc = HALT_ADDR ∧
            s_fin.cost.le (extremumBound.eval xs.length) ∧
            ∃ (hb : (s_fin.getReg .x10).toNat < xs.length),
              (∀ (j : Nat) (hj : j < xs.length), extremumLe isMax (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj) = true) ∧
              ExtStrict isMax isLarge xs xs.length (s_fin.getReg .x10).toNat hb := by
          rcases extremum_pro isMax isLarge xs h1len hmax with
            ⟨p6, hrun_pro, hp6, hcd6, hm6, hx1_6, hx10_6, hx11_6, hx7_6, hx6_6, hx5_6, hp6_c⟩
          by_cases h1lt : 1 < xs.length
          · have hrem_pos : 1 ≤ xs.length - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt h1lt)
            have hsum : 1 + (xs.length - 1) = xs.length := Nat.add_sub_cancel' h1len
            rcases extremum_loop isMax isLarge xs hmax (xs.length - 1) p6 1 0 hsum hrem_pos hcd6 hm6
                (by rw [hp6, decide_eq_true h1lt]; rfl) hx1_6 hx10_6 hx11_6 hx7_6 (by decide) hx6_6 hx5_6
                (fun j hj => by cases j with | zero => exact extremumLe_refl isMax _ | succ _ => exact absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero _))
                ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ j hj hgt _ => absurd hgt (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj))⟩ with
              ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, bi', hbi', hx6d, hled, hstd⟩
            rcases extremum_epi isMax isLarge sd bi' hcd hpd hx1d hx10d hx6d (Nat.le_trans (Nat.le_of_lt hbi') hmax) with
              ⟨s_fin, hre, hpf, hx10f, hcf⟩
            have hto : (s_fin.getReg .x10).toNat = bi' := hx10f ▸ bv64_toNat_ofNat_lt bi' (Nat.le_trans (Nat.le_of_lt hbi') hmax)
            refine ⟨(6 + stl) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf,
              CostVec.le_trans (by rw [hcf]; rw [hp6_c] at hcod; exact CostVec.add_le_add hcod (CostVec.le_refl _)) (ext_cost_fin_le xs.length h1len),
              hto.symm ▸ hbi', fun j hj => hto.symm ▸ hled j hj, hto.symm ▸ hstd⟩
          · have hlen1 : xs.length = 1 := Nat.le_antisymm (Nat.le_of_not_lt h1lt) h1len
            rcases extremum_epi isMax isLarge p6 0 hcd6 (by rw [hp6, decide_eq_false h1lt]; rfl) hx1_6 hx10_6 hx6_6 (by decide) with
              ⟨s_fin, hre, hpf, hx10f, hcf⟩
            have hto : (s_fin.getReg .x10).toNat = 0 := congrArg BitVec.toNat hx10f
            refine ⟨6 + 3, s_fin, stepN_trans hrun_pro hre, hpf,
              by rw [hcf, hp6_c, hlen1]; exact ⟨by decide, by decide, by decide, by decide⟩,
              hto.symm ▸ h1len,
              fun j hj => by have heq : j = 0 := Nat.lt_one_iff.mp (hlen1 ▸ hj); subst heq; simp only [hto]; exact extremumLe_refl isMax _,
              ⟨fun _ _ hj => absurd (hto ▸ hj) (Nat.not_lt_zero _),
               fun _ j _ hgt hjx => by omega⟩⟩
        rcases hrun_all with ⟨steps, s_fin, hrun, hpc, hcost, hb, hle, hst⟩
        refine ⟨steps, s_fin, hrun, hpc, hcost, ?_⟩
        have hens : denotePureEnsures (extremumPureDef isMax minLen maxLen tie budget) { arrays := [xs], scalars := [] } [s_fin.getReg .x10] := by
          refine ⟨rfl, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · show BitVec.ult (s_fin.getReg .x10) (BitVec.ofNat 64 xs.length) = true
            unfold BitVec.ult; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hb
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · intro j _ hjlt
              change j < (BitVec.ofNat 64 xs.length).toNat at hjlt
              rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
              have hle_j := hle j hjlt
              cases isMax
              · show BitVec.ule (xs.getD (s_fin.getReg .x10).toNat 0#64) (xs.getD (BitVec.ofNat 64 j).toNat 0#64) = true
                rw [bv64_toNat_ofNat_lt j (Nat.le_trans (Nat.le_of_lt hjlt) hmax), getD_eq hb, getD_eq hjlt]
                exact hle_j
              · show BitVec.ule (xs.getD (BitVec.ofNat 64 j).toNat 0#64) (xs.getD (s_fin.getReg .x10).toNat 0#64) = true
                rw [bv64_toNat_ofNat_lt j (Nat.le_trans (Nat.le_of_lt hjlt) hmax), getD_eq hjlt, getD_eq hb]
                exact hle_j
            · exact absurd hp'' List.not_mem_nil
        cases tie with
        | any => exact hens
        | smallest =>
          refine ⟨rfl, hens, fun v hv hens_v => ?_⟩
          change v.toNat < (s_fin.getReg .x10).toNat at hv
          have hvlt : v.toNat < xs.length := Nat.lt_trans hv hb
          have h2 := hens_v.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            change (s_fin.getReg .x10).toNat < (BitVec.ofNat 64 xs.length).toNat
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          have hle_v : extremumLe isMax (xs[v.toNat]'hvlt) (xs[(s_fin.getReg .x10).toNat]'hb) = true := by
            cases isMax
            · change BitVec.ule (xs.getD v.toNat 0#64) (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) = true at hbi_ev
              rw [bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax), getD_eq hvlt, getD_eq hb] at hbi_ev
              exact hbi_ev
            · change BitVec.ule (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) (xs.getD v.toNat 0#64) = true at hbi_ev
              rw [bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax), getD_eq hb, getD_eq hvlt] at hbi_ev
              exact hbi_ev
          exact extremum_not_le_of_lt (hst.1 rfl v.toNat hv) hle_v
        | largest =>
          refine ⟨rfl, hens, fun v hv hens_v => ?_⟩
          change (s_fin.getReg .x10).toNat < v.toNat at hv
          have h1 := hens_v.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
          change BitVec.ult v (BitVec.ofNat 64 xs.length) = true at h1
          unfold BitVec.ult at h1; rw [bv64_toNat_ofNat_lt xs.length hmax] at h1
          have hvlt : v.toNat < xs.length := of_decide_eq_true h1
          have h2 := hens_v.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            change (s_fin.getReg .x10).toNat < (BitVec.ofNat 64 xs.length).toNat
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          have hle_v : extremumLe isMax (xs[v.toNat]'hvlt) (xs[(s_fin.getReg .x10).toNat]'hb) = true := by
            cases isMax
            · change BitVec.ule (xs.getD v.toNat 0#64) (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) = true at hbi_ev
              rw [bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax), getD_eq hvlt, getD_eq hb] at hbi_ev
              exact hbi_ev
            · change BitVec.ule (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) (xs.getD v.toNat 0#64) = true at hbi_ev
              rw [bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax), getD_eq hb, getD_eq hvlt] at hbi_ev
              exact hbi_ev
          exact extremum_not_le_of_lt (hst.2 rfl v.toNat hvlt hv hvlt) hle_v
"""

LEAN_SECTION_3_WIRE_AND_COMB = r"""
/-! ## Wire-Format Decoders & Straight-Line Combinators for C.bin -/

private def extremumOutWire (isMax isLarge : Bool) : List Word :=
  let w7 : Word := BitVec.zeroExtend 64 (encode (extremumW7Instr isMax isLarge))
  [ 3#64, 1#64, 0#64, 0#64, 3#64,
    1#64, 1#64, 0#64, 0#64, 0#64,
    2#64, 1#64, 0#64, 0#64, 0#64,
    0#64, 1#64, 0#64, 0#64, 0#64,
    15#64,
    0x0005031300053283#64,
    0x00b505b300359593#64,
    0x00b3fe6300850393#64,
    0x0003be83#64 ||| (w7 <<< 32),
    0x00038313000e8293#64,
    0xfeb3e6e300838393#64,
    0x0035551340a30533#64,
    0x0000000000008067#64 ]

private theorem decodeCompilerOutWire_extremum (isMax isLarge : Bool) :
    decodeCompilerOutWire (extremumOutWire isMax isLarge) =
      some (extremumWords isMax isLarge, extremumBound) := by
  cases isMax <;> cases isLarge <;> rfl

private theorem list_cons_of_len {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ (a : α) (tl : List α), xs = a :: tl ∧ tl.length = n := by
  cases xs with
  | nil => exact absurd h (Nat.zero_ne_add_one n)
  | cons a tl => exact ⟨a, tl, rfl, Nat.succ.inj h⟩

private theorem list_nil_of_len {α : Type} {xs : List α} (h : xs.length = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => exact absurd h (Nat.succ_ne_zero _)

private theorem tie_of_le2 {w : Word} (h : w.toNat ≤ 2) :
    w = 0#64 ∨ w = 1#64 ∨ w = 2#64 := by
  have hn : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 := by omega
  rcases hn with h0 | h1 | h2
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h2))

private def tieOfWord (w : Word) : TiePolicy :=
  if w == 0#64 then .any else if w == 1#64 then .smallest else .largest

private theorem decExpr_lit (n : Nat) (v : Word) (r : List Word) :
    decodeWExprWirePrefix (n + 1) (0#64 :: v :: r) = some (.lit v, r) := by
  rw [decodeWExprWirePrefix]

private theorem decExpr_arrLen (n : Nat) (idx : Word) (r : List Word) :
    decodeWExprWirePrefix (n + 1) (2#64 :: idx :: r) = some (.arrLen idx.toNat, r) := by
  rw [decodeWExprWirePrefix]

private theorem decExpr_outWord (n : Nat) (idx : Word) (r : List Word) :
    decodeWExprWirePrefix (n + 1) (4#64 :: idx :: r) = some (.outWord idx.toNat, r) := by
  rw [decodeWExprWirePrefix]

private theorem decExpr_bvar (n : Nat) (d : Word) (r : List Word) :
    decodeWExprWirePrefix (n + 1) (7#64 :: d :: r) = some (.bvar d.toNat, r) := by
  rw [decodeWExprWirePrefix]

private theorem decExpr_arrElem (n : Nat) (arrIdx : Word) (r r1 : List Word) (e : WExpr)
    (h : decodeWExprWirePrefix n r = some (e, r1)) :
    decodeWExprWirePrefix (n + 1) (3#64 :: arrIdx :: r) = some (.arrElem arrIdx.toNat e, r1) := by
  rw [decodeWExprWirePrefix, h]

private theorem decPred_cmp (n : Nat) (opW : Word) (op : CmpOp) (r r1 r2 : List Word) (e1 e2 : WExpr)
    (hop : decodeCmpOpWire opW = some op)
    (h1 : decodeWExprWirePrefix n r = some (e1, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (e2, r2)) :
    decodeWPredWirePrefix (n + 1) (2#64 :: opW :: r) = some (.cmp op e1 e2, r2) := by
  rw [decodeWPredWirePrefix, hop]; dsimp only; rw [h1]; dsimp only; rw [h2]

private theorem decPred_forallR (n : Nat) (r r1 r2 r3 : List Word) (lo hi : WExpr) (body : WPred)
    (h1 : decodeWExprWirePrefix n r = some (lo, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (hi, r2))
    (h3 : decodeWPredWirePrefix n r2 = some (body, r3)) :
    decodeWPredWirePrefix (n + 1) (8#64 :: r) = some (.forallR lo hi body, r3) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

private theorem decodeEnsures_extremum (isMax : Bool) (fuel : Nat) (tail : List Word) :
    decodeCountedListWirePrefix (decodeWPredWirePrefix (fuel + 4))
      (2#64 :: 2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
       3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
       3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 :: tail) =
    some ([ .cmp .lt (.outWord 0) (.arrLen 0),
            .forallR (.lit 0#64) (.arrLen 0)
              (.cmp .le
                (.arrElem 0 (if isMax then .bvar 0 else .outWord 0))
                (.arrElem 0 (if isMax then .outWord 0 else .bvar 0))) ], tail) := by
  let rest2 : List Word :=
    8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
    3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
    3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 :: tail
  have hp1 : decodeWPredWirePrefix (fuel + 4)
      (2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: rest2) =
      some (.cmp .lt (.outWord 0) (.arrLen 0), rest2) :=
    decPred_cmp (fuel + 3) 2#64 .lt _ _ _ (.outWord 0) (.arrLen 0) rfl
      (decExpr_outWord (fuel + 2) 0#64 (2#64 :: 0#64 :: rest2))
      (decExpr_arrLen (fuel + 2) 0#64 rest2)
  have hp2 : decodeWPredWirePrefix (fuel + 4) rest2 =
      some (.forallR (.lit 0#64) (.arrLen 0)
        (.cmp .le
          (.arrElem 0 (if isMax then .bvar 0 else .outWord 0))
          (.arrElem 0 (if isMax then .outWord 0 else .bvar 0))), tail) := by
    dsimp only [rest2]
    cases isMax
    · exact decPred_forallR (fuel + 3) _ _ _ _ _ _ _
        (decExpr_lit (fuel + 2) 0#64 _)
        (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) 3#64 .le _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_outWord fuel 0#64 _))
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _)))
    · exact decPred_forallR (fuel + 3) _ _ _ _ _ _ _
        (decExpr_lit (fuel + 2) 0#64 _)
        (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) 3#64 .le _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_outWord fuel 0#64 _)))
  unfold decodeCountedListWirePrefix
  dsimp only
  have hlen_tail :
      (2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: rest2).length = 21 + tail.length := by
    simp only [rest2, List.length_cons]; omega
  change (if (2#64).toNat ≤ (2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: rest2).length then
    decodeListWirePrefix (decodeWPredWirePrefix (fuel + 4)) (2#64).toNat
      (2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: rest2) else none) = _
  rw [hlen_tail]
  have hle : (2#64).toNat ≤ 21 + tail.length := by change 2 ≤ 21 + tail.length; omega
  rw [ite_eq_left_iff.mpr (fun h => absurd hle h), show (2#64).toNat = 2 from rfl]
  rw [decodeListWirePrefix, hp1]; dsimp only
  rw [decodeListWirePrefix, hp2]; dsimp only
  rw [decodeListWirePrefix]

private theorem decodeSpecWire_pure_eq (rest : List Word) (d : PureSpecDef)
    (h : decodePureSpecDefWirePrefix (rest.length + 1) rest = some (d, [])) :
    decodeSpecWire (0#64 :: rest) = some (WrelaSpec.pure d) := by
  unfold decodeSpecWire decodeSpecWirePrefix
  change (match (match decodePureSpecDefWirePrefix (rest.length + 1) rest with
    | some (d, tail) => some (WrelaSpec.pure d, tail)
    | none => none) with | some (spec, []) => some spec | _ => none) = some (WrelaSpec.pure d)
  rw [h]

private theorem decodeSpecWire_extremum_raw (isMax : Bool)
    (w2 w3 w30 w31 w32 w33 w34 w35 : Word)
    (htie : w30.toNat ≤ 2) (hden : 1 ≤ w32.toNat) :
    decodeSpecWire
      [ 0#64, 1#64, w2, w3, 0#64, 1#64, 0#64, 0#64,
        2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35 ] =
      some (extremumSpec isMax w2.toNat w3.toNat (tieOfWord w30)
        { linNum := w31.toNat, linDen := w32.toNat,
          logMul := w33.toNat, quadMul := w34.toNat, constVal := w35.toNat }) := by
  apply decodeSpecWire_pure_eq
  have hlen36 : ([1#64, w2, w3, 0#64, 1#64, 0#64, 0#64,
        2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35]).length + 1 = 32 + 4 := by
    simp only [List.length_cons, List.length_nil]
  rw [hlen36]
  unfold decodePureSpecDefWirePrefix
  have hb : decodeCountedListWirePrefix decodeArrayBoundWirePrefix
      [1#64, w2, w3, 0#64, 1#64, 0#64, 0#64,
        2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35] =
      some ([{ minLen := w2.toNat, maxLen := w3.toNat }],
        [0#64, 1#64, 0#64, 0#64,
        2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35]) := by
    unfold decodeCountedListWirePrefix; dsimp only
    have hlen34 : ([w2, w3, 0#64, 1#64, 0#64, 0#64,
        2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35]).length = 34 := by
      simp only [List.length_cons, List.length_nil]
    rw [hlen34]
    have hle : (1#64).toNat ≤ 34 := by decide
    rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
    rfl
  have hreq : decodeCountedListWirePrefix (decodeWPredWirePrefix (32 + 4))
      [0#64, 2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35] =
      some ([], [2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        w30, w31, w32, w33, w34, w35]) := by
    unfold decodeCountedListWirePrefix; dsimp only
    rw [show (0#64).toNat = 0 from rfl, ite_eq_left_iff.mpr (fun h => absurd (Nat.zero_le _) h)]
    rfl
  have hens := decodeEnsures_extremum isMax 32 [w30, w31, w32, w33, w34, w35]
  have hbud : decodeBudgetExprWirePrefix [w31, w32, w33, w34, w35] =
      some ({ linNum := w31.toNat, linDen := w32.toNat,
              logMul := w33.toNat, quadMul := w34.toNat, constVal := w35.toNat }, []) := by
    unfold decodeBudgetExprWirePrefix; dsimp only
    rw [ite_eq_left_iff.mpr (fun h => absurd hden h)]
  rw [hb]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  rw [hreq]; dsimp only
  rw [hens]; dsimp only
  rcases tie_of_le2 htie with rfl | rfl | rfl
  · rw [show decodeTiePolicyWire 0#64 = some .any from rfl]; dsimp only; rw [hbud]; rfl
  · rw [show decodeTiePolicyWire 1#64 = some .smallest from rfl]; dsimp only; rw [hbud]; rfl
  · rw [show decodeTiePolicyWire 2#64 = some .largest from rfl]; dsimp only; rw [hbud]; rfl

private theorem decodeSpecWire_extremum (payload : List Word) (isMax : Bool)
    (hlen : payload.length = 36)
    (h0 : payload[0]'(by omega) = 0#64) (h1 : payload[1]'(by omega) = 1#64)
    (h4 : payload[4]'(by omega) = 0#64) (h5 : payload[5]'(by omega) = 1#64)
    (h6 : payload[6]'(by omega) = 0#64) (h7 : payload[7]'(by omega) = 0#64)
    (h8 : payload[8]'(by omega) = 2#64) (h9 : payload[9]'(by omega) = 2#64)
    (h10 : payload[10]'(by omega) = 2#64) (h11 : payload[11]'(by omega) = 4#64)
    (h12 : payload[12]'(by omega) = 0#64) (h13 : payload[13]'(by omega) = 2#64)
    (h14 : payload[14]'(by omega) = 0#64) (h15 : payload[15]'(by omega) = 8#64)
    (h16 : payload[16]'(by omega) = 0#64) (h17 : payload[17]'(by omega) = 0#64)
    (h18 : payload[18]'(by omega) = 2#64) (h19 : payload[19]'(by omega) = 0#64)
    (h20 : payload[20]'(by omega) = 2#64) (h21 : payload[21]'(by omega) = 3#64)
    (h22 : payload[22]'(by omega) = 3#64) (h23 : payload[23]'(by omega) = 0#64)
    (h24 : payload[24]'(by omega) = if isMax then 7#64 else 4#64)
    (h25 : payload[25]'(by omega) = 0#64) (h26 : payload[26]'(by omega) = 3#64)
    (h27 : payload[27]'(by omega) = 0#64)
    (h28 : payload[28]'(by omega) = if isMax then 4#64 else 7#64)
    (h29 : payload[29]'(by omega) = 0#64)
    (htie : (payload[30]'(by omega)).toNat ≤ 2)
    (hden : 1 ≤ (payload[32]'(by omega)).toNat) :
    decodeSpecWire payload =
      some (extremumSpec isMax (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat
        (tieOfWord (payload[30]'(by omega)))
        { linNum := (payload[31]'(by omega)).toNat, linDen := (payload[32]'(by omega)).toNat,
          logMul := (payload[33]'(by omega)).toNat, quadMul := (payload[34]'(by omega)).toNat,
          constVal := (payload[35]'(by omega)).toNat }) := by
  have hlist : payload =
      [ 0#64, 1#64, payload[2]'(by omega), payload[3]'(by omega), 0#64, 1#64, 0#64, 0#64,
        2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
        8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
        3#64, 0#64, if isMax then 7#64 else 4#64, 0#64,
        3#64, 0#64, if isMax then 4#64 else 7#64, 0#64,
        payload[30]'(by omega), payload[31]'(by omega), payload[32]'(by omega),
        payload[33]'(by omega), payload[34]'(by omega), payload[35]'(by omega) ] := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 _
    match i with
    | 0 => exact h0 | 1 => exact h1 | 2 => rfl | 3 => rfl
    | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
    | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
    | 12 => exact h12 | 13 => exact h13 | 14 => exact h14 | 15 => exact h15
    | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
    | 20 => exact h20 | 21 => exact h21 | 22 => exact h22 | 23 => exact h23
    | 24 => exact h24 | 25 => exact h25 | 26 => exact h26 | 27 => exact h27
    | 28 => exact h28 | 29 => exact h29 | 30 => rfl | 31 => rfl
    | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl
    | i + 36 => omega
  exact (congrArg decodeSpecWire hlist).trans (decodeSpecWire_extremum_raw isMax _ _ _ _ _ _ _ _ htie hden)
"""

LEAN_SECTION_4_COMBINATORS = r"""
/-! ## Modular O(1) Execution Combinators for C.bin -/

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : compilerWords[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE compilerWords k hb, hk, hw]

private inductive HaltErr (s : MachineState) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 }))

private inductive CheckState (payload : List Word) (s0 : MachineState)
    (pcOff : Nat) (costAcc : CostVec) (P : Prop) : Prop where
  | mk (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
      (hcode : s.code = loadWords CODE_BASE compilerWords)
      (hmem : s.mem = initMemWords IN_BASE payload)
      (hx1 : s.getReg .x1 = HALT_ADDR)
      (hx10 : s.getReg .x10 = IN_BASE)
      (hx11 : s.getReg .x11 = BitVec.ofNat 64 payload.length)
      (hx16 : s.getReg .x16 = OUT_BASE)
      (hcost : s.cost = costAcc)
      (hacc : s.getReg .x5 = 0#64 ↔ P)

private theorem exec_check_zero {payload : List Word} {s0 : MachineState}
    {pcOff k : Nat} {costAcc : CostVec} {P : Prop}
    (hst : CheckState payload s0 pcOff costAcc P)
    (hk : k < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.LD .x6 .x10 (BitVec.ofNat 12 (8 * k)))))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) =
      some (encode (.OR .x5 .x5 .x6)))
    (hpc1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hpc2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) :
    CheckState payload s0 (pcOff + 2) (costAcc + { alu := 1, mem := 1, branch := 0, mulDiv := 0 })
      (P ∧ payload[k]'hk = 0#64) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hmem, hx1, hx10, hx11, hx16, hcost, hacc⟩
  have haddr : s.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) = IN_BASE + BitVec.ofNat 64 (8 * k) := by
    rw [hx10, himm]
  rcases mk_step_reg (by decide)
    (step_LD s .x6 .x10 (BitVec.ofNat 12 (8 * k)) (by rw [hcode, hpc]; exact hc0)
      (by rw [haddr]; exact inBase_valid_dword k (Nat.lt_of_lt_of_le hk hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [hp1', hpc, hpc1]
  have hcd1 : s1.code = loadWords CODE_BASE compilerWords := hcd1'.trans hcode
  have hx6 : s1.getReg .x6 = payload[k]'hk :=
    (reg_eq hr1).trans (by rw [hmem, haddr]; exact readDword_initPureMem payload k hk hmax)
  have hx5_1 : s1.getReg .x5 = s.getReg .x5 := reg_ne hr1 .x5 (by decide)
  rcases mk_step_reg (by decide)
    (step_OR s1 .x5 .x5 .x6 (by rw [hcd1, hp1]; exact hc1)) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  refine ⟨st + 2, s2,
    stepN_trans hrun (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]),
    by rw [hp2', hp1, hpc2], hcd2'.trans hcd1, hm2'.trans (hm1'.trans hmem),
    (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1),
    (reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10),
    (reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11),
    (reg_ne hr2 .x16 (by decide)).trans ((reg_ne hr1 .x16 (by decide)).trans hx16),
    by rw [hco2, hco1, hcost, CostVec.add_assoc]; rfl, ?_⟩
  rw [reg_eq hr2, hx5_1, hx6, or_eq_zero_iff, hacc]

private theorem exec_check_const {payload : List Word} {s0 : MachineState}
    {pcOff k : Nat} {imm : BitVec 12} {costAcc : CostVec} {P : Prop}
    (hst : CheckState payload s0 pcOff costAcc P)
    (hk : k < payload.length) (hmax : payload.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) = BitVec.ofNat 64 (8 * k))
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.LD .x6 .x10 (BitVec.ofNat 12 (8 * k)))))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) =
      some (encode (.XORI .x6 .x6 imm)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) =
      some (encode (.OR .x5 .x5 .x6)))
    (hpc1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hpc2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hpc3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) :
    CheckState payload s0 (pcOff + 3) (costAcc + { alu := 2, mem := 1, branch := 0, mulDiv := 0 })
      (P ∧ payload[k]'hk = BitVec.signExtend 64 imm) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hmem, hx1, hx10, hx11, hx16, hcost, hacc⟩
  have haddr : s.getReg .x10 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * k)) = IN_BASE + BitVec.ofNat 64 (8 * k) := by
    rw [hx10, himm]
  rcases mk_step_reg (by decide)
    (step_LD s .x6 .x10 (BitVec.ofNat 12 (8 * k)) (by rw [hcode, hpc]; exact hc0)
      (by rw [haddr]; exact inBase_valid_dword k (Nat.lt_of_lt_of_le hk hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [hp1', hpc, hpc1]
  have hcd1 : s1.code = loadWords CODE_BASE compilerWords := hcd1'.trans hcode
  have hx6_1 : s1.getReg .x6 = payload[k]'hk :=
    (reg_eq hr1).trans (by rw [hmem, haddr]; exact readDword_initPureMem payload k hk hmax)
  rcases mk_step_reg (by decide)
    (step_XORI s1 .x6 .x6 imm (by rw [hcd1, hp1]; exact hc1)) with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [hp2', hp1, hpc2]
  have hcd2 : s2.code = loadWords CODE_BASE compilerWords := hcd2'.trans hcd1
  have hx6_2 : s2.getReg .x6 = (payload[k]'hk) ^^^ BitVec.signExtend 64 imm :=
    (reg_eq hr2).trans (by rw [hx6_1])
  have hx5_2 : s2.getReg .x5 = s.getReg .x5 :=
    (reg_ne hr2 .x5 (by decide)).trans (reg_ne hr1 .x5 (by decide))
  rcases mk_step_reg (by decide)
    (step_OR s2 .x5 .x5 .x6 (by rw [hcd2, hp2]; exact hc2)) with
    ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
  refine ⟨st + 3, s3,
    stepN_trans hrun (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]),
    by rw [hp3', hp2, hpc3], hcd3'.trans hcd2, hm3'.trans (hm2'.trans (hm1'.trans hmem)),
    (reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)),
    (reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)),
    (reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)),
    (reg_ne hr3 .x16 (by decide)).trans ((reg_ne hr2 .x16 (by decide)).trans ((reg_ne hr1 .x16 (by decide)).trans hx16)),
    by rw [hco3, hco2, hco1, hcost, CostVec.add_assoc, CostVec.add_assoc]; rfl, ?_⟩
  rw [reg_eq hr3, hx5_2, hx6_2, or_eq_zero_iff, hacc, xor_eq_zero_iff]

private inductive EmitState (s0 : MachineState) (w18 : Word)
    (pcOff slot : Nat) (costAcc : CostVec) (ws : List Word) : Prop where
  | mk (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
      (hcode : s.code = loadWords CODE_BASE compilerWords)
      (hx1 : s.getReg .x1 = HALT_ADDR)
      (hx16 : s.getReg .x16 = OUT_BASE)
      (hx18 : s.getReg .x18 = w18)
      (hcost : s.cost = costAcc)
      (hout : OutMatches s.mem slot ws)

private theorem exec_emit_pair {s0 : MachineState} {w18 : Word}
    {pcOff slot : Nat} {costAcc : CostVec} {ws : List Word}
    {h0 h1 : BitVec 20} {l0 l1 : BitVec 12} {packed : Word}
    (hst : EmitState s0 w18 pcOff (slot + 1) costAcc ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hval : ((immU64 h0 + BitVec.signExtend 64 l0) ||| ((immU64 h1 + BitVec.signExtend 64 l1) <<< 32)) = packed)
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.LUI .x6 h1)))
    (hc3 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) = some (encode (.ADDI .x6 .x6 l1)))
    (hc4 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4))) = some (encode (.SLLI .x6 .x6 32#6)))
    (hc5 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5))) = some (encode (.OR .x5 .x5 .x6)))
    (hc6 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (hp4 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)))
    (hp5 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)))
    (hp6 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)))
    (hp7 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 7))) :
    EmitState s0 w18 (pcOff + 7) slot (costAcc + { alu := 6, mem := 1, branch := 0, mulDiv := 0 }) (packed :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_LUI s2 .x6 h1 (by rw [h2c', h2p']; exact hc2)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) := by rw [h3p, h2p', hp3]
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 l1 (by rw [h3c', h3p']; exact hc3)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) := by rw [h4p, h3p', hp4]
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  rcases mk_step_reg (by decide) (step_SLLI s4 .x6 .x6 32#6 (by rw [h4c', h4p']; exact hc4)) with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5)) := by rw [h5p, h4p', hp5]
  have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
  rcases mk_step_reg (by decide) (step_OR s5 .x5 .x5 .x6 (by rw [h5c', h5p']; exact hc5)) with ⟨s6, hs6, h6p, h6c, h6m, h6co, h6r⟩
  have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 6)) := by rw [h6p, h5p', hp6]
  have h6c' : s6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
  have hx16_6 : s6.getReg .x16 = OUT_BASE :=
    (reg_ne h6r .x16 (by decide)).trans ((reg_ne h5r .x16 (by decide)).trans ((reg_ne h4r .x16 (by decide)).trans
      ((reg_ne h3r .x16 (by decide)).trans ((reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)))))
  have hx5_2 : s2.getReg .x5 = immU64 h0 + BitVec.signExtend 64 l0 :=
    (reg_eq h2r).trans (by rw [reg_eq h1r])
  have hx5_5 : s5.getReg .x5 = immU64 h0 + BitVec.signExtend 64 l0 :=
    (reg_ne h5r .x5 (by decide)).trans ((reg_ne h4r .x5 (by decide)).trans ((reg_ne h3r .x5 (by decide)).trans hx5_2))
  have hx6_5 : s5.getReg .x6 = (immU64 h1 + BitVec.signExtend 64 l1) <<< 32 :=
    (reg_eq h5r).trans (by rw [reg_eq h4r, reg_eq h3r]; rfl)
  have hx5_6 : s6.getReg .x5 = packed := (reg_eq h6r).trans (by rw [hx5_5, hx6_5, hval])
  have haddr : s6.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by
    rw [hx16_6, himm]
  rcases mk_step_mem
    (step_SD s6 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h6c', h6p']; exact hc6)
      (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with
    ⟨s7, hs7, h7p, h7c, h7m, h7co, h7r⟩
  have hm6 : s6.mem = s.mem := h6m.trans (h5m.trans (h4m.trans (h3m.trans (h2m.trans h1m))))
  refine ⟨st + 7, s7,
    stepN_trans hrun (by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
      stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]),
    by rw [h7p, h6p', hp7], h7c.trans h6c',
    (h7r .x1).trans ((reg_ne h6r .x1 (by decide)).trans ((reg_ne h5r .x1 (by decide)).trans
      ((reg_ne h4r .x1 (by decide)).trans ((reg_ne h3r .x1 (by decide)).trans ((reg_ne h2r .x1 (by decide)).trans
        ((reg_ne h1r .x1 (by decide)).trans hx1)))))),
    (h7r .x16).trans hx16_6,
    (h7r .x18).trans ((reg_ne h6r .x18 (by decide)).trans ((reg_ne h5r .x18 (by decide)).trans
      ((reg_ne h4r .x18 (by decide)).trans ((reg_ne h3r .x18 (by decide)).trans ((reg_ne h2r .x18 (by decide)).trans
        ((reg_ne h1r .x18 (by decide)).trans hx18)))))),
    by rw [h7co, h6co, h5co, h4co, h3co, h2co, h1co, hcost, CostVec.add_assoc, CostVec.add_assoc,
      CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl, ?_⟩
  rw [h7m, hm6, haddr, hx5_6]
  exact outMatches_cons hbound hout
"""

LEAN_SECTION_4B_COMBINATORS = r"""
private theorem exec_emit_solo {s0 : MachineState} {w18 : Word}
    {pcOff slot : Nat} {costAcc : CostVec} {ws : List Word}
    {h0 : BitVec 20} {l0 : BitVec 12} {val : Word}
    (hst : EmitState s0 w18 pcOff (slot + 1) costAcc ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hval : immU64 h0 + BitVec.signExtend 64 l0 = val)
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) :
    EmitState s0 w18 (pcOff + 3) slot (costAcc + { alu := 2, mem := 1, branch := 0, mulDiv := 0 }) (val :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  have hx16_2 : s2.getReg .x16 = OUT_BASE := (reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)
  have hx5_2 : s2.getReg .x5 = val := (reg_eq h2r).trans (by rw [reg_eq h1r, hval])
  have haddr : s2.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by
    rw [hx16_2, himm]
  rcases mk_step_mem
    (step_SD s2 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h2c', h2p']; exact hc2)
      (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with
    ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  refine ⟨st + 3, s3,
    stepN_trans hrun (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]),
    by rw [h3p, h2p', hp3], h3c.trans h2c',
    (h3r .x1).trans ((reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hx1)),
    (h3r .x16).trans hx16_2,
    (h3r .x18).trans ((reg_ne h2r .x18 (by decide)).trans ((reg_ne h1r .x18 (by decide)).trans hx18)),
    by rw [h3co, h2co, h1co, hcost, CostVec.add_assoc, CostVec.add_assoc]; rfl, ?_⟩
  rw [h3m, h2m.trans h1m, haddr, hx5_2]
  exact outMatches_cons hbound hout

private theorem exec_emit_var_hi {s0 : MachineState} {w18 : Word}
    {pcOff slot : Nat} {costAcc : CostVec} {ws : List Word}
    {h0 : BitVec 20} {l0 : BitVec 12} {loVal : Word}
    (hst : EmitState s0 w18 pcOff (slot + 1) costAcc ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hval : immU64 h0 + BitVec.signExtend 64 l0 = loVal)
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) = some (encode (.LUI .x5 h0)))
    (hc1 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) = some (encode (.ADDI .x5 .x5 l0)))
    (hc2 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2))) = some (encode (.SLLI .x6 .x18 32#6)))
    (hc3 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3))) = some (encode (.OR .x5 .x5 .x6)))
    (hc4 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4))) = some (encode (.SD .x16 .x5 (BitVec.ofNat 12 (8 * slot)))))
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)))
    (hp2 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)))
    (hp3 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)))
    (hp4 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)))
    (hp5 : CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 5))) :
    EmitState s0 w18 (pcOff + 5) slot (costAcc + { alu := 4, mem := 1, branch := 0, mulDiv := 0 })
      ((loVal ||| (w18 <<< 32)) :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx18, hcost, hout⟩
  rcases mk_step_reg (by decide) (step_LUI s .x5 h0 (by rw [hcode, hpc]; exact hc0)) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1)) := by rw [h1p, hpc, hp1]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hcode
  rcases mk_step_reg (by decide) (step_ADDI s1 .x5 .x5 l0 (by rw [h1c', h1p']; exact hc1)) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 2)) := by rw [h2p, h1p', hp2]
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_SLLI s2 .x6 .x18 32#6 (by rw [h2c', h2p']; exact hc2)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 3)) := by rw [h3p, h2p', hp3]
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_OR s3 .x5 .x5 .x6 (by rw [h3c', h3p']; exact hc3)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 4)) := by rw [h4p, h3p', hp4]
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  have hx16_4 : s4.getReg .x16 = OUT_BASE :=
    (reg_ne h4r .x16 (by decide)).trans ((reg_ne h3r .x16 (by decide)).trans ((reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)))
  have hx18_2 : s2.getReg .x18 = w18 := (reg_ne h2r .x18 (by decide)).trans ((reg_ne h1r .x18 (by decide)).trans hx18)
  have hx5_3 : s3.getReg .x5 = loVal := (reg_ne h3r .x5 (by decide)).trans ((reg_eq h2r).trans (by rw [reg_eq h1r, hval]))
  have hx6_3 : s3.getReg .x6 = w18 <<< 32 := (reg_eq h3r).trans (by rw [hx18_2]; rfl)
  have hx5_4 : s4.getReg .x5 = loVal ||| (w18 <<< 32) := (reg_eq h4r).trans (by rw [hx5_3, hx6_3])
  have haddr : s4.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by
    rw [hx16_4, himm]
  rcases mk_step_mem
    (step_SD s4 .x16 .x5 (BitVec.ofNat 12 (8 * slot)) (by rw [h4c', h4p']; exact hc4)
      (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with
    ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
  refine ⟨st + 5, s5,
    stepN_trans hrun (by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]),
    by rw [h5p, h4p', hp5], h5c.trans h4c',
    (h5r .x1).trans ((reg_ne h4r .x1 (by decide)).trans ((reg_ne h3r .x1 (by decide)).trans ((reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hx1)))),
    (h5r .x16).trans hx16_4,
    (h5r .x18).trans ((reg_ne h4r .x18 (by decide)).trans ((reg_ne h3r .x18 (by decide)).trans hx18_2)),
    by rw [h5co, h4co, h3co, h2co, h1co, hcost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl, ?_⟩
  rw [h5m, h4m.trans (h3m.trans (h2m.trans h1m)), haddr, hx5_4]
  exact outMatches_cons hbound hout

private inductive CostEmitState (s0 : MachineState)
    (pcOff slot : Nat) (costAcc : CostVec) (ws : List Word) : Prop where
  | mk (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * pcOff))
      (hcode : s.code = loadWords CODE_BASE compilerWords)
      (hx1 : s.getReg .x1 = HALT_ADDR)
      (hx16 : s.getReg .x16 = OUT_BASE)
      (hx5 : s.getReg .x5 = 1#64)
      (hx6 : s.getReg .x6 = 2#64)
      (hx7 : s.getReg .x7 = 3#64)
      (hcost : s.cost = costAcc)
      (hout : OutMatches s.mem slot ws)

private theorem exec_cost_sd {s0 : MachineState} {pcOff slot : Nat} {costAcc : CostVec} {ws : List Word}
    (rs2 : Reg) (val : Word)
    (hst : CostEmitState s0 pcOff (slot + 1) costAcc ws)
    (hbound : slot + 1 + ws.length ≤ MAX_ARRAY_LEN)
    (himm : BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = BitVec.ofNat 64 (8 * slot))
    (hval : ∀ s : MachineState, s.getReg .x5 = 1#64 → s.getReg .x6 = 2#64 → s.getReg .x7 = 3#64 → s.getReg rs2 = val)
    (hc0 : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * pcOff)) =
      some (encode (.SD .x16 rs2 (BitVec.ofNat 12 (8 * slot)))))
    (hp1 : CODE_BASE + BitVec.ofNat 64 (4 * pcOff) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (pcOff + 1))) :
    CostEmitState s0 (pcOff + 1) slot (costAcc + { alu := 0, mem := 1, branch := 0, mulDiv := 0 }) (val :: ws) := by
  rcases hst with ⟨st, s, hrun, hpc, hcode, hx1, hx16, hx5, hx6, hx7, hcost, hout⟩
  have haddr : s.getReg .x16 + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * slot)) = OUT_BASE + BitVec.ofNat 64 (8 * slot) := by
    rw [hx16, himm]
  rcases mk_step_mem
    (step_SD s .x16 rs2 (BitVec.ofNat 12 (8 * slot)) (by rw [hcode, hpc]; exact hc0)
      (by rw [haddr]; exact outBase_valid_dword slot (by omega))) with
    ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  refine ⟨st + 1, s1, stepN_trans hrun (by rw [stepN_cons 0 s s1 hs1, stepN_zero]),
    by rw [h1p, hpc, hp1], h1c.trans hcode, (h1r .x1).trans hx1, (h1r .x16).trans hx16,
    (h1r .x5).trans hx5, (h1r .x6).trans hx6, (h1r .x7).trans hx7,
    by rw [h1co, hcost], ?_⟩
  rw [h1m, haddr, hval s hx5 hx6 hx7]
  exact outMatches_cons hbound hout
"""


def emit_hcodes(instrs: List[AsmInstr]) -> str:
    lines = ["/-! ## Instruction Fetch Table -/"]
    for idx, ins in enumerate(instrs):
        pc_expr = "CODE_BASE" if idx == 0 else f"(CODE_BASE + BitVec.ofNat 64 (4 * {idx}))"
        if idx == 0:
            lines.append(
                f"private theorem hc{idx} : loadWords CODE_BASE compilerWords (CODE_BASE + BitVec.ofNat 64 (4 * 0)) = "
                f"some (encode ({ins.lean})) := fetch_at 0 _ _ rfl rfl (by decide)"
            )
        else:
            lines.append(
                f"private theorem hc{idx} : loadWords CODE_BASE compilerWords {pc_expr} = "
                f"some (encode ({ins.lean})) := fetch_at {idx} _ _ rfl rfl (by decide)"
            )
    return "\n".join(lines) + "\n"


def emit_check_ast_theorems(asm: Assembler) -> str:
    pc_ast = asm.labels["check_ast"]
    pc_bounds = asm.labels["check_bounds"]
    pc_err = asm.labels["err"]

    # Build the exact chain of CheckState transitions across FIXED_WIRE_CHECKS
    # Split into two halves (13 + 13) to keep elaboration instant.
    cur_pc = pc_ast + 1  # after ADDI x5, x0, 0
    alu_acc = 1
    mem_acc = 0

    def gen_half(name: str, items: List[Tuple[int, int]], start_pc: int, prev_prop: str, prev_cost: Tuple[int, int]) -> Tuple[str, int, str, Tuple[int, int]]:
        pc = start_pc
        alu, mem = prev_cost
        prop_parts = [prev_prop]
        body_lines = []
        step_i = 0
        for idx, val in items:
            prev_var = "hst" if step_i == 0 else f"h{step_i - 1}"
            cur_var = f"h{step_i}"
            if val == 0:
                body_lines.append(
                    f"  have {cur_var} := exec_check_zero {prev_var} (k := {idx}) (by omega) hmax rfl hc{pc} hc{pc + 1} rfl rfl"
                )
                pc += 2
                alu += 1
                mem += 1
                prop_parts.append(f"payload[{idx}]'(by omega) = 0#64")
            else:
                body_lines.append(
                    f"  have {cur_var} := exec_check_const {prev_var} (k := {idx}) (imm := {val}#12) (by omega) hmax rfl hc{pc} hc{pc + 1} hc{pc + 2} rfl rfl rfl"
                )
                pc += 3
                alu += 2
                mem += 1
                prop_parts.append(f"payload[{idx}]'(by omega) = BitVec.signExtend 64 {val}#12")
            step_i += 1
        final_prop = prop_parts[0]
        for p in prop_parts[1:]:
            final_prop = f"({final_prop} ∧ {p})"
        fn = (
            f"private theorem {name} (payload : List Word) (s0 : MachineState) (hlen : payload.length = 36) "
            f"(hmax : payload.length ≤ MAX_ARRAY_LEN)\n"
            f"    (hst : CheckState payload s0 {start_pc} {{ alu := {prev_cost[0]}, mem := {prev_cost[1]}, branch := 1, mulDiv := 0 }} {prev_prop}) :\n"
            f"    CheckState payload s0 {pc} {{ alu := {alu}, mem := {mem}, branch := 1, mulDiv := 0 }} {final_prop} := by\n"
            + "\n".join(body_lines)
            + f"\n  exact h{step_i - 1}\n"
        )
        return fn, pc, final_prop, (alu, mem)

    # Initial cost entering check_ast (after entry's ADDI + BNE not taken + check_ast's ADDI x5,x0,0) = alu:2, mem:0, br:1
    half1_src, mid_pc, mid_prop, mid_cost = gen_half("exec_ast_half1", FIXED_WIRE_CHECKS[:13], cur_pc, "True", (2, 0))
    half2_src, end_pc, end_prop, end_cost = gen_half("exec_ast_half2", FIXED_WIRE_CHECKS[13:], mid_pc, mid_prop, mid_cost)
    assert end_pc + 1 == pc_bounds, f"expected end_pc+1={end_pc+1} == pc_bounds={pc_bounds}"
    bne_off = (pc_err - end_pc) * 4

    # Build unpacked FixedAstProp structure so downstream proofs stay flat and tiny!
    fixed_fields = "\n".join(
        f"  (h{idx} : payload[{idx}]'(by omega) = {val}#64)" for idx, val in FIXED_WIRE_CHECKS
    )
    # Build rcases pattern matching left-nested (((True ∧ h0) ∧ h1) ...)
    pat = "_"
    for idx, _ in FIXED_WIRE_CHECKS:
        pat = f"⟨{pat}, h{idx}⟩"
    args_list = ", ".join(f"h{idx}" for idx, _ in FIXED_WIRE_CHECKS)
    # Build tuple constructor from `hf : FixedAstOK payload hlen` for the converse direction
    tup_from_hf = "trivial"
    for idx, _ in FIXED_WIRE_CHECKS:
        tup_from_hf = f"⟨{tup_from_hf}, hf.h{idx}⟩"

    return f"""
private theorem exec_err (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE compilerWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc_err}))
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    HaltErr s := by
  rcases mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hc{pc_err})) with
    ⟨s1, hs1, h1p, h1c, _, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc_err + 1}) := by rw [h1p, hpc]; rfl
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne h1r .x1 (by decide)).trans hx1
  have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [h1c, hsc, h1p']; exact hc{pc_err + 1}) (by rw [hx1_1]; rfl)
  rw [MachineState.setReg_x0] at hs2r
  rcases mk_step_pc hs2r with ⟨s2, hs2, h2p, _, _, h2co, h2r⟩
  refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
    by rw [h2p, hx1_1]; rfl, (h2r .x10).trans ((reg_eq h1r).trans (by rfl)), ?_⟩
  rw [h2co, h1co, CostVec.add_assoc]
  exact CostVec.le_refl _

private structure FixedAstOK (payload : List Word) (hlen : payload.length = 36) : Prop where
{fixed_fields}

{half1_src}
{half2_src}
private inductive AfterAstRes (payload : List Word) (s0 : MachineState) (hlen : payload.length = 36) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s0 = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le {{ alu := {end_cost[0] + 1}, mem := {end_cost[1]}, branch := 3, mulDiv := 0 }})
      (hfail : ¬ FixedAstOK payload hlen)
  | ok (steps : Nat) (s : MachineState)
      (hrun : stepN steps s0 = some s)
      (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc_bounds}))
      (hcode : s.code = loadWords CODE_BASE compilerWords)
      (hmem : s.mem = initMemWords IN_BASE payload)
      (hx1 : s.getReg .x1 = HALT_ADDR)
      (hx10 : s.getReg .x10 = IN_BASE)
      (hx16 : s.getReg .x16 = OUT_BASE)
      (hcost : s.cost = {{ alu := {end_cost[0]}, mem := {end_cost[1]}, branch := 2, mulDiv := 0 }})
      (hast : FixedAstOK payload hlen)

private theorem exec_check_ast (payload : List Word) (hlen : payload.length = 36)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    let s0 := initMachineState compilerWords payload 0#64 0#64 0#64 0#64
    AfterAstRes payload s0 hlen := by
  intro s0
  rcases mk_step_reg (by decide)
    (step_ADDI s0 .x5 .x0 36#12 (by rw [initMachineState_code, initMachineState_pc]; exact hc0)) with
    ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [h1p, initMachineState_pc]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c
  have hx11_1 : s1.getReg .x11 = BitVec.ofNat 64 36 := by
    rw [reg_ne h1r .x11 (by decide), initMachineState_x11, hlen]
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 36 := by
    rw [reg_eq h1r, initMachineState_x0]; rfl
  have hs2r := step_BNE s1 .x11 .x5 {fmt_bv(13, (pc_err - 1) * 4)}
    (by rw [h1c', h1p']; exact hc1) (by decide) (fun _ => by rw [h1p']; rfl)
  rw [hx11_1, hx5_1] at hs2r
  have hbne_f : (BitVec.ofNat 64 36 != BitVec.ofNat 64 36) = false := by decide
  rw [hbne_f, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs2r
  rcases mk_step_pc hs2r with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [h2p, h1p']; rfl
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  rcases mk_step_reg (by decide) (step_ADDI s2 .x5 .x0 0#12 (by rw [h2c', h2p']; exact hc2)) with
    ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have hinit : CheckState payload s0 3 {{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }} True :=
    ⟨3, s3, by rw [stepN_cons 2 s0 s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
     by rw [h3p, h2p']; rfl, h3c.trans h2c', h3m.trans (h2m.trans h1m),
     (reg_ne h3r .x1 (by decide)).trans ((h2r .x1).trans ((reg_ne h1r .x1 (by decide)).trans (initMachineState_x1 _ _ _ _ _ _))),
     (reg_ne h3r .x10 (by decide)).trans ((h2r .x10).trans ((reg_ne h1r .x10 (by decide)).trans (initMachineState_x10 _ _ _ _ _ _))),
     (reg_ne h3r .x11 (by decide)).trans ((h2r .x11).trans ((reg_ne h1r .x11 (by decide)).trans (initMachineState_x11 _ _ _ _ _ _))),
     (reg_ne h3r .x16 (by decide)).trans ((h2r .x16).trans ((reg_ne h1r .x16 (by decide)).trans (initMachineState_x16 _ _ _ _ _ _))),
     by rw [h3co, h2co, h1co]; rfl, ⟨fun _ => trivial, fun _ => (reg_eq h3r).trans (by rfl)⟩⟩
  have hfin := exec_ast_half2 payload s0 hlen hmax (exec_ast_half1 payload s0 hlen hmax hinit)
  rcases hfin with ⟨st, sa, hra, hpa, hca, hma, hx1a, hx10a, _, hx16a, hcoa, hacca⟩
  rcases mk_step_pc (step_BNE sa .x5 .x0 {fmt_bv(13, bne_off)} (by rw [hca, hpa]; exact hc{end_pc})
    (by decide) (fun _ => by rw [hpa]; rfl)) with ⟨sb, hsb, hpb, hcb, hmb, hcob, hrb⟩
  cases hcond : (sa.getReg .x5 != sa.getReg .x0) with
  | true =>
    have hpb' : sb.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc_err}) := by rw [hpb, hcond, hpa]; rfl
    rcases exec_err sb (hcb.trans hca) hpb' ((hrb .x1).trans hx1a) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
    have hfail : ¬ FixedAstOK payload hlen := fun hf => by
      have hz : sa.getReg .x5 = 0#64 := hacca.mpr {tup_from_hf}
      have h0 : sa.getReg .x0 = 0#64 := rfl
      rw [hz, h0] at hcond; exact Bool.noConfusion hcond
    exact .err ((st + 1) + ste) se (stepN_trans (stepN_trans hra (by rw [stepN_cons 0 sa sb hsb, stepN_zero])) hre)
      hpe hx10e (by rw [hcob, hcoa] at hcoe; exact hcoe) hfail
  | false =>
    have hx5_z : sa.getReg .x5 = 0#64 := by
      have h0 : sa.getReg .x0 = 0#64 := rfl
      rw [h0] at hcond
      simpa [bne] using hcond
    rcases hacca.mp hx5_z with {pat}
    exact .ok (st + 1) sb (stepN_trans hra (by rw [stepN_cons 0 sa sb hsb, stepN_zero]))
      (by rw [hpb, hcond, hpa]; rfl) (hcb.trans hca) (hmb.trans hma)
      ((hrb .x1).trans hx1a) ((hrb .x10).trans hx10a) ((hrb .x16).trans hx16a)
      (by rw [hcob, hcoa]; rfl) ⟨{args_list}⟩
"""


def emit_bounds_and_budget_theorems(asm: Assembler) -> str:
    pb = asm.labels["check_bounds"]
    pt = asm.labels["check_tie_budget"]
    ps = asm.labels["select_mode"]
    pe = asm.labels["err"]
    assert pt == pb + 6 and ps == pt + 14

    return f"""
private inductive AfterBoundsRes (payload : List Word) (s : MachineState) (hlen : payload.length = 36) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s.cost + {{ alu := 2, mem := 2, branch := 4, mulDiv := 0 }}))
      (hfail : ¬ (1 ≤ (payload[2]'(by omega)).toNat ∧ (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat ∧ (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN))
  | ok (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt}))
      (hcode : s'.code = loadWords CODE_BASE compilerWords)
      (hmem : s'.mem = initMemWords IN_BASE payload)
      (hx1 : s'.getReg .x1 = HALT_ADDR)
      (hx10 : s'.getReg .x10 = IN_BASE)
      (hx16 : s'.getReg .x16 = OUT_BASE)
      (hcost : s'.cost = s.cost + {{ alu := 1, mem := 2, branch := 3, mulDiv := 0 }})
      (h1 : 1 ≤ (payload[2]'(by omega)).toNat)
      (hle : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat)
      (hmax : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN)

private theorem exec_check_bounds (payload : List Word) (hlen : payload.length = 36)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE compilerWords)
    (hsm : s.mem = initMemWords IN_BASE payload)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pb}))
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx10 : s.getReg .x10 = IN_BASE) (hx16 : s.getReg .x16 = OUT_BASE) :
    AfterBoundsRes payload s hlen := by
  have ha2 : s.getReg .x10 + BitVec.signExtend 64 16#12 = IN_BASE + BitVec.ofNat 64 (8 * 2) := by rw [hx10]; rfl
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 16#12 (by rw [hsc, hpc]; exact hc{pb})
    (by rw [ha2]; exact inBase_valid_dword 2 (by decide))) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pb + 1}) := by rw [h1p, hpc]; rfl
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hsc
  have h1m' : s1.mem = initMemWords IN_BASE payload := h1m.trans hsm
  have hx5_1 : s1.getReg .x5 = payload[2]'(by omega) :=
    (reg_eq h1r).trans (by rw [hsm, ha2]; exact readDword_initPureMem payload 2 (by omega) hmax)
  have hx10_1 : s1.getReg .x10 = IN_BASE := (reg_ne h1r .x10 (by decide)).trans hx10
  have ha3 : s1.getReg .x10 + BitVec.signExtend 64 24#12 = IN_BASE + BitVec.ofNat 64 (8 * 3) := by rw [hx10_1]; rfl
  rcases mk_step_reg (by decide) (step_LD s1 .x6 .x10 24#12 (by rw [h1c', h1p']; exact hc{pb + 1})
    (by rw [ha3]; exact inBase_valid_dword 3 (by decide))) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pb + 2}) := by rw [h2p, h1p']; rfl
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  have h2m' : s2.mem = initMemWords IN_BASE payload := h2m.trans h1m'
  have hx5_2 : s2.getReg .x5 = payload[2]'(by omega) := (reg_ne h2r .x5 (by decide)).trans hx5_1
  have hx6_2 : s2.getReg .x6 = payload[3]'(by omega) :=
    (reg_eq h2r).trans (by rw [h1m', ha3]; exact readDword_initPureMem payload 3 (by omega) hmax)
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := (reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hx1)
  have hx10_2 : s2.getReg .x10 = IN_BASE := (reg_ne h2r .x10 (by decide)).trans hx10_1
  have hx16_2 : s2.getReg .x16 = OUT_BASE := (reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)
  rcases mk_step_pc (step_BEQ s2 .x5 .x0 {fmt_bv(13, (pe - (pb + 2)) * 4)} (by rw [h2c', h2p']; exact hc{pb + 2})
    (by decide) (fun _ => by rw [h2p']; rfl)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  cases hc_z : (s2.getReg .x5 == s2.getReg .x0) with
  | true =>
    have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pe}) := by rw [h3p, hc_z, h2p']; rfl
    rcases exec_err s3 (h3c.trans h2c') h3p' ((h3r .x1).trans hx1_2) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
    exact .err (3 + ste) se (stepN_trans (by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]) hre)
      hpe hx10e (costVec_le_add_le (costVec_le_of_eq_add (by rw [h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc]) (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
      (fun ⟨h1, _, _⟩ => by rw [hx5_2, MachineState.getReg_x0] at hc_z; have hz := eq_of_beq hc_z; rw [hz] at h1; exact absurd h1 (by decide))
  | false =>
    have h1_min : 1 ≤ (payload[2]'(by omega)).toNat :=
      pos_of_ne_zero (fun h => by rw [hx5_2, MachineState.getReg_x0, h] at hc_z; exact Bool.noConfusion hc_z)
    have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pb + 3}) := by rw [h3p, hc_z, h2p']; rfl
    have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
    rcases mk_step_pc (step_BLTU s3 .x6 .x5 {fmt_bv(13, (pe - (pb + 3)) * 4)} (by rw [h3c', h3p']; exact hc{pb + 3})
      (by decide) (fun _ => by rw [h3p']; rfl)) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
    cases hc_lt : BitVec.ult (s3.getReg .x6) (s3.getReg .x5) with
    | true =>
      have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pe}) := by rw [h4p, hc_lt, h3p']; rfl
      rcases exec_err s4 (h4c.trans h3c') h4p' ((h4r .x1).trans ((h3r .x1).trans hx1_2)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err (4 + ste) se (stepN_trans (by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]) hre)
        hpe hx10e (costVec_le_add_le (costVec_le_of_eq_add (by rw [h4co, h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]) (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
        (fun ⟨_, hle, _⟩ => by rw [h3r .x6, h3r .x5, hx6_2, hx5_2] at hc_lt; exact Nat.not_lt_of_ge hle (of_decide_eq_true hc_lt))
    | false =>
      have hle_mm : (payload[2]'(by omega)).toNat ≤ (payload[3]'(by omega)).toNat := by
        rw [h3r .x6, h3r .x5, hx6_2, hx5_2] at hc_lt
        exact Nat.le_of_not_lt (of_decide_eq_false hc_lt)
      have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pb + 4}) := by rw [h4p, hc_lt, h3p']; rfl
      have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
      rcases mk_step_reg (by decide) (step_ADDI s4 .x7 .x0 1024#12 (by rw [h4c', h4p']; exact hc{pb + 4})) with
        ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
      have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pb + 5}) := by rw [h5p, h4p']; rfl
      have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
      have hx7_5 : s5.getReg .x7 = 1024#64 := (reg_eq h5r).trans (by rfl)
      have hx6_5 : s5.getReg .x6 = payload[3]'(by omega) := (reg_ne h5r .x6 (by decide)).trans ((h4r .x6).trans ((h3r .x6).trans hx6_2))
      rcases mk_step_pc (step_BLTU s5 .x7 .x6 {fmt_bv(13, (pe - (pb + 5)) * 4)} (by rw [h5c', h5p']; exact hc{pb + 5})
        (by decide) (fun _ => by rw [h5p']; rfl)) with ⟨s6, hs6, h6p, h6c, h6m, h6co, h6r⟩
      have hrun6 : stepN 6 s = some s6 := by
        rw [stepN_cons 5 s s1 hs1, stepN_cons 4 s1 s2 hs2, stepN_cons 3 s2 s3 hs3,
            stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]
      cases hc_hi : BitVec.ult (s5.getReg .x7) (s5.getReg .x6) with
      | true =>
        have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pe}) := by rw [h6p, hc_hi, h5p']; rfl
        rcases exec_err s6 (h6c.trans h5c') h6p' ((h6r .x1).trans ((reg_ne h5r .x1 (by decide)).trans ((h4r .x1).trans ((h3r .x1).trans hx1_2)))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
        exact .err (6 + ste) se (stepN_trans hrun6 hre) hpe hx10e
          (costVec_le_add_le (costVec_le_of_eq_add (by rw [h6co, h5co, h4co, h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]) (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
          (fun ⟨_, _, hm⟩ => by rw [hx7_5, hx6_5] at hc_hi; exact Nat.not_lt_of_ge hm (of_decide_eq_true hc_hi))
      | false =>
        have hmax_m : (payload[3]'(by omega)).toNat ≤ MAX_ARRAY_LEN := by
          rw [hx7_5, hx6_5] at hc_hi
          exact Nat.le_of_not_lt (of_decide_eq_false hc_hi)
        exact .ok 6 s6 hrun6 (by rw [h6p, hc_hi, h5p']; rfl) (h6c.trans h5c')
          (h6m.trans (h5m.trans (h4m.trans (h3m.trans h2m'))))
          ((h6r .x1).trans ((reg_ne h5r .x1 (by decide)).trans ((h4r .x1).trans ((h3r .x1).trans hx1_2))))
          ((h6r .x10).trans ((reg_ne h5r .x10 (by decide)).trans ((h4r .x10).trans ((h3r .x10).trans hx10_2))))
          ((h6r .x16).trans ((reg_ne h5r .x16 (by decide)).trans ((h4r .x16).trans ((h3r .x16).trans hx16_2))))
          (by rw [h6co, h5co, h4co, h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl)
          h1_min hle_mm hmax_m

private inductive AfterBudgetRes (payload : List Word) (s : MachineState) (hlen : payload.length = 36) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s.cost + {{ alu := 5, mem := 4, branch := 6, mulDiv := 1 }}))
      (hfail : ¬ ((payload[30]'(by omega)).toNat ≤ 2 ∧ 1 ≤ (payload[32]'(by omega)).toNat ∧
        (payload[32]'(by omega)).toNat ≤ 65536 ∧
        6 * (payload[32]'(by omega)).toNat ≤ (payload[31]'(by omega)).toNat ∧
        3 ≤ (payload[35]'(by omega)).toNat))
  | ok (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps}))
      (hcode : s'.code = loadWords CODE_BASE compilerWords)
      (hmem : s'.mem = initMemWords IN_BASE payload)
      (hx1 : s'.getReg .x1 = HALT_ADDR)
      (hx10 : s'.getReg .x10 = IN_BASE)
      (hx16 : s'.getReg .x16 = OUT_BASE)
      (hx8 : s'.getReg .x8 = payload[30]'(by omega))
      (hcost : s'.cost = s.cost + {{ alu := 4, mem := 4, branch := 5, mulDiv := 1 }})
      (htie : (payload[30]'(by omega)).toNat ≤ 2)
      (hden1 : 1 ≤ (payload[32]'(by omega)).toNat)
      (hlin : 6 * (payload[32]'(by omega)).toNat ≤ (payload[31]'(by omega)).toNat)
      (hcon : 3 ≤ (payload[35]'(by omega)).toNat)

private theorem exec_check_tie_budget (payload : List Word) (hlen : payload.length = 36)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE compilerWords)
    (hsm : s.mem = initMemWords IN_BASE payload)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt}))
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx10 : s.getReg .x10 = IN_BASE) (hx16 : s.getReg .x16 = OUT_BASE) :
    AfterBudgetRes payload s hlen := by
  have ha30 : s.getReg .x10 + BitVec.signExtend 64 240#12 = IN_BASE + BitVec.ofNat 64 (8 * 30) := by rw [hx10]; rfl
  rcases mk_step_reg (by decide) (step_LD s .x8 .x10 240#12 (by rw [hsc, hpc]; exact hc{pt})
    (by rw [ha30]; exact inBase_valid_dword 30 (by decide))) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 1}) := by rw [h1p, hpc]; rfl
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hsc
  have hx8_1 : s1.getReg .x8 = payload[30]'(by omega) :=
    (reg_eq h1r).trans (by rw [hsm, ha30]; exact readDword_initPureMem payload 30 (by omega) hmax)
  rcases mk_step_reg (by decide) (step_ADDI s1 .x7 .x0 2#12 (by rw [h1c', h1p']; exact hc{pt + 1})) with
    ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 2}) := by rw [h2p, h1p']; rfl
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  have hx7_2 : s2.getReg .x7 = 2#64 := (reg_eq h2r).trans (by rfl)
  have hx8_2 : s2.getReg .x8 = payload[30]'(by omega) := (reg_ne h2r .x8 (by decide)).trans hx8_1
  have hx1_2 : s2.getReg .x1 = HALT_ADDR := (reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hx1)
  have hx10_2 : s2.getReg .x10 = IN_BASE := (reg_ne h2r .x10 (by decide)).trans ((reg_ne h1r .x10 (by decide)).trans hx10)
  have hx16_2 : s2.getReg .x16 = OUT_BASE := (reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)
  have h2m' : s2.mem = initMemWords IN_BASE payload := h2m.trans (h1m.trans hsm)
  rcases mk_step_pc (step_BLTU s2 .x7 .x8 {fmt_bv(13, (pe - (pt + 2)) * 4)} (by rw [h2c', h2p']; exact hc{pt + 2})
    (by decide) (fun _ => by rw [h2p']; rfl)) with ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have hrun3 : stepN 3 s = some s3 := by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero]
  cases hc_tie : BitVec.ult (s2.getReg .x7) (s2.getReg .x8) with
  | true =>
    rcases exec_err s3 (h3c.trans h2c') (by rw [h3p, hc_tie, h2p']; rfl) ((h3r .x1).trans hx1_2) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
    exact .err (3 + ste) se (stepN_trans hrun3 hre) hpe hx10e
      (costVec_le_add_le (costVec_le_of_eq_add (by rw [h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc]) (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
      (fun ⟨ht, _, _, _, _⟩ => by rw [hx7_2, hx8_2] at hc_tie; exact Nat.not_lt_of_ge ht (of_decide_eq_true hc_tie))
  | false =>
    have htie : (payload[30]'(by omega)).toNat ≤ 2 := by
      rw [hx7_2, hx8_2] at hc_tie; exact Nat.le_of_not_lt (of_decide_eq_false hc_tie)
    have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 3}) := by rw [h3p, hc_tie, h2p']; rfl
    have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
    have h3m' : s3.mem = initMemWords IN_BASE payload := h3m.trans h2m'
    have hx10_3 : s3.getReg .x10 = IN_BASE := (h3r .x10).trans hx10_2
    have ha31 : s3.getReg .x10 + BitVec.signExtend 64 248#12 = IN_BASE + BitVec.ofNat 64 (8 * 31) := by rw [hx10_3]; rfl
    rcases mk_step_reg (by decide) (step_LD s3 .x27 .x10 248#12 (by rw [h3c', h3p']; exact hc{pt + 3})
      (by rw [ha31]; exact inBase_valid_dword 31 (by decide))) with ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
    have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 4}) := by rw [h4p, h3p']; rfl
    have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
    have h4m' : s4.mem = initMemWords IN_BASE payload := h4m.trans h3m'
    have hx27_4 : s4.getReg .x27 = payload[31]'(by omega) :=
      (reg_eq h4r).trans (by rw [h3m', ha31]; exact readDword_initPureMem payload 31 (by omega) hmax)
    have hx10_4 : s4.getReg .x10 = IN_BASE := (reg_ne h4r .x10 (by decide)).trans hx10_3
    have ha32 : s4.getReg .x10 + BitVec.signExtend 64 256#12 = IN_BASE + BitVec.ofNat 64 (8 * 32) := by rw [hx10_4]; rfl
    rcases mk_step_reg (by decide) (step_LD s4 .x28 .x10 256#12 (by rw [h4c', h4p']; exact hc{pt + 4})
      (by rw [ha32]; exact inBase_valid_dword 32 (by decide))) with ⟨s5, hs5, h5p, h5c, h5m, h5co, h5r⟩
    have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 5}) := by rw [h5p, h4p']; rfl
    have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
    have h5m' : s5.mem = initMemWords IN_BASE payload := h5m.trans h4m'
    have hx28_5 : s5.getReg .x28 = payload[32]'(by omega) :=
      (reg_eq h5r).trans (by rw [h4m', ha32]; exact readDword_initPureMem payload 32 (by omega) hmax)
    have hx10_5 : s5.getReg .x10 = IN_BASE := (reg_ne h5r .x10 (by decide)).trans hx10_4
    have ha35 : s5.getReg .x10 + BitVec.signExtend 64 280#12 = IN_BASE + BitVec.ofNat 64 (8 * 35) := by rw [hx10_5]; rfl
    rcases mk_step_reg (by decide) (step_LD s5 .x29 .x10 280#12 (by rw [h5c', h5p']; exact hc{pt + 5})
      (by rw [ha35]; exact inBase_valid_dword 35 (by decide))) with ⟨s6, hs6, h6p, h6c, h6m, h6co, h6r⟩
    have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 6}) := by rw [h6p, h5p']; rfl
    have h6c' : s6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
    have h6m' : s6.mem = initMemWords IN_BASE payload := h6m.trans h5m'
    have hx29_6 : s6.getReg .x29 = payload[35]'(by omega) :=
      (reg_eq h6r).trans (by rw [h5m', ha35]; exact readDword_initPureMem payload 35 (by omega) hmax)
    have hx28_6 : s6.getReg .x28 = payload[32]'(by omega) := (reg_ne h6r .x28 (by decide)).trans hx28_5
    have hx27_6 : s6.getReg .x27 = payload[31]'(by omega) := (reg_ne h6r .x27 (by decide)).trans ((reg_ne h5r .x27 (by decide)).trans hx27_4)
    have hx1_6 : s6.getReg .x1 = HALT_ADDR := (reg_ne h6r .x1 (by decide)).trans ((reg_ne h5r .x1 (by decide)).trans ((reg_ne h4r .x1 (by decide)).trans ((h3r .x1).trans hx1_2)))
    have hx10_6 : s6.getReg .x10 = IN_BASE := (reg_ne h6r .x10 (by decide)).trans hx10_5
    have hx16_6 : s6.getReg .x16 = OUT_BASE := (reg_ne h6r .x16 (by decide)).trans ((reg_ne h5r .x16 (by decide)).trans ((reg_ne h4r .x16 (by decide)).trans ((h3r .x16).trans hx16_2)))
    have hx8_6 : s6.getReg .x8 = payload[30]'(by omega) := (reg_ne h6r .x8 (by decide)).trans ((reg_ne h5r .x8 (by decide)).trans ((reg_ne h4r .x8 (by decide)).trans ((h3r .x8).trans hx8_2)))
    have hrun6 : stepN 6 s = some s6 := stepN_trans hrun3 (by rw [stepN_cons 2 s3 s4 hs4, stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero])
    have hc6_eq : s6.cost = s.cost + {{ alu := 1, mem := 4, branch := 1, mulDiv := 0 }} := by
      rw [h6co, h5co, h4co, h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
    rcases mk_step_pc (step_BEQ s6 .x28 .x0 {fmt_bv(13, (pe - (pt + 6)) * 4)} (by rw [h6c', h6p']; exact hc{pt + 6})
      (by decide) (fun _ => by rw [h6p']; rfl)) with ⟨s7, hs7, h7p, h7c, h7m, h7co, h7r⟩
    cases hc_den0 : (s6.getReg .x28 == s6.getReg .x0) with
    | true =>
      rcases exec_err s7 (h7c.trans h6c') (by rw [h7p, hc_den0, h6p']; rfl) ((h7r .x1).trans hx1_6) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err (7 + ste) se (stepN_trans (stepN_trans hrun6 (by rw [stepN_cons 0 s6 s7 hs7, stepN_zero])) hre) hpe hx10e
        (costVec_le_add_le (costVec_le_of_eq_add (by rw [h7co, hc6_eq, CostVec.add_assoc]) (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
        (fun ⟨_, hd, _, _, _⟩ => by rw [hx28_6, MachineState.getReg_x0] at hc_den0; have hz := eq_of_beq hc_den0; rw [hz] at hd; exact absurd hd (by decide))
    | false =>
      have hden1 : 1 ≤ (payload[32]'(by omega)).toNat :=
        pos_of_ne_zero (fun h => by rw [hx28_6, MachineState.getReg_x0, h] at hc_den0; exact Bool.noConfusion hc_den0)
      have h7p' : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 7}) := by rw [h7p, hc_den0, h6p']; rfl
      have h7c' : s7.code = loadWords CODE_BASE compilerWords := h7c.trans h6c'
      rcases mk_step_reg (by decide) (step_LUI s7 .x30 16#20 (by rw [h7c', h7p']; exact hc{pt + 7})) with
        ⟨s8, hs8, h8p, h8c, h8m, h8co, h8r⟩
      have h8p' : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 8}) := by rw [h8p, h7p']; rfl
      have h8c' : s8.code = loadWords CODE_BASE compilerWords := h8c.trans h7c'
      have hx30_8 : s8.getReg .x30 = 65536#64 := (reg_eq h8r).trans (by rfl)
      have hx28_8 : s8.getReg .x28 = payload[32]'(by omega) := (reg_ne h8r .x28 (by decide)).trans ((h7r .x28).trans hx28_6)
      rcases mk_step_pc (step_BLTU s8 .x30 .x28 {fmt_bv(13, (pe - (pt + 8)) * 4)} (by rw [h8c', h8p']; exact hc{pt + 8})
        (by decide) (fun _ => by rw [h8p']; rfl)) with ⟨s9, hs9, h9p, h9c, h9m, h9co, h9r⟩
      have hrun9 : stepN 9 s = some s9 := stepN_trans hrun6 (by rw [stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero])
      have hc9_eq : s9.cost = s.cost + {{ alu := 2, mem := 4, branch := 3, mulDiv := 0 }} := by
        rw [h9co, h8co, h7co, hc6_eq, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
      cases hc_denhi : BitVec.ult (s8.getReg .x30) (s8.getReg .x28) with
      | true =>
        rcases exec_err s9 (h9c.trans h8c') (by rw [h9p, hc_denhi, h8p']; rfl) ((h9r .x1).trans ((reg_ne h8r .x1 (by decide)).trans ((h7r .x1).trans hx1_6))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
        exact .err (9 + ste) se (stepN_trans hrun9 hre) hpe hx10e
          (costVec_le_add_le (costVec_le_of_eq_add hc9_eq (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
          (fun ⟨_, _, hdhi, _, _⟩ => by rw [hx30_8, hx28_8] at hc_denhi; exact Nat.not_lt_of_ge hdhi (of_decide_eq_true hc_denhi))
      | false =>
        have hden_le : (payload[32]'(by omega)).toNat ≤ 65536 := by
          rw [hx30_8, hx28_8] at hc_denhi; exact Nat.le_of_not_lt (of_decide_eq_false hc_denhi)
        have h9p' : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 9}) := by rw [h9p, hc_denhi, h8p']; rfl
        have h9c' : s9.code = loadWords CODE_BASE compilerWords := h9c.trans h8c'
        rcases mk_step_reg (by decide) (step_ADDI s9 .x24 .x0 6#12 (by rw [h9c', h9p']; exact hc{pt + 9})) with
          ⟨s10, hs10, h10p, h10c, h10m, h10co, h10r⟩
        have h10p' : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 10}) := by rw [h10p, h9p']; rfl
        have h10c' : s10.code = loadWords CODE_BASE compilerWords := h10c.trans h9c'
        rcases mk_step_reg (by decide) (step_MUL s10 .x30 .x24 .x28 (by rw [h10c', h10p']; exact hc{pt + 10})) with
          ⟨s11, hs11, h11p, h11c, h11m, h11co, h11r⟩
        have h11p' : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 11}) := by rw [h11p, h10p']; rfl
        have h11c' : s11.code = loadWords CODE_BASE compilerWords := h11c.trans h10c'
        have hx24_10 : s10.getReg .x24 = 6#64 := (reg_eq h10r).trans (by rfl)
        have hx28_10 : s10.getReg .x28 = payload[32]'(by omega) := (reg_ne h10r .x28 (by decide)).trans ((h9r .x28).trans hx28_8)
        have hx30_11 : s11.getReg .x30 = 6#64 * payload[32]'(by omega) := (reg_eq h11r).trans (by rw [hx24_10, hx28_10])
        have hx27_11 : s11.getReg .x27 = payload[31]'(by omega) :=
          (reg_ne h11r .x27 (by decide)).trans ((reg_ne h10r .x27 (by decide)).trans ((h9r .x27).trans ((reg_ne h8r .x27 (by decide)).trans ((h7r .x27).trans hx27_6))))
        rcases mk_step_pc (step_BLTU s11 .x27 .x30 {fmt_bv(13, (pe - (pt + 11)) * 4)} (by rw [h11c', h11p']; exact hc{pt + 11})
          (by decide) (fun _ => by rw [h11p']; rfl)) with ⟨s12, hs12, h12p, h12c, h12m, h12co, h12r⟩
        have hrun12 : stepN 12 s = some s12 := stepN_trans hrun9 (by rw [stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])
        have hc12_eq : s12.cost = s.cost + {{ alu := 3, mem := 4, branch := 4, mulDiv := 1 }} := by
          rw [h12co, h11co, h10co, hc9_eq, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
        have hx1_12 : s12.getReg .x1 = HALT_ADDR :=
          (h12r .x1).trans ((reg_ne h11r .x1 (by decide)).trans ((reg_ne h10r .x1 (by decide)).trans ((h9r .x1).trans ((reg_ne h8r .x1 (by decide)).trans ((h7r .x1).trans hx1_6)))))
        cases hc_lin : BitVec.ult (s11.getReg .x27) (s11.getReg .x30) with
        | true =>
          rcases exec_err s12 (h12c.trans h11c') (by rw [h12p, hc_lin, h11p']; rfl) hx1_12 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
          exact .err (12 + ste) se (stepN_trans hrun12 hre) hpe hx10e
            (costVec_le_add_le (costVec_le_of_eq_add hc12_eq (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
            (fun ⟨_, _, _, hlin, _⟩ => by
              rw [hx27_11, hx30_11] at hc_lin
              have hlt := of_decide_eq_true hc_lin
              have hmul_to : (6#64 * payload[32]'(by omega)).toNat = 6 * (payload[32]'(by omega)).toNat := by
                rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by change 6 * _ < 2 ^ 64; omega)
              omega)
        | false =>
          have hlin : 6 * (payload[32]'(by omega)).toNat ≤ (payload[31]'(by omega)).toNat := by
            rw [hx27_11, hx30_11] at hc_lin
            have hle_bv := Nat.le_of_not_lt (of_decide_eq_false hc_lin)
            have hmul_to : (6#64 * payload[32]'(by omega)).toNat = 6 * (payload[32]'(by omega)).toNat := by
              rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by change 6 * _ < 2 ^ 64; omega)
            omega
          have h12p' : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 12}) := by rw [h12p, hc_lin, h11p']; rfl
          have h12c' : s12.code = loadWords CODE_BASE compilerWords := h12c.trans h11c'
          rcases mk_step_reg (by decide) (step_ADDI s12 .x25 .x0 3#12 (by rw [h12c', h12p']; exact hc{pt + 12})) with
            ⟨s13, hs13, h13p, h13c, h13m, h13co, h13r⟩
          have h13p' : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pt + 13}) := by rw [h13p, h12p']; rfl
          have h13c' : s13.code = loadWords CODE_BASE compilerWords := h13c.trans h12c'
          have hx25_13 : s13.getReg .x25 = 3#64 := (reg_eq h13r).trans (by rfl)
          have hx29_13 : s13.getReg .x29 = payload[35]'(by omega) :=
            (reg_ne h13r .x29 (by decide)).trans ((h12r .x29).trans ((reg_ne h11r .x29 (by decide)).trans ((reg_ne h10r .x29 (by decide)).trans ((h9r .x29).trans ((reg_ne h8r .x29 (by decide)).trans ((h7r .x29).trans hx29_6))))))
          rcases mk_step_pc (step_BLTU s13 .x29 .x25 {fmt_bv(13, (pe - (pt + 13)) * 4)} (by rw [h13c', h13p']; exact hc{pt + 13})
            (by decide) (fun _ => by rw [h13p']; rfl)) with ⟨s14, hs14, h14p, h14c, h14m, h14co, h14r⟩
          have hrun14 : stepN 14 s = some s14 := stepN_trans hrun12 (by rw [stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero])
          have hc14_eq : s14.cost = s.cost + {{ alu := 4, mem := 4, branch := 5, mulDiv := 1 }} := by
            rw [h14co, h13co, hc12_eq, CostVec.add_assoc, CostVec.add_assoc]; rfl
          -- Wait: exact branch count on pass is 1 (tie) + 1 (den0) + 1 (denhi) + 1 (lin) + 1 (con) = 5!
          cases hc_con : BitVec.ult (s13.getReg .x29) (s13.getReg .x25) with
          | true =>
            rcases exec_err s14 (h14c.trans h13c') (by rw [h14p, hc_con, h13p']; rfl) ((h14r .x1).trans ((reg_ne h13r .x1 (by decide)).trans hx1_12)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
            exact .err (14 + ste) se (stepN_trans hrun14 hre) hpe hx10e
              (costVec_le_add_le (costVec_le_of_eq_add hc14_eq (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
              (fun ⟨_, _, _, _, hcon⟩ => by rw [hx29_13, hx25_13] at hc_con; exact Nat.not_lt_of_ge hcon (of_decide_eq_true hc_con))
          | false =>
            have hcon : 3 ≤ (payload[35]'(by omega)).toNat := by
              rw [hx29_13, hx25_13] at hc_con; exact Nat.le_of_not_lt (of_decide_eq_false hc_con)
            exact .ok 14 s14 hrun14 (by rw [h14p, hc_con, h13p']; rfl) (h14c.trans h13c')
              (h14m.trans (h13m.trans (h12m.trans (h11m.trans (h10m.trans (h9m.trans (h8m.trans (h7m.trans h6m'))))))))
              ((h14r .x1).trans ((reg_ne h13r .x1 (by decide)).trans hx1_12))
              ((h14r .x10).trans ((reg_ne h13r .x10 (by decide)).trans ((h12r .x10).trans ((reg_ne h11r .x10 (by decide)).trans ((reg_ne h10r .x10 (by decide)).trans ((h9r .x10).trans ((reg_ne h8r .x10 (by decide)).trans ((h7r .x10).trans hx10_6))))))))
              ((h14r .x16).trans ((reg_ne h13r .x16 (by decide)).trans ((h12r .x16).trans ((reg_ne h11r .x16 (by decide)).trans ((reg_ne h10r .x16 (by decide)).trans ((h9r .x16).trans ((reg_ne h8r .x16 (by decide)).trans ((h7r .x16).trans hx16_6))))))))
              ((h14r .x8).trans ((reg_ne h13r .x8 (by decide)).trans ((h12r .x8).trans ((reg_ne h11r .x8 (by decide)).trans ((reg_ne h10r .x8 (by decide)).trans ((h9r .x8).trans ((reg_ne h8r .x8 (by decide)).trans ((h7r .x8).trans hx8_6))))))))
              hc14_eq htie hden1 hlin hcon
"""


def emit_select_and_out_theorems(asm: Assembler, instrs: List[AsmInstr]) -> str:
    ps = asm.labels["select_mode"]
    pm_l = asm.labels["min_large"]
    ptm = asm.labels["try_max"]
    px_l = asm.labels["max_large"]
    po = asm.labels["emit_out"]
    pc = asm.labels["emit_cost"]
    pe = asm.labels["err"]

    h_ms, l_ms = split_u32_lui_addi(TARGET_W7["min_small"])
    h_ml, l_ml = split_u32_lui_addi(TARGET_W7["min_large"])
    h_xs, l_xs = split_u32_lui_addi(TARGET_W7["max_small"])
    h_xl, l_xl = split_u32_lui_addi(TARGET_W7["max_large"])

    # Emit lines for exec_emit_out (slot 28 down to slot 0)
    emit_lines = []
    cur_pc = po
    # Slot 28: solo w14
    emit_lines.append(
        f"  have he0 := exec_emit_solo (slot := 28) (val := 0x0000000000008067#64) hinit (by decide) rfl rfl "
        f"hc{cur_pc} hc{cur_pc + 1} hc{cur_pc + 2} rfl rfl rfl"
    )
    cur_pc += 3

    pair_specs = [
        (27, pack_u32_pair(TARGET_FIXED[12], TARGET_FIXED[13])),
        (26, pack_u32_pair(TARGET_FIXED[10], TARGET_FIXED[11])),
        (25, pack_u32_pair(TARGET_FIXED[8], TARGET_FIXED[9])),
    ]
    step_idx = 0
    for slot, packed in pair_specs:
        prev = f"he{step_idx}"
        step_idx += 1
        emit_lines.append(
            f"  have he{step_idx} := exec_emit_pair (slot := {slot}) (packed := 0x{packed:016x}#64) {prev} (by simp [MAX_ARRAY_LEN]) rfl rfl "
            f"hc{cur_pc} hc{cur_pc + 1} hc{cur_pc + 2} hc{cur_pc + 3} hc{cur_pc + 4} hc{cur_pc + 5} hc{cur_pc + 6} "
            f"rfl rfl rfl rfl rfl rfl rfl"
        )
        cur_pc += 7

    # Slot 24: var_hi
    prev = f"he{step_idx}"
    step_idx += 1
    emit_lines.append(
        f"  have he{step_idx} := exec_emit_var_hi (slot := 24) (loVal := 0x{TARGET_FIXED[6]:08x}#64) {prev} (by decide) rfl rfl "
        f"hc{cur_pc} hc{cur_pc + 1} hc{cur_pc + 2} hc{cur_pc + 3} hc{cur_pc + 4} rfl rfl rfl rfl rfl"
    )
    cur_pc += 5

    for slot, packed in [
        (23, pack_u32_pair(TARGET_FIXED[4], TARGET_FIXED[5])),
        (22, pack_u32_pair(TARGET_FIXED[2], TARGET_FIXED[3])),
        (21, pack_u32_pair(TARGET_FIXED[0], TARGET_FIXED[1])),
    ]:
        prev = f"he{step_idx}"
        step_idx += 1
        emit_lines.append(
            f"  have he{step_idx} := exec_emit_pair (slot := {slot}) (packed := 0x{packed:016x}#64) {prev} (by simp [MAX_ARRAY_LEN]) rfl rfl "
            f"hc{cur_pc} hc{cur_pc + 1} hc{cur_pc + 2} hc{cur_pc + 3} hc{cur_pc + 4} hc{cur_pc + 5} hc{cur_pc + 6} "
            f"rfl rfl rfl rfl rfl rfl rfl"
        )
        cur_pc += 7

    assert cur_pc + 2 == pc, f"cur_pc+2={cur_pc+2} != pc={pc}"

    # Slots 19..0 CostBound stores
    cost_regs_vals = [
        (7, 3), (5, 1), (0, 0), (0, 0), (7, 3),
        (5, 1), (5, 1), (0, 0), (0, 0), (0, 0),
        (6, 2), (5, 1), (0, 0), (0, 0), (0, 0),
        (0, 0), (5, 1), (0, 0), (0, 0), (0, 0),
    ]
    cost_sd_lines = []
    cpc = pc + 3
    for idx_i, slot in enumerate(range(19, -1, -1)):
        reg_n, val_n = cost_regs_vals[slot]
        prev = "hc_init" if idx_i == 0 else f"hcs{idx_i - 1}"
        if reg_n == 0:
            hval = "(fun s _ _ _ => s.getReg_x0)"
        elif reg_n == 5:
            hval = "(fun _ h5 _ _ => h5)"
        elif reg_n == 6:
            hval = "(fun _ _ h6 _ => h6)"
        else:
            hval = "(fun _ _ _ h7 => h7)"
        cost_sd_lines.append(
            f"  have hcs{idx_i} := exec_cost_sd .x{reg_n} {val_n}#64 {prev} (slot := {slot}) (by simp [MAX_ARRAY_LEN]) rfl {hval} hc{cpc} rfl"
        )
        cpc += 1

    assert cpc + 3 == pe, f"cpc+3={cpc+3} != pe={pe}"

    return f"""
private inductive AfterSelectRes (payload : List Word) (s : MachineState) (hlen : payload.length = 36) : Prop where
  | err (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 1#64)
      (hcost : s'.cost.le (s.cost + {{ alu := 3, mem := 2, branch := 4, mulDiv := 0 }}))
      (hfail : ¬ ((payload[24]'(by omega) = 4#64 ∧ payload[28]'(by omega) = 7#64) ∨
                  (payload[24]'(by omega) = 7#64 ∧ payload[28]'(by omega) = 4#64)))
  | ok (steps : Nat) (s' : MachineState) (isMax : Bool)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * {po}))
      (hcode : s'.code = loadWords CODE_BASE compilerWords)
      (hx1 : s'.getReg .x1 = HALT_ADDR)
      (hx16 : s'.getReg .x16 = OUT_BASE)
      (hx18 : s'.getReg .x18 = BitVec.zeroExtend 64 (encode (extremumW7Instr isMax (tieOfWord (payload[30]'(by omega)) == .largest))))
      (hcost : s'.cost.le (s.cost + {{ alu := 5, mem := 2, branch := 5, mulDiv := 0 }}))
      (h24 : payload[24]'(by omega) = if isMax then 7#64 else 4#64)
      (h28 : payload[28]'(by omega) = if isMax then 4#64 else 7#64)

private theorem tie_isLarge_iff (w : Word) (hle : w.toNat ≤ 2) :
    (tieOfWord w == .largest) = (w == 2#64) := by
  rcases tie_of_le2 hle with rfl | rfl | rfl <;> rfl

private theorem exec_select_mode (payload : List Word) (hlen : payload.length = 36)
    (hmax : payload.length ≤ MAX_ARRAY_LEN) (htie : (payload[30]'(by omega)).toNat ≤ 2)
    (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE compilerWords)
    (hsm : s.mem = initMemWords IN_BASE payload)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps}))
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx10 : s.getReg .x10 = IN_BASE)
    (hx16 : s.getReg .x16 = OUT_BASE) (hx8 : s.getReg .x8 = payload[30]'(by omega)) :
    AfterSelectRes payload s hlen := by
  have ha24 : s.getReg .x10 + BitVec.signExtend 64 192#12 = IN_BASE + BitVec.ofNat 64 (8 * 24) := by rw [hx10]; rfl
  rcases mk_step_reg (by decide) (step_LD s .x5 .x10 192#12 (by rw [hsc, hpc]; exact hc{ps})
    (by rw [ha24]; exact inBase_valid_dword 24 (by decide))) with ⟨s1, hs1, h1p, h1c, h1m, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 1}) := by rw [h1p, hpc]; rfl
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c.trans hsc
  have h1m' : s1.mem = initMemWords IN_BASE payload := h1m.trans hsm
  have hx5_1 : s1.getReg .x5 = payload[24]'(by omega) :=
    (reg_eq h1r).trans (by rw [hsm, ha24]; exact readDword_initPureMem payload 24 (by omega) hmax)
  have hx10_1 : s1.getReg .x10 = IN_BASE := (reg_ne h1r .x10 (by decide)).trans hx10
  have ha28 : s1.getReg .x10 + BitVec.signExtend 64 224#12 = IN_BASE + BitVec.ofNat 64 (8 * 28) := by rw [hx10_1]; rfl
  rcases mk_step_reg (by decide) (step_LD s1 .x6 .x10 224#12 (by rw [h1c', h1p']; exact hc{ps + 1})
    (by rw [ha28]; exact inBase_valid_dword 28 (by decide))) with ⟨s2, hs2, h2p, h2c, h2m, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 2}) := by rw [h2p, h1p']; rfl
  have h2c' : s2.code = loadWords CODE_BASE compilerWords := h2c.trans h1c'
  have hx6_2 : s2.getReg .x6 = payload[28]'(by omega) :=
    (reg_eq h2r).trans (by rw [h1m', ha28]; exact readDword_initPureMem payload 28 (by omega) hmax)
  rcases mk_step_reg (by decide) (step_ADDI s2 .x7 .x0 4#12 (by rw [h2c', h2p']; exact hc{ps + 2})) with
    ⟨s3, hs3, h3p, h3c, h3m, h3co, h3r⟩
  have h3p' : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 3}) := by rw [h3p, h2p']; rfl
  have h3c' : s3.code = loadWords CODE_BASE compilerWords := h3c.trans h2c'
  rcases mk_step_reg (by decide) (step_ADDI s3 .x9 .x0 7#12 (by rw [h3c', h3p']; exact hc{ps + 3})) with
    ⟨s4, hs4, h4p, h4c, h4m, h4co, h4r⟩
  have h4p' : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 4}) := by rw [h4p, h3p']; rfl
  have h4c' : s4.code = loadWords CODE_BASE compilerWords := h4c.trans h3c'
  have hx5_4 : s4.getReg .x5 = payload[24]'(by omega) :=
    (reg_ne h4r .x5 (by decide)).trans ((reg_ne h3r .x5 (by decide)).trans ((reg_ne h2r .x5 (by decide)).trans hx5_1))
  have hx6_4 : s4.getReg .x6 = payload[28]'(by omega) :=
    (reg_ne h4r .x6 (by decide)).trans ((reg_ne h3r .x6 (by decide)).trans hx6_2)
  have hx7_4 : s4.getReg .x7 = 4#64 := (reg_ne h4r .x7 (by decide)).trans ((reg_eq h3r).trans (by rfl))
  have hx9_4 : s4.getReg .x9 = 7#64 := (reg_eq h4r).trans (by rfl)
  have hx1_4 : s4.getReg .x1 = HALT_ADDR :=
    (reg_ne h4r .x1 (by decide)).trans ((reg_ne h3r .x1 (by decide)).trans ((reg_ne h2r .x1 (by decide)).trans ((reg_ne h1r .x1 (by decide)).trans hx1)))
  have hx16_4 : s4.getReg .x16 = OUT_BASE :=
    (reg_ne h4r .x16 (by decide)).trans ((reg_ne h3r .x16 (by decide)).trans ((reg_ne h2r .x16 (by decide)).trans ((reg_ne h1r .x16 (by decide)).trans hx16)))
  have hx8_4 : s4.getReg .x8 = payload[30]'(by omega) :=
    (reg_ne h4r .x8 (by decide)).trans ((reg_ne h3r .x8 (by decide)).trans ((reg_ne h2r .x8 (by decide)).trans ((reg_ne h1r .x8 (by decide)).trans hx8)))
  have hrun4 : stepN 4 s = some s4 := by
    rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
  have hc4_eq : s4.cost = s.cost + {{ alu := 2, mem := 2, branch := 0, mulDiv := 0 }} := by
    rw [h4co, h3co, h2co, h1co, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
  rcases mk_step_pc (step_BNE s4 .x5 .x7 {fmt_bv(13, (ptm - (ps + 4)) * 4)} (by rw [h4c', h4p']; exact hc{ps + 4})
    (by decide) (fun _ => by rw [h4p']; rfl)) with ⟨s5, hs5, h5p, h5c, _, h5co, h5r⟩
  cases hc_m : (s4.getReg .x5 != s4.getReg .x7) with
  | false =>
    -- argmin path: w[24] = 4
    have h24 : payload[24]'(by omega) = 4#64 := by
      rw [hx5_4, hx7_4] at hc_m; simpa [bne] using hc_m
    have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 5}) := by rw [h5p, hc_m, h4p']; rfl
    have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
    rcases mk_step_pc (step_BNE s5 .x6 .x9 {fmt_bv(13, (pe - (ps + 5)) * 4)} (by rw [h5c', h5p']; exact hc{ps + 5})
      (by decide) (fun _ => by rw [h5p']; rfl)) with ⟨s6, hs6, h6p, h6c, _, h6co, h6r⟩
    have hrun6 : stepN 6 s = some s6 := stepN_trans hrun4 (by rw [stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero])
    have hc6_eq : s6.cost = s.cost + {{ alu := 2, mem := 2, branch := 2, mulDiv := 0 }} := by
      rw [h6co, h5co, hc4_eq, CostVec.add_assoc, CostVec.add_assoc]; rfl
    cases hc_m2 : (s5.getReg .x6 != s5.getReg .x9) with
    | true =>
      rcases exec_err s6 (h6c.trans h5c') (by rw [h6p, hc_m2, h5p']; rfl) ((h6r .x1).trans ((h5r .x1).trans hx1_4)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err (6 + ste) se (stepN_trans hrun6 hre) hpe hx10e
        (costVec_le_add_le (costVec_le_of_eq_add hc6_eq (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
        (fun h => by
          rcases h with ⟨_, h7⟩ | ⟨h7, _⟩
          · rw [h5r .x6, h5r .x9, hx6_4, hx9_4, h7] at hc_m2; exact Bool.noConfusion hc_m2
          · rw [h24] at h7; exact absurd h7 (by decide))
    | false =>
      have h28 : payload[28]'(by omega) = 7#64 := by
        rw [h5r .x6, h5r .x9, hx6_4, hx9_4] at hc_m2; simpa [bne] using hc_m2
      have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 6}) := by rw [h6p, hc_m2, h5p']; rfl
      have h6c' : s6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
      rcases mk_step_reg (by decide) (step_ADDI s6 .x7 .x0 2#12 (by rw [h6c', h6p']; exact hc{ps + 6})) with
        ⟨s7, hs7, h7p, h7c, _, h7co, h7r⟩
      have h7p' : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 7}) := by rw [h7p, h6p']; rfl
      have h7c' : s7.code = loadWords CODE_BASE compilerWords := h7c.trans h6c'
      have hx7_7 : s7.getReg .x7 = 2#64 := (reg_eq h7r).trans (by rfl)
      have hx8_7 : s7.getReg .x8 = payload[30]'(by omega) := (reg_ne h7r .x8 (by decide)).trans ((h6r .x8).trans ((h5r .x8).trans hx8_4))
      have hx1_7 : s7.getReg .x1 = HALT_ADDR := (reg_ne h7r .x1 (by decide)).trans ((h6r .x1).trans ((h5r .x1).trans hx1_4))
      have hx16_7 : s7.getReg .x16 = OUT_BASE := (reg_ne h7r .x16 (by decide)).trans ((h6r .x16).trans ((h5r .x16).trans hx16_4))
      rcases mk_step_pc (step_BEQ s7 .x8 .x7 {fmt_bv(13, (pm_l - (ps + 7)) * 4)} (by rw [h7c', h7p']; exact hc{ps + 7})
        (by decide) (fun _ => by rw [h7p']; rfl)) with ⟨s8, hs8, h8p, h8c, _, h8co, h8r⟩
      have hrun8 : stepN 8 s = some s8 := stepN_trans hrun6 (by rw [stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero])
      have hc8_eq : s8.cost = s.cost + {{ alu := 3, mem := 2, branch := 3, mulDiv := 0 }} := by
        rw [h8co, h7co, hc6_eq, CostVec.add_assoc, CostVec.add_assoc]; rfl
      cases hc_tl : (s7.getReg .x8 == s7.getReg .x7) with
      | false =>
        have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = false := by
          rw [tie_isLarge_iff _ htie]; rw [hx8_7, hx7_7] at hc_tl; exact hc_tl
        have h8p' : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 8}) := by rw [h8p, hc_tl, h7p']; rfl
        have h8c' : s8.code = loadWords CODE_BASE compilerWords := h8c.trans h7c'
        rcases mk_step_reg (by decide) (step_LUI s8 .x18 {fmt_bv(20, h_ms)} (by rw [h8c', h8p']; exact hc{ps + 8})) with
          ⟨s9, hs9, h9p, h9c, _, h9co, h9r⟩
        have h9p' : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 9}) := by rw [h9p, h8p']; rfl
        have h9c' : s9.code = loadWords CODE_BASE compilerWords := h9c.trans h8c'
        rcases mk_step_reg (by decide) (step_ADDI s9 .x18 .x18 {fmt_bv(12, l_ms)} (by rw [h9c', h9p']; exact hc{ps + 9})) with
          ⟨s10, hs10, h10p, h10c, _, h10co, h10r⟩
        have h10p' : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ps + 10}) := by rw [h10p, h9p']; rfl
        have h10c' : s10.code = loadWords CODE_BASE compilerWords := h10c.trans h9c'
        have hjr := step_JAL s10 .x0 {fmt_bv(21, (po - (ps + 10)) * 4)} (by rw [h10c', h10p']; exact hc{ps + 10}) (by decide) (by rw [h10p']; rfl)
        rw [MachineState.setReg_x0] at hjr
        rcases mk_step_pc hjr with ⟨s11, hs11, h11p, h11c, _, h11co, h11r⟩
        exact .ok (8 + 3) s11 false
          (stepN_trans hrun8 (by rw [stepN_cons 2 s8 s9 hs9, stepN_cons 1 s9 s10 hs10, stepN_cons 0 s10 s11 hs11, stepN_zero]))
          (by rw [h11p, h10p']; rfl) (h11c.trans h10c')
          ((h11r .x1).trans ((reg_ne h10r .x1 (by decide)).trans ((reg_ne h9r .x1 (by decide)).trans ((h8r .x1).trans hx1_7))))
          ((h11r .x16).trans ((reg_ne h10r .x16 (by decide)).trans ((reg_ne h9r .x16 (by decide)).trans ((h8r .x16).trans hx16_7))))
          (by rw [htl_eq, h11r .x18, reg_eq h10r, reg_eq h9r]; rfl)
          (costVec_le_of_eq_add (by rw [h11co, h10co, h9co, hc8_eq, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]) ⟨by decide, by decide, by decide, by decide⟩)
          h24 h28
      | true =>
        have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = true := by
          rw [tie_isLarge_iff _ htie]; rw [hx8_7, hx7_7] at hc_tl; exact hc_tl
        have h8p' : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pm_l}) := by rw [h8p, hc_tl, h7p']; rfl
        have h8c' : s8.code = loadWords CODE_BASE compilerWords := h8c.trans h7c'
        rcases mk_step_reg (by decide) (step_LUI s8 .x18 {fmt_bv(20, h_ml)} (by rw [h8c', h8p']; exact hc{pm_l})) with
          ⟨s9, hs9, h9p, h9c, _, h9co, h9r⟩
        have h9p' : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pm_l + 1}) := by rw [h9p, h8p']; rfl
        have h9c' : s9.code = loadWords CODE_BASE compilerWords := h9c.trans h8c'
        rcases mk_step_reg (by decide) (step_ADDI s9 .x18 .x18 {fmt_bv(12, l_ml)} (by rw [h9c', h9p']; exact hc{pm_l + 1})) with
          ⟨s10, hs10, h10p, h10c, _, h10co, h10r⟩
        have h10p' : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pm_l + 2}) := by rw [h10p, h9p']; rfl
        have h10c' : s10.code = loadWords CODE_BASE compilerWords := h10c.trans h9c'
        have hjr := step_JAL s10 .x0 {fmt_bv(21, (po - (pm_l + 2)) * 4)} (by rw [h10c', h10p']; exact hc{pm_l + 2}) (by decide) (by rw [h10p']; rfl)
        rw [MachineState.setReg_x0] at hjr
        rcases mk_step_pc hjr with ⟨s11, hs11, h11p, h11c, _, h11co, h11r⟩
        exact .ok (8 + 3) s11 false
          (stepN_trans hrun8 (by rw [stepN_cons 2 s8 s9 hs9, stepN_cons 1 s9 s10 hs10, stepN_cons 0 s10 s11 hs11, stepN_zero]))
          (by rw [h11p, h10p']; rfl) (h11c.trans h10c')
          ((h11r .x1).trans ((reg_ne h10r .x1 (by decide)).trans ((reg_ne h9r .x1 (by decide)).trans ((h8r .x1).trans hx1_7))))
          ((h11r .x16).trans ((reg_ne h10r .x16 (by decide)).trans ((reg_ne h9r .x16 (by decide)).trans ((h8r .x16).trans hx16_7))))
          (by rw [htl_eq, h11r .x18, reg_eq h10r, reg_eq h9r]; rfl)
          (costVec_le_of_eq_add (by rw [h11co, h10co, h9co, hc8_eq, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]) ⟨by decide, by decide, by decide, by decide⟩)
          h24 h28
  | true =>
    -- try_max path
    have h5p' : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm}) := by rw [h5p, hc_m, h4p']; rfl
    have h5c' : s5.code = loadWords CODE_BASE compilerWords := h5c.trans h4c'
    rcases mk_step_pc (step_BNE s5 .x5 .x9 {fmt_bv(13, (pe - ptm) * 4)} (by rw [h5c', h5p']; exact hc{ptm})
      (by decide) (fun _ => by rw [h5p']; rfl)) with ⟨s6, hs6, h6p, h6c, _, h6co, h6r⟩
    have hrun6 : stepN 6 s = some s6 := stepN_trans hrun4 (by rw [stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero])
    have hc6_eq : s6.cost = s.cost + {{ alu := 2, mem := 2, branch := 2, mulDiv := 0 }} := by
      rw [h6co, h5co, hc4_eq, CostVec.add_assoc, CostVec.add_assoc]; rfl
    cases hc_x1 : (s5.getReg .x5 != s5.getReg .x9) with
    | true =>
      rcases exec_err s6 (h6c.trans h5c') (by rw [h6p, hc_x1, h5p']; rfl) ((h6r .x1).trans ((h5r .x1).trans hx1_4)) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
      exact .err (6 + ste) se (stepN_trans hrun6 hre) hpe hx10e
        (costVec_le_add_le (costVec_le_of_eq_add hc6_eq (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
        (fun h => by
          rcases h with ⟨h4, _⟩ | ⟨h7, _⟩
          · rw [hx5_4, hx7_4, h4] at hc_m; exact Bool.noConfusion hc_m
          · rw [h5r .x5, h5r .x9, hx5_4, hx9_4, h7] at hc_x1; exact Bool.noConfusion hc_x1)
    | false =>
      have h24 : payload[24]'(by omega) = 7#64 := by
        rw [h5r .x5, h5r .x9, hx5_4, hx9_4] at hc_x1; simpa [bne] using hc_x1
      have h6p' : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm + 1}) := by rw [h6p, hc_x1, h5p']; rfl
      have h6c' : s6.code = loadWords CODE_BASE compilerWords := h6c.trans h5c'
      rcases mk_step_pc (step_BNE s6 .x6 .x7 {fmt_bv(13, (pe - (ptm + 1)) * 4)} (by rw [h6c', h6p']; exact hc{ptm + 1})
        (by decide) (fun _ => by rw [h6p']; rfl)) with ⟨s7, hs7, h7p, h7c, _, h7co, h7r⟩
      have hrun7 : stepN 7 s = some s7 := stepN_trans hrun6 (by rw [stepN_cons 0 s6 s7 hs7, stepN_zero])
      have hc7_eq : s7.cost = s.cost + {{ alu := 2, mem := 2, branch := 3, mulDiv := 0 }} := by
        rw [h7co, hc6_eq, CostVec.add_assoc]; rfl
      cases hc_x2 : (s6.getReg .x6 != s6.getReg .x7) with
      | true =>
        rcases exec_err s7 (h7c.trans h6c') (by rw [h7p, hc_x2, h6p']; rfl) ((h7r .x1).trans ((h6r .x1).trans ((h5r .x1).trans hx1_4))) with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
        exact .err (7 + ste) se (stepN_trans hrun7 hre) hpe hx10e
          (costVec_le_add_le (costVec_le_of_eq_add hc7_eq (CostVec.le_refl _)) hcoe ⟨by decide, by decide, by decide, by decide⟩)
          (fun h => by
            rcases h with ⟨h4, _⟩ | ⟨_, h4⟩
            · rw [h24] at h4; exact absurd h4 (by decide)
            · rw [h6r .x6, h6r .x7, h5r .x6, h5r .x7, hx6_4, hx7_4, h4] at hc_x2; exact Bool.noConfusion hc_x2)
      | false =>
        have h28 : payload[28]'(by omega) = 4#64 := by
          rw [h6r .x6, h6r .x7, h5r .x6, h5r .x7, hx6_4, hx7_4] at hc_x2; simpa [bne] using hc_x2
        have h7p' : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm + 2}) := by rw [h7p, hc_x2, h6p']; rfl
        have h7c' : s7.code = loadWords CODE_BASE compilerWords := h7c.trans h6c'
        rcases mk_step_reg (by decide) (step_ADDI s7 .x7 .x0 2#12 (by rw [h7c', h7p']; exact hc{ptm + 2})) with
          ⟨s8, hs8, h8p, h8c, _, h8co, h8r⟩
        have h8p' : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm + 3}) := by rw [h8p, h7p']; rfl
        have h8c' : s8.code = loadWords CODE_BASE compilerWords := h8c.trans h7c'
        have hx7_8 : s8.getReg .x7 = 2#64 := (reg_eq h8r).trans (by rfl)
        have hx8_8 : s8.getReg .x8 = payload[30]'(by omega) := (reg_ne h8r .x8 (by decide)).trans ((h7r .x8).trans ((h6r .x8).trans ((h5r .x8).trans hx8_4)))
        have hx1_8 : s8.getReg .x1 = HALT_ADDR := (reg_ne h8r .x1 (by decide)).trans ((h7r .x1).trans ((h6r .x1).trans ((h5r .x1).trans hx1_4)))
        have hx16_8 : s8.getReg .x16 = OUT_BASE := (reg_ne h8r .x16 (by decide)).trans ((h7r .x16).trans ((h6r .x16).trans ((h5r .x16).trans hx16_4)))
        rcases mk_step_pc (step_BEQ s8 .x8 .x7 {fmt_bv(13, (px_l - (ptm + 3)) * 4)} (by rw [h8c', h8p']; exact hc{ptm + 3})
          (by decide) (fun _ => by rw [h8p']; rfl)) with ⟨s9, hs9, h9p, h9c, _, h9co, h9r⟩
        have hrun9 : stepN 9 s = some s9 := stepN_trans hrun7 (by rw [stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero])
        have hc9_eq : s9.cost = s.cost + {{ alu := 3, mem := 2, branch := 4, mulDiv := 0 }} := by
          rw [h9co, h8co, hc7_eq, CostVec.add_assoc, CostVec.add_assoc]; rfl
        cases hc_tl : (s8.getReg .x8 == s8.getReg .x7) with
        | false =>
          have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = false := by
            rw [tie_isLarge_iff _ htie]; rw [hx8_8, hx7_8] at hc_tl; exact hc_tl
          have h9p' : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm + 4}) := by rw [h9p, hc_tl, h8p']; rfl
          have h9c' : s9.code = loadWords CODE_BASE compilerWords := h9c.trans h8c'
          rcases mk_step_reg (by decide) (step_LUI s9 .x18 {fmt_bv(20, h_xs)} (by rw [h9c', h9p']; exact hc{ptm + 4})) with
            ⟨s10, hs10, h10p, h10c, _, h10co, h10r⟩
          have h10p' : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm + 5}) := by rw [h10p, h9p']; rfl
          have h10c' : s10.code = loadWords CODE_BASE compilerWords := h10c.trans h9c'
          rcases mk_step_reg (by decide) (step_ADDI s10 .x18 .x18 {fmt_bv(12, l_xs)} (by rw [h10c', h10p']; exact hc{ptm + 5})) with
            ⟨s11, hs11, h11p, h11c, _, h11co, h11r⟩
          have h11p' : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {ptm + 6}) := by rw [h11p, h10p']; rfl
          have h11c' : s11.code = loadWords CODE_BASE compilerWords := h11c.trans h10c'
          have hjr := step_JAL s11 .x0 {fmt_bv(21, (po - (ptm + 6)) * 4)} (by rw [h11c', h11p']; exact hc{ptm + 6}) (by decide) (by rw [h11p']; rfl)
          rw [MachineState.setReg_x0] at hjr
          rcases mk_step_pc hjr with ⟨s12, hs12, h12p, h12c, _, h12co, h12r⟩
          exact .ok (9 + 3) s12 true
            (stepN_trans hrun9 (by rw [stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero]))
            (by rw [h12p, h11p']; rfl) (h12c.trans h11c')
            ((h12r .x1).trans ((reg_ne h11r .x1 (by decide)).trans ((reg_ne h10r .x1 (by decide)).trans ((h9r .x1).trans hx1_8))))
            ((h12r .x16).trans ((reg_ne h11r .x16 (by decide)).trans ((reg_ne h10r .x16 (by decide)).trans ((h9r .x16).trans hx16_8))))
            (by rw [htl_eq, h12r .x18, reg_eq h11r, reg_eq h10r]; rfl)
            (costVec_le_of_eq_add (by rw [h12co, h11co, h10co, hc9_eq, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]) ⟨by decide, by decide, by decide, by decide⟩)
            h24 h28
        | true =>
          have htl_eq : (tieOfWord (payload[30]'(by omega)) == .largest) = true := by
            rw [tie_isLarge_iff _ htie]; rw [hx8_8, hx7_8] at hc_tl; exact hc_tl
          have h9p' : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {px_l}) := by rw [h9p, hc_tl, h8p']; rfl
          have h9c' : s9.code = loadWords CODE_BASE compilerWords := h9c.trans h8c'
          rcases mk_step_reg (by decide) (step_LUI s9 .x18 {fmt_bv(20, h_xl)} (by rw [h9c', h9p']; exact hc{px_l})) with
            ⟨s10, hs10, h10p, h10c, _, h10co, h10r⟩
          have h10p' : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {px_l + 1}) := by rw [h10p, h9p']; rfl
          have h10c' : s10.code = loadWords CODE_BASE compilerWords := h10c.trans h9c'
          rcases mk_step_reg (by decide) (step_ADDI s10 .x18 .x18 {fmt_bv(12, l_xl)} (by rw [h10c', h10p']; exact hc{px_l + 1})) with
            ⟨s11, hs11, h11p, h11c, _, h11co, h11r⟩
          exact .ok (9 + 2) s11 true
            (stepN_trans hrun9 (by rw [stepN_cons 1 s9 s10 hs10, stepN_cons 0 s10 s11 hs11, stepN_zero]))
            (by rw [h11p, h10p']; rfl) (h11c.trans h10c')
            ((reg_ne h11r .x1 (by decide)).trans ((reg_ne h10r .x1 (by decide)).trans ((h9r .x1).trans hx1_8)))
            ((reg_ne h11r .x16 (by decide)).trans ((reg_ne h10r .x16 (by decide)).trans ((h9r .x16).trans hx16_8)))
            (by rw [htl_eq, reg_eq h11r, reg_eq h10r]; rfl)
            (costVec_le_of_eq_add (by rw [h11co, h10co, hc9_eq, CostVec.add_assoc, CostVec.add_assoc]) ⟨by decide, by decide, by decide, by decide⟩)
            h24 h28

private inductive EmitDoneRes (s : MachineState) (isMax isLarge : Bool) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = 0#64)
      (hx11 : s'.getReg .x11 = 29#64)
      (hcost : s'.cost = s.cost + {{ alu := 48, mem := 29, branch := 1, mulDiv := 0 }})
      (hout : readOutWords s'.mem 29 = extremumOutWire isMax isLarge)

private theorem exec_emit_out (isMax isLarge : Bool) (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE compilerWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {po}))
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx16 : s.getReg .x16 = OUT_BASE)
    (hx18 : s.getReg .x18 = BitVec.zeroExtend 64 (encode (extremumW7Instr isMax isLarge))) :
    EmitDoneRes s isMax isLarge := by
  let w18 : Word := BitVec.zeroExtend 64 (encode (extremumW7Instr isMax isLarge))
  have hinit : EmitState s w18 {po} 29 s.cost [] :=
    ⟨0, s, stepN_zero s, hpc, hsc, hx1, hx16, hx18, rfl, outMatches_nil s.mem 29⟩
{chr(10).join(emit_lines)}
  rcases he{step_idx} with ⟨st1, sp, hrp, hpp, hcp, hx1p, hx16p, _, hcostp, houtp⟩
  rcases mk_step_reg (by decide) (step_ADDI sp .x5 .x0 15#12 (by rw [hcp, hpp]; exact hc{cur_pc})) with
    ⟨sq1, hsq1, hq1p, hq1c, hq1m, hq1co, hq1r⟩
  have hq1p' : sq1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {cur_pc + 1}) := by rw [hq1p, hpp]; rfl
  have hq1c' : sq1.code = loadWords CODE_BASE compilerWords := hq1c.trans hcp
  have hx16_q1 : sq1.getReg .x16 = OUT_BASE := (reg_ne hq1r .x16 (by decide)).trans hx16p
  have hx5_q1 : sq1.getReg .x5 = 15#64 := (reg_eq hq1r).trans (by rfl)
  have ha20 : sq1.getReg .x16 + BitVec.signExtend 64 160#12 = OUT_BASE + BitVec.ofNat 64 (8 * 20) := by rw [hx16_q1]; rfl
  rcases mk_step_mem (step_SD sq1 .x16 .x5 160#12 (by rw [hq1c', hq1p']; exact hc{cur_pc + 1})
    (by rw [ha20]; exact outBase_valid_dword 20 (by decide))) with ⟨sq2, hsq2, hq2p, hq2c, hq2m, hq2co, hq2r⟩
  have hq2p' : sq2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc}) := by rw [hq2p, hq1p']; rfl
  have hq2c' : sq2.code = loadWords CODE_BASE compilerWords := hq2c.trans hq1c'
  have hout20 := outMatches_cons (v := 15#64) (by simp [MAX_ARRAY_LEN]) houtp
  rw [← hx5_q1, ← ha20, ← hq1m, ← hq2m] at hout20
  rcases mk_step_reg (by decide) (step_ADDI sq2 .x5 .x0 1#12 (by rw [hq2c', hq2p']; exact hc{pc})) with
    ⟨sc1, hsc1, hc1p, hc1c, hc1m, hc1co, hc1r⟩
  have hc1p' : sc1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc + 1}) := by rw [hc1p, hq2p']; rfl
  have hc1c' : sc1.code = loadWords CODE_BASE compilerWords := hc1c.trans hq2c'
  rcases mk_step_reg (by decide) (step_ADDI sc1 .x6 .x0 2#12 (by rw [hc1c', hc1p']; exact hc{pc + 1})) with
    ⟨sc2, hsc2, hc2p, hc2c, hc2m, hc2co, hc2r⟩
  have hc2p' : sc2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pc + 2}) := by rw [hc2p, hc1p']; rfl
  have hc2c' : sc2.code = loadWords CODE_BASE compilerWords := hc2c.trans hc1c'
  rcases mk_step_reg (by decide) (step_ADDI sc2 .x7 .x0 3#12 (by rw [hc2c', hc2p']; exact hc{pc + 2})) with
    ⟨sc3, hsc3, hc3p, hc3c, hc3m, hc3co, hc3r⟩
  have hc_init := CostEmitState.mk (s0 := s) (pcOff := {pc + 3}) (slot := 20)
    (costAcc := s.cost + {{ alu := 46, mem := 9, branch := 0, mulDiv := 0 }})
    (st1 + 5) sc3
    (stepN_trans hrp (by rw [stepN_cons 4 sp sq1 hsq1, stepN_cons 3 sq1 sq2 hsq2, stepN_cons 2 sq2 sc1 hsc1, stepN_cons 1 sc1 sc2 hsc2, stepN_cons 0 sc2 sc3 hsc3, stepN_zero]))
    (by rw [hc3p, hc2p']; rfl) (hc3c.trans hc2c')
    ((reg_ne hc3r .x1 (by decide)).trans ((reg_ne hc2r .x1 (by decide)).trans ((reg_ne hc1r .x1 (by decide)).trans ((hq2r .x1).trans ((reg_ne hq1r .x1 (by decide)).trans hx1p)))))
    ((reg_ne hc3r .x16 (by decide)).trans ((reg_ne hc2r .x16 (by decide)).trans ((reg_ne hc1r .x16 (by decide)).trans ((hq2r .x16).trans hx16_q1))))
    ((reg_ne hc3r .x5 (by decide)).trans ((reg_ne hc2r .x5 (by decide)).trans ((reg_eq hc1r).trans (by rfl))))
    ((reg_ne hc3r .x6 (by decide)).trans ((reg_eq hc2r).trans (by rfl)))
    ((reg_eq hc3r).trans (by rfl))
    (by rw [hc3co, hc2co, hc1co, hq2co, hq1co, hcostp,
           CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc,
           CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc,
           CostVec.add_assoc, CostVec.add_assoc]; rfl)
    (by rw [hc3m, hc2m, hc1m]; exact hout20)
{chr(10).join(cost_sd_lines)}
  rcases hcs19 with ⟨st2, sf0, hrf0, hpf0, hcf0, hx1f0, _, _, _, _, hcostf0, houtf0⟩
  rcases mk_step_reg (by decide) (step_ADDI sf0 .x11 .x0 29#12 (by rw [hcf0, hpf0]; exact hc{cpc})) with
    ⟨sf1, hsf1, hpf1, hcf1, hmf1, hcostf1, hrf1⟩
  have hpf1' : sf1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {cpc + 1}) := by rw [hpf1, hpf0]; rfl
  have hcf1' : sf1.code = loadWords CODE_BASE compilerWords := hcf1.trans hcf0
  rcases mk_step_reg (by decide) (step_ADDI sf1 .x10 .x0 0#12 (by rw [hcf1', hpf1']; exact hc{cpc + 1})) with
    ⟨sf2, hsf2, hpf2, hcf2, hmf2, hcostf2, hrf2⟩
  have hpf2' : sf2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {cpc + 2}) := by rw [hpf2, hpf1']; rfl
  have hcf2' : sf2.code = loadWords CODE_BASE compilerWords := hcf2.trans hcf1'
  have hx1_f2 : sf2.getReg .x1 = HALT_ADDR := (reg_ne hrf2 .x1 (by decide)).trans ((reg_ne hrf1 .x1 (by decide)).trans hx1f0)
  have hret := step_JALR sf2 .x0 .x1 0#12 (by rw [hcf2', hpf2']; exact hc{cpc + 2}) (by rw [hx1_f2]; rfl)
  rw [MachineState.setReg_x0] at hret
  rcases mk_step_pc hret with ⟨sf3, hsf3, hpf3, _, hmf3, hcostf3, hrf3⟩
  refine ⟨st2 + 3, sf3,
    stepN_trans hrf0 (by rw [stepN_cons 2 sf0 sf1 hsf1, stepN_cons 1 sf1 sf2 hsf2, stepN_cons 0 sf2 sf3 hsf3, stepN_zero]),
    by rw [hpf3, hx1_f2]; rfl,
    (hrf3 .x10).trans ((reg_eq hrf2).trans (by rfl)),
    (hrf3 .x11).trans ((reg_ne hrf2 .x11 (by decide)).trans ((reg_eq hrf1).trans (by rfl))),
    by rw [hcostf3, hcostf2, hcostf1, hcostf0]; simp only [CostVec.add_assoc]; rfl, ?_⟩
  rw [hmf3, hmf2, hmf1]
  have hlen29 : (extremumOutWire isMax isLarge).length = 29 := rfl
  have hro := readOutWords_of_outMatches houtf0
  simpa [extremumOutWire, w18, hx5_q1] using hro
"""


def emit_solution_lean(asm: Assembler, instrs: List[AsmInstr]) -> str:
    words = [ins.word for ins in instrs]
    words_lean = fmt_words_lean(words)
    c_lean = cost_lean(*COMPILER_COST)
    pe = asm.labels["err"]

    return f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def compilerWords : List (BitVec 32) := {words_lean}

def compilerCostBound : Wrela.Constitution.CostBound := {c_lean}

theorem compiler_words_exact :
    compilerWords = {words_lean} := rfl

theorem compiler_cost_exact :
    compilerCostBound = {c_lean} := rfl
{LEAN_SECTION_1_HELPERS}
{LEAN_SECTION_2_TARGET}
{LEAN_SECTION_2B_TARGET}
{LEAN_SECTION_2C_TARGET}
{LEAN_SECTION_3_WIRE_AND_COMB}
{LEAN_SECTION_4_COMBINATORS}
{LEAN_SECTION_4B_COMBINATORS}
{emit_hcodes(instrs)}
{emit_check_ast_theorems(asm)}
{emit_bounds_and_budget_theorems(asm)}
{emit_select_and_out_theorems(asm, instrs)}

private theorem cost_le_compilerBound (n : Nat) (c : CostVec)
    (h : c.le {{ alu := {COMPILER_COST[0]}, mem := {COMPILER_COST[1]}, branch := {COMPILER_COST[2]}, mulDiv := {COMPILER_COST[3]} }}) :
    c.le (compilerCostBound.eval n) := by
  have hev : compilerCostBound.eval n = {{ alu := {COMPILER_COST[0]}, mem := {COMPILER_COST[1]}, branch := {COMPILER_COST[2]}, mulDiv := {COMPILER_COST[3]} }} := by
    simp [compilerCostBound, CostBound.eval, AxisBound.eval, ceilDiv_one]
  rw [hev]
  exact h

private theorem compiler_exec_wrong_len (payload : List Word)
    (hne : payload.length ≠ 36) (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    ∃ steps s',
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerCostBound.eval payload.length) ∧
      s'.getReg .x10 = 1#64 := by
  let s0 := initMachineState compilerWords payload 0#64 0#64 0#64 0#64
  rcases mk_step_reg (by decide)
    (step_ADDI s0 .x5 .x0 36#12 (by rw [initMachineState_code, initMachineState_pc]; exact hc0)) with
    ⟨s1, hs1, h1p, h1c, _, h1co, h1r⟩
  have h1p' : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [h1p, initMachineState_pc]
  have h1c' : s1.code = loadWords CODE_BASE compilerWords := h1c
  have hx11_1 : s1.getReg .x11 = BitVec.ofNat 64 payload.length := by
    rw [reg_ne h1r .x11 (by decide), initMachineState_x11]
  have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 36 := by
    rw [reg_eq h1r, initMachineState_x0]; rfl
  have hne_bv : (BitVec.ofNat 64 payload.length != BitVec.ofNat 64 36) = true := by
    have hneq : BitVec.ofNat 64 payload.length ≠ BitVec.ofNat 64 36 := by
      intro heq
      have htn := congrArg BitVec.toNat heq
      rw [bv64_toNat_ofNat_lt payload.length hmax] at htn
      exact hne htn
    simp [bne, beq_false_of_ne hneq]
  have hs2r := step_BNE s1 .x11 .x5 {fmt_bv(13, (pe - 1) * 4)}
    (by rw [h1c', h1p']; exact hc1) (by decide) (fun _ => by rw [h1p']; rfl)
  rw [hx11_1, hx5_1, hne_bv, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs2r
  rcases mk_step_pc hs2r with ⟨s2, hs2, h2p, h2c, _, h2co, h2r⟩
  have h2p' : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {pe}) := by rw [h2p, h1p']; rfl
  have hx1_2 : s2.getReg .x1 = HALT_ADDR :=
    (h2r .x1).trans ((reg_ne h1r .x1 (by decide)).trans (initMachineState_x1 _ _ _ _ _ _))
  rcases exec_err s2 (h2c.trans h1c') h2p' hx1_2 with ⟨ste, se, hre, hpe, hx10e, hcoe⟩
  refine ⟨2 + ste, se,
    stepN_trans (by rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]) hre,
    hpe, cost_le_compilerBound _ _ ?_, hx10e⟩
  have hc2 : s2.cost = {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
    rw [h2co, h1co]; rfl
  rw [hc2] at hcoe
  exact CostVec.le_trans hcoe ⟨by decide, by decide, by decide, by decide⟩

private theorem compiler_exec_sound (payload : List Word) (hmax : payload.length ≤ MAX_ARRAY_LEN) :
    ∃ steps s',
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerCostBound.eval payload.length) ∧
      (s'.getReg .x10 = 0#64 →
        ∃ spec outWords outBound,
          decodeSpecWire payload = some spec ∧
          decodeCompilerOutWire (readOutWords s'.mem (s'.getReg .x11).toNat) = some (outWords, outBound) ∧
          TotalCorrect spec outWords outBound ∧
          WithinBudget spec outBound ∧
          NonVacuous spec) := by
  by_cases hlen : payload.length = 36
  · rcases exec_check_ast payload hlen hmax with
      ⟨st, se, hre, hpe, hx10e, hce, _⟩ | ⟨st1, s1, hr1, hp1, hc1, hm1, hx1_1, hx10_1, hx16_1, hco1, hast⟩
    · exact ⟨st, se, hre, hpe, cost_le_compilerBound _ _ (CostVec.le_trans hce ⟨by decide, by decide, by decide, by decide⟩),
        fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
    · rcases exec_check_bounds payload hlen hmax s1 hc1 hm1 hp1 hx1_1 hx10_1 hx16_1 with
        ⟨st2, se, hre, hpe, hx10e, hce, _⟩ | ⟨st2, s2, hr2, hp2, hc2, hm2, hx1_2, hx10_2, hx16_2, hco2, h1min, hlemm, hmaxm⟩
      · exact ⟨st1 + st2, se, stepN_trans hr1 hre, hpe,
          cost_le_compilerBound _ _ (by rw [hco1] at hce; exact CostVec.le_trans hce ⟨by decide, by decide, by decide, by decide⟩),
          fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
      · have hco2' : s2.cost = {{ alu := 42, mem := 28, branch := 5, mulDiv := 0 }} := by rw [hco2, hco1]; rfl
        rcases exec_check_tie_budget payload hlen hmax s2 hc2 hm2 hp2 hx1_2 hx10_2 hx16_2 with
          ⟨st3, se, hre, hpe, hx10e, hce, _⟩ | ⟨st3, s3, hr3, hp3, hc3, hm3, hx1_3, hx10_3, hx16_3, hx8_3, hco3, htie, hden1, hlin, hcon⟩
        · exact ⟨(st1 + st2) + st3, se, stepN_trans (stepN_trans hr1 hr2) hre, hpe,
            cost_le_compilerBound _ _ (by rw [hco2'] at hce; exact CostVec.le_trans hce ⟨by decide, by decide, by decide, by decide⟩),
            fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
        · have hco3' : s3.cost = {{ alu := 46, mem := 32, branch := 10, mulDiv := 1 }} := by rw [hco3, hco2']; rfl
          rcases exec_select_mode payload hlen hmax htie s3 hc3 hm3 hp3 hx1_3 hx10_3 hx16_3 hx8_3 with
            ⟨st4, se, hre, hpe, hx10e, hce, _⟩ | ⟨st4, s4, isMax, hr4, hp4, hc4, hx1_4, hx16_4, hx18_4, hco4, h24, h28⟩
          · exact ⟨((st1 + st2) + st3) + st4, se, stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hre, hpe,
              cost_le_compilerBound _ _ (by rw [hco3'] at hce; exact CostVec.le_trans hce ⟨by decide, by decide, by decide, by decide⟩),
              fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩
          · let tie := tieOfWord (payload[30]'(by omega))
            let isLarge := (tie == .largest)
            rcases exec_emit_out isMax isLarge s4 hc4 hp4 hx1_4 hx16_4 hx18_4 with
              ⟨st5, s5, hr5, hp5, hx10_5, hx11_5, hco5, hout5⟩
            have hcost5 : s5.cost.le {{ alu := {COMPILER_COST[0]}, mem := {COMPILER_COST[1]}, branch := {COMPILER_COST[2]}, mulDiv := {COMPILER_COST[3]} }} := by
              rw [hco5]; rw [hco3'] at hco4
              exact CostVec.le_trans (CostVec.add_le_add hco4 (CostVec.le_refl _)) ⟨by decide, by decide, by decide, by decide⟩
            let bud : BudgetExpr :=
              {{ linNum := (payload[31]'(by omega)).toNat, linDen := (payload[32]'(by omega)).toNat,
                 logMul := (payload[33]'(by omega)).toNat, quadMul := (payload[34]'(by omega)).toNat,
                 constVal := (payload[35]'(by omega)).toNat }}
            have hdecSpec := decodeSpecWire_extremum payload isMax hlen
              hast.h0 hast.h1 hast.h4 hast.h5 hast.h6 hast.h7 hast.h8 hast.h9 hast.h10 hast.h11 hast.h12
              hast.h13 hast.h14 hast.h15 hast.h16 hast.h17 hast.h18 hast.h19 hast.h20 hast.h21 hast.h22
              hast.h23 h24 hast.h25 hast.h26 hast.h27 h28 hast.h29 htie hden1
            refine ⟨(((st1 + st2) + st3) + st4) + st5, s5,
              stepN_trans (stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4) hr5,
              hp5, cost_le_compilerBound _ _ hcost5, fun _ => ?_⟩
            refine ⟨extremumSpec isMax (payload[2]'(by omega)).toNat (payload[3]'(by omega)).toNat tie bud,
              extremumWords isMax isLarge, extremumBound, hdecSpec, ?_,
              extremum_totalCorrect isMax _ _ tie bud,
              extremum_withinBudget isMax _ _ tie bud hden1 hlin hcon,
              extremum_nonVacuous isMax _ _ h1min hlemm hmaxm tie bud⟩
            have hx11_to : (s5.getReg .x11).toNat = 29 := by rw [hx11_5]; rfl
            rw [hx11_to, hout5]
            exact decodeCompilerOutWire_extremum isMax isLarge
  · obtain ⟨st, se, hre, hpe, hce, hx10e⟩ := compiler_exec_wrong_len payload hlen hmax
    exact ⟨st, se, hre, hpe, hce, fun h0 => absurd (hx10e.symm.trans h0) (by decide)⟩

private def witnessPayload : List Word :=
  [ 0#64, 1#64, 1#64, 1024#64, 0#64, 1#64, 0#64, 0#64,
    2#64, 2#64, 2#64, 4#64, 0#64, 2#64, 0#64,
    8#64, 0#64, 0#64, 2#64, 0#64, 2#64, 3#64,
    3#64, 0#64, 4#64, 0#64, 3#64, 0#64, 7#64, 0#64,
    1#64, 10#64, 1#64, 0#64, 0#64, 10#64 ]

private theorem compiler_nontrivial :
    ∃ (payload : List Word) (spec : WrelaSpec) (steps : Nat) (s' : MachineState),
      1 ≤ payload.length ∧
      payload.length ≤ MAX_ARRAY_LEN ∧
      decodeSpecWire payload = some spec ∧
      stepN steps (initMachineState compilerWords payload 0#64 0#64 0#64 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (compilerCostBound.eval payload.length) ∧
      s'.getReg .x10 = 0#64 := by
  have hlen : witnessPayload.length = 36 := rfl
  have hmax : witnessPayload.length ≤ MAX_ARRAY_LEN := by decide
  have hdec : decodeSpecWire witnessPayload =
      some (extremumSpec false 1 1024 .smallest {{ linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 }}) :=
    decodeSpecWire_extremum_raw false 1#64 1024#64 1#64 10#64 1#64 0#64 0#64 10#64 (by decide) (by decide)
  rcases exec_check_ast witnessPayload hlen hmax with
    ⟨_, _, _, _, _, _, hfail⟩ | ⟨st1, s1, hr1, hp1, hc1, hm1, hx1_1, hx10_1, hx16_1, hco1, _⟩
  · exact absurd ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hfail
  · rcases exec_check_bounds witnessPayload hlen hmax s1 hc1 hm1 hp1 hx1_1 hx10_1 hx16_1 with
      ⟨_, _, _, _, _, _, hfail⟩ | ⟨st2, s2, hr2, hp2, hc2, hm2, hx1_2, hx10_2, hx16_2, hco2, _, _, _⟩
    · exact absurd ⟨by simp [witnessPayload], by simp [witnessPayload], by simp [witnessPayload, MAX_ARRAY_LEN]⟩ hfail
    · have hco2' : s2.cost = {{ alu := 42, mem := 28, branch := 5, mulDiv := 0 }} := by rw [hco2, hco1]; rfl
      rcases exec_check_tie_budget witnessPayload hlen hmax s2 hc2 hm2 hp2 hx1_2 hx10_2 hx16_2 with
        ⟨_, _, _, _, _, _, hfail⟩ | ⟨st3, s3, hr3, hp3, hc3, hm3, hx1_3, hx10_3, hx16_3, hx8_3, hco3, htie, _, _, _⟩
      · exact absurd ⟨by simp [witnessPayload], by simp [witnessPayload], by simp [witnessPayload], by simp [witnessPayload], by simp [witnessPayload]⟩ hfail
      · have hco3' : s3.cost = {{ alu := 46, mem := 32, branch := 10, mulDiv := 1 }} := by rw [hco3, hco2']; rfl
        rcases exec_select_mode witnessPayload hlen hmax htie s3 hc3 hm3 hp3 hx1_3 hx10_3 hx16_3 hx8_3 with
          ⟨_, _, _, _, _, _, hfail⟩ | ⟨st4, s4, isMax, hr4, hp4, hc4, hx1_4, hx16_4, hx18_4, hco4, _, _⟩
        · exact absurd (Or.inl ⟨rfl, rfl⟩) hfail
        · rcases exec_emit_out isMax (tieOfWord (witnessPayload[30]'(by omega)) == .largest) s4 hc4 hp4 hx1_4 hx16_4 hx18_4 with
            ⟨st5, s5, hr5, hp5, hx10_5, _, hco5, _⟩
          have hcost5 : s5.cost.le {{ alu := {COMPILER_COST[0]}, mem := {COMPILER_COST[1]}, branch := {COMPILER_COST[2]}, mulDiv := {COMPILER_COST[3]} }} := by
            rw [hco5]; rw [hco3'] at hco4
            exact CostVec.le_trans (CostVec.add_le_add hco4 (CostVec.le_refl _)) ⟨by decide, by decide, by decide, by decide⟩
          exact ⟨witnessPayload, _, (((st1 + st2) + st3) + st4) + st5, s5, by decide, hmax, hdec,
            stepN_trans (stepN_trans (stepN_trans (stepN_trans hr1 hr2) hr3) hr4) hr5,
            hp5, cost_le_compilerBound _ _ hcost5, hx10_5⟩

private theorem list_len_16 {{α : Type}}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : α) (tl : List α) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: tl).length =
      tl.length + 16 := rfl

private theorem compilerWords_len : compilerWords.length = {len(words)} := by
  unfold compilerWords
  repeat rw [list_len_16]
  rfl

theorem compiler_sound :
    Wrela.Constitution.CompilerSound compilerWords compilerCostBound :=
  ⟨by decide, Nat.le_trans (Nat.le_of_eq compilerWords_len) (by decide),
   fun payload _ hmax => compiler_exec_sound payload hmax, compiler_nontrivial⟩
"""












def main() -> int:
    ap = argparse.ArgumentParser(description="Generate Stage-2 verified RV64IM compiler C.bin.")
    ap.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    args = ap.parse_args()

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    asm, instrs = build_compiler()
    words = [ins.word for ins in instrs]
    (out_dir / "prog.bin").write_bytes(b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words))
    (out_dir / "cost.txt").write_text(cost_csv(*COMPILER_COST) + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(emit_solution_lean(asm, instrs), encoding="utf-8")
    print(f"Wrote C.bin + cost.txt + Solution.lean to {out_dir} ({len(words)} instructions)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
