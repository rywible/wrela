#!/usr/bin/env python3
"""Shared Stage-2 RV64IM assembler, exact simulator, canonical wire builders,
and verified Lean 4 target-family + wire-decoder proof library for `C.bin` & `K1.bin`.

Covers ALL 8 pure `procgen.rs` families:
  1. SumMod64        (wire len 28,  9 instrs, 4n+5)
  2. CountPred(op)   (wire len 32, 10 instrs, 5n+5, all 6 CmpOps)
  3. Argmin(tie)     (wire len 36, 15 instrs, 6n+3, all 3 TiePolicies; + 2-instr n=1 fast path)
  4. Argmax(tie)     (wire len 36, 15 instrs, 6n+3, all 3 TiePolicies; + 2-instr n=1 fast path)
  5. Contains(op)    (wire len 41, 10 instrs, 4n+4, all 6 CmpOps)
  6. DotProduct      (wire len 42, 13 instrs, 7n+6, multi-array equal-len require)
  7. FirstIndex(op)  (wire len 65, 10 instrs, 4n+6, all 6 CmpOps)
  8. BinarySearch    (wire len 76, 17 instrs, 10*log2(n)+14, sorted require)
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Bit-exact RV64IM instruction encoders (matching `WrelaCore.Isa.Rv64.encode`)
# ---------------------------------------------------------------------------

def enc_r(f7: int, rs2: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return (
        ((f7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (op & 0x7F)
    )


def enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (op & 0x7F)
    )


def enc_s(imm: int, rs2: int, rs1: int, f3: int, op: int = 0x23) -> int:
    u = imm & 0xFFF
    return (
        (((u >> 5) & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | ((u & 0x1F) << 7)
        | (op & 0x7F)
    )


def enc_b(imm: int, rs2: int, rs1: int, f3: int, op: int = 0x63) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"bad B-imm: {imm}"
    u = imm & 0x1FFF
    return (
        (((u >> 12) & 1) << 31)
        | (((u >> 5) & 0x3F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | (((u >> 1) & 0xF) << 8)
        | (((u >> 11) & 1) << 7)
        | (op & 0x7F)
    )


def enc_u(imm20: int, rd: int, op: int = 0x37) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def enc_j(imm: int, rd: int, op: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"bad J-imm: {imm}"
    u = imm & 0x1FFFFF
    return (
        (((u >> 20) & 1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | (op & 0x7F)
    )


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def XOR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def MUL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)
def DIVU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x5, rd, 0x33)
def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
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
    """Split a 32-bit word into `(hi20, lo12)` unsigned BitVec values for `LUI + ADDI`."""
    val &= 0xFFFFFFFF
    lo12 = val & 0xFFF
    hi20 = ((val + 0x800) >> 12) & 0xFFFFF if lo12 >= 0x800 else (val >> 12) & 0xFFFFF
    lo_s = lo12 - 0x1000 if lo12 >= 0x800 else lo12
    assert (((hi20 << 12) + lo_s) & 0xFFFFFFFF) == val
    return hi20, lo12


def fmt_bv(width: int, val: int) -> str:
    return f"{val & ((1 << width) - 1)}#{width}"


def pack_u32_pair(lo: int, hi: int) -> int:
    return (lo & 0xFFFFFFFF) | ((hi & 0xFFFFFFFF) << 32)


def pack_inst_words(words: List[int]) -> List[int]:
    out: List[int] = []
    for i in range(0, len(words), 2):
        lo = words[i] & 0xFFFFFFFF
        hi = (words[i + 1] & 0xFFFFFFFF) if i + 1 < len(words) else 0
        out.append(lo | (hi << 32))
    return out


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


@dataclass
class AsmInstr:
    op: str
    args: Tuple[int, ...]
    label_target: Optional[str] = None
    word: int = 0
    lean: str = ""


class Assembler:
    """Two-pass symbolic RV64IM assembler emitting both raw u32 words and Lean `Instr` terms."""

    def __init__(self) -> None:
        self.instrs: List[AsmInstr] = []
        self.labels: Dict[str, int] = {}

    def pc(self) -> int:
        return len(self.instrs)

    def label(self, name: str) -> int:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.instrs)
        return len(self.instrs)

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
            elif op == "ANDI":
                ins.word = ANDI(a[0], a[1], a[2])
                ins.lean = f".ANDI .x{a[0]} .x{a[1]} {fmt_bv(12, a[2])}"
            elif op == "SLLI":
                ins.word = SLLI(a[0], a[1], a[2])
                ins.lean = f".SLLI .x{a[0]} .x{a[1]} {fmt_bv(6, a[2])}"
            elif op == "SRLI":
                ins.word = SRLI(a[0], a[1], a[2])
                ins.lean = f".SRLI .x{a[0]} .x{a[1]} {fmt_bv(6, a[2])}"
            elif op == "LUI":
                ins.word = LUI(a[0], a[1])
                ins.lean = f".LUI .x{a[0]} {fmt_bv(20, a[1])}"
            elif op == "ADD":
                ins.word = ADD(a[0], a[1], a[2])
                ins.lean = f".ADD .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "SUB":
                ins.word = SUB(a[0], a[1], a[2])
                ins.lean = f".SUB .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "XOR":
                ins.word = XOR(a[0], a[1], a[2])
                ins.lean = f".XOR .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "OR":
                ins.word = OR(a[0], a[1], a[2])
                ins.lean = f".OR .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "MUL":
                ins.word = MUL(a[0], a[1], a[2])
                ins.lean = f".MUL .x{a[0]} .x{a[1]} .x{a[2]}"
            elif op == "DIVU":
                ins.word = DIVU(a[0], a[1], a[2])
                ins.lean = f".DIVU .x{a[0]} .x{a[1]} .x{a[2]}"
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


# ---------------------------------------------------------------------------
# Exact Python RV64IM simulator (matching `WrelaCore.Isa.Rv64.step`) for self-tests
# ---------------------------------------------------------------------------

CODE_BASE = 0x80000000
HALT_ADDR = 0x80001000
IN_BASE = 0x40000000
OUT_BASE = 0x40004000
EFFECT_BASE = 0x40006000
INIT_SP = 0x4000FFF0
RAM_BASE = 0x40000000
RAM_END = 0x40010000
MASK64 = (1 << 64) - 1


def sext(val: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    return ((val & ((1 << bits) - 1)) ^ sign) - sign


def sim_rv64(
    words: List[int],
    in_words: List[int],
    meta_args: Optional[List[int]] = None,
    mode: str = "pure",
    max_steps: int = 20000,
) -> Tuple[int, int, Dict[int, int], Tuple[int, int, int, int]]:
    """Simulate an RV64IM binary under Wrela's flat-memory ABI.
    Returns `(x10, x11, out_mem_words, (alu, mem, branch, mulDiv))`.
    """
    regs = [0] * 32
    regs[1] = HALT_ADDR
    regs[2] = INIT_SP
    regs[10] = IN_BASE
    regs[16] = OUT_BASE
    if mode == "machine":
        regs[11] = len(in_words) & MASK64
        regs[17] = EFFECT_BASE
    else:
        ma = meta_args if meta_args is not None else [len(in_words)]
        for i, v in enumerate(ma[:5]):
            regs[11 + i] = v & MASK64

    mem: Dict[int, int] = {}
    for k, w in enumerate(in_words):
        mem[IN_BASE + 8 * k] = w & MASK64

    pc = CODE_BASE
    alu = mem_c = br = md = 0
    steps = 0

    while pc != HALT_ADDR:
        steps += 1
        assert steps <= max_steps, f"simulator exceeded {max_steps} steps at pc={pc:#x}"
        assert (pc - CODE_BASE) % 4 == 0, f"unaligned pc {pc:#x}"
        idx = (pc - CODE_BASE) // 4
        assert 0 <= idx < len(words), f"pc out of code bounds: {pc:#x} (idx={idx}, len={len(words)})"
        w = words[idx] & 0xFFFFFFFF
        op = w & 0x7F
        rd = (w >> 7) & 0x1F
        f3 = (w >> 12) & 0x7
        rs1 = (w >> 15) & 0x1F
        rs2 = (w >> 20) & 0x1F
        f7 = (w >> 25) & 0x7F
        next_pc = (pc + 4) & MASK64

        if op == 0x13:  # OP-IMM
            imm = sext((w >> 20) & 0xFFF, 12)
            sh = (w >> 20) & 0x3F
            if f3 == 0x0: res = (regs[rs1] + imm) & MASK64
            elif f3 == 0x4: res = (regs[rs1] ^ (imm & MASK64)) & MASK64
            elif f3 == 0x7: res = (regs[rs1] & (imm & MASK64)) & MASK64
            elif f3 == 0x1: res = (regs[rs1] << sh) & MASK64
            elif f3 == 0x5: res = (regs[rs1] >> sh) & MASK64
            else: raise RuntimeError(f"unsupported OP-IMM f3={f3} w={w:#x}")
            if rd != 0: regs[rd] = res
            alu += 1
        elif op == 0x33:  # OP
            a, b = regs[rs1], regs[rs2]
            if f7 == 0x00 and f3 == 0x0: res = (a + b) & MASK64; alu += 1
            elif f7 == 0x20 and f3 == 0x0: res = (a - b) & MASK64; alu += 1
            elif f7 == 0x00 and f3 == 0x4: res = (a ^ b) & MASK64; alu += 1
            elif f7 == 0x00 and f3 == 0x6: res = (a | b) & MASK64; alu += 1
            elif f7 == 0x01 and f3 == 0x0: res = (a * b) & MASK64; md += 1
            elif f7 == 0x01 and f3 == 0x5: res = MASK64 if b == 0 else (a // b); md += 1
            else: raise RuntimeError(f"unsupported OP f7={f7:#x} f3={f3} w={w:#x}")
            if rd != 0: regs[rd] = res
        elif op == 0x37:  # LUI
            imm20 = (w >> 12) & 0xFFFFF
            res = sext(imm20 << 12, 32) & MASK64
            if rd != 0: regs[rd] = res
            alu += 1
        elif op == 0x03 and f3 == 0x3:  # LD
            imm = sext((w >> 20) & 0xFFF, 12)
            addr = (regs[rs1] + imm) & MASK64
            assert RAM_BASE <= addr and addr + 8 <= RAM_END and addr % 8 == 0, f"bad LD addr {addr:#x}"
            if rd != 0: regs[rd] = mem.get(addr, 0)
            mem_c += 1
        elif op == 0x23 and f3 == 0x3:  # SD
            imm12 = ((w >> 25) << 5) | ((w >> 7) & 0x1F)
            addr = (regs[rs1] + sext(imm12, 12)) & MASK64
            assert RAM_BASE <= addr and addr + 8 <= RAM_END and addr % 8 == 0, f"bad SD addr {addr:#x}"
            mem[addr] = regs[rs2] & MASK64
            mem_c += 1
        elif op == 0x63:  # BRANCH
            imm13 = (
                (((w >> 31) & 1) << 12)
                | (((w >> 7) & 1) << 11)
                | (((w >> 25) & 0x3F) << 5)
                | (((w >> 8) & 0xF) << 1)
            )
            off = sext(imm13, 13)
            a, b = regs[rs1], regs[rs2]
            if f3 == 0x0: take = a == b
            elif f3 == 0x1: take = a != b
            elif f3 == 0x6: take = a < b
            elif f3 == 0x7: take = a >= b
            else: raise RuntimeError(f"unsupported BRANCH f3={f3}")
            if take:
                next_pc = (pc + off) & MASK64
            br += 1
        elif op == 0x6F:  # JAL
            imm21 = (
                (((w >> 31) & 1) << 20)
                | (((w >> 12) & 0xFF) << 12)
                | (((w >> 20) & 1) << 11)
                | (((w >> 21) & 0x3FF) << 1)
            )
            off = sext(imm21, 21)
            if rd != 0: regs[rd] = (pc + 4) & MASK64
            next_pc = (pc + off) & MASK64
            br += 1
        elif op == 0x67 and f3 == 0x0:  # JALR
            imm = sext((w >> 20) & 0xFFF, 12)
            tgt = ((regs[rs1] + imm) & ~1) & MASK64
            if rd != 0: regs[rd] = (pc + 4) & MASK64
            next_pc = tgt
            br += 1
        else:
            raise RuntimeError(f"unsupported opcode {op:#x} w={w:#x} at pc={pc:#x}")
        pc = next_pc

    out_words = {
        (addr - OUT_BASE) // 8: val
        for addr, val in mem.items()
        if OUT_BASE <= addr < OUT_BASE + 8 * 1024
    }
    return regs[10], regs[11], out_words, (alu, mem_c, br, md)


# ---------------------------------------------------------------------------
# Canonical target binaries across ALL 8 pure procgen.rs families
# ---------------------------------------------------------------------------

CMP_OP_NAMES = ["eq", "ne", "lt", "le", "gt", "ge"]


def cmp_branch_word(op: int, off: int, negate: bool = False) -> int:
    """Bit-exact comparison branch on `(x29, x12)` for `CmpOp` `0..5`."""
    if op == 0:   w = BEQ(29, 12, off)
    elif op == 1: w = BNE(29, 12, off)
    elif op == 2: w = BLTU(29, 12, off)
    elif op == 3: w = BGEU(12, 29, off)
    elif op == 4: w = BLTU(12, 29, off)
    elif op == 5: w = BGEU(29, 12, off)
    else: raise ValueError(f"bad cmp op {op}")
    return (w ^ 0x1000) if negate else w


def cmp_negate(op: int) -> int:
    return (op ^ 1) if op < 2 else (7 - op)


TARGET_SUM_WORDS: List[int] = [
    ADDI(5, 0, 0),
    SLLI(11, 11, 3),
    ADD(11, 10, 11),
    LD(29, 10, 0),
    ADD(5, 5, 29),
    ADDI(10, 10, 8),
    BLTU(10, 11, -12),
    ADDI(10, 5, 0),
    JALR(0, 1, 0),
]

TARGET_EXT_FIXED: Dict[int, int] = {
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

TARGET_EXT_W7: Dict[Tuple[bool, bool], int] = {
    (False, False): BGEU(29, 5, 12),
    (False, True):  BLTU(5, 29, 12),
    (True, False):  BGEU(5, 29, 12),
    (True, True):   BLTU(29, 5, 12),
}

TARGET_EXT_SINGLE_WORDS: List[int] = [
    ADDI(10, 0, 0),
    JALR(0, 1, 0),
]


def target_ext_words(is_max: bool, is_large: bool) -> List[int]:
    w7 = TARGET_EXT_W7[(is_max, is_large)]
    return [TARGET_EXT_FIXED[i] if i != 7 else w7 for i in range(15)]


def target_count_words(op: int) -> List[int]:
    return [
        ADDI(5, 0, 0),
        SLLI(11, 11, 3),
        ADD(11, 10, 11),
        LD(29, 10, 0),
        cmp_branch_word(op, 8, negate=True),
        ADDI(5, 5, 1),
        ADDI(10, 10, 8),
        BLTU(10, 11, -16),
        ADDI(10, 5, 0),
        JALR(0, 1, 0),
    ]


def target_contains_words(op: int) -> List[int]:
    return [
        SLLI(11, 11, 3),
        ADD(11, 10, 11),
        LD(29, 10, 0),
        cmp_branch_word(op, 20, negate=False),
        ADDI(10, 10, 8),
        BLTU(10, 11, -12),
        ADDI(10, 0, 0),
        JALR(0, 1, 0),
        ADDI(10, 0, 1),
        JALR(0, 1, 0),
    ]


TARGET_DOT_WORDS: List[int] = [
    ADDI(5, 0, 0),
    SLLI(6, 11, 3),
    ADD(7, 10, 6),
    ADDI(28, 7, 0),
    LD(29, 10, 0),
    LD(30, 7, 0),
    MUL(29, 29, 30),
    ADD(5, 5, 29),
    ADDI(10, 10, 8),
    ADDI(7, 7, 8),
    BLTU(10, 28, -24),
    ADDI(10, 5, 0),
    JALR(0, 1, 0),
]


def target_first_words(op: int) -> List[int]:
    return [
        ADDI(5, 10, 0),
        SLLI(6, 11, 3),
        ADD(6, 10, 6),
        LD(29, 5, 0),
        cmp_branch_word(op, 12, negate=False),
        ADDI(5, 5, 8),
        BLTU(5, 6, -12),
        SUB(10, 5, 10),
        SRLI(10, 10, 3),
        JALR(0, 1, 0),
    ]


TARGET_BSEARCH_WORDS: List[int] = [
    ADDI(5, 0, 0),
    ADDI(6, 11, 0),
    ADD(7, 5, 6),
    SRLI(7, 7, 1),
    SLLI(28, 7, 3),
    ADD(28, 10, 28),
    LD(29, 28, 0),
    BEQ(29, 12, 32),
    BLTU(29, 12, 12),
    ADDI(6, 7, 0),
    JAL(0, 8),
    ADDI(5, 7, 1),
    BLTU(5, 6, -40),
    ADDI(10, 11, 0),
    JALR(0, 1, 0),
    ADDI(10, 7, 0),
    JALR(0, 1, 0),
]


# ---------------------------------------------------------------------------
# Canonical spec wire encoders (matching `crates/wrela-spec/src/lean_emit.rs`)
# ---------------------------------------------------------------------------

def wire_sum(min_l: int, max_l: int, tie: int, bud: Tuple[int, int, int, int, int]) -> List[int]:
    return [
        0, 1, min_l, max_l, 0, 1, 0, 0, 1,
        2, 0, 4, 0, 15, 0, 0, 2, 0, 3, 0, 7, 0,
        tie, *bud,
    ]


def wire_count(min_l: int, max_l: int, op: int, tie: int, bud: Tuple[int, int, int, int, int]) -> List[int]:
    return [
        0, 1, min_l, max_l, 1, 1, 0, 0, 1,
        2, 0, 4, 0, 16, 0, 0, 2, 0, 2, op, 3, 0, 7, 0, 1, 0,
        tie, *bud,
    ]


def wire_extremum(is_max: bool, min_l: int, max_l: int, tie: int, bud: Tuple[int, int, int, int, int]) -> List[int]:
    a, b = (7, 4) if is_max else (4, 7)
    return [
        0, 1, min_l, max_l, 0, 1, 0, 0, 2,
        2, 2, 4, 0, 2, 0,
        8, 0, 0, 2, 0, 2, 3, 3, 0, a, 0, 3, 0, b, 0,
        tie, *bud,
    ]


def wire_contains(min_l: int, max_l: int, op: int, tie: int, bud: Tuple[int, int, int, int, int]) -> List[int]:
    return [
        0, 1, min_l, max_l, 1, 1, 0, 0, 2,
        2, 3, 4, 0, 0, 1,
        7, 2, 0, 4, 0, 0, 1, 9, 0, 0, 2, 0, 2, op, 3, 0, 7, 0, 1, 0,
        tie, *bud,
    ]


def wire_dot(
    min0: int, max0: int, min1: int, max1: int, tie: int, bud: Tuple[int, int, int, int, int]
) -> List[int]:
    return [
        0, 2, min0, max0, min1, max1, 0, 1, 0, 1,
        2, 0, 2, 0, 2, 1,
        1,
        2, 0, 4, 0, 15, 0, 0, 2, 0, 8, 2, 3, 0, 7, 0, 3, 1, 7, 0,
        tie, *bud,
    ]


def wire_first(min_l: int, max_l: int, op: int, tie: int, bud: Tuple[int, int, int, int, int]) -> List[int]:
    neg = cmp_negate(op)
    return [
        0, 1, min_l, max_l, 1, 1, 0, 0, 1,
        5, 4, 4,
        2, 2, 4, 0, 2, 0,
        2, op, 3, 0, 4, 0, 1, 0,
        8, 0, 0, 4, 0, 2, neg, 3, 0, 7, 0, 1, 0,
        4,
        2, 0, 4, 0, 2, 0,
        8, 0, 0, 2, 0, 2, neg, 3, 0, 7, 0, 1, 0,
        tie, *bud,
    ]


def wire_bsearch(min_l: int, max_l: int, bud: Tuple[int, int, int, int, int]) -> List[int]:
    return [
        0, 1, min_l, max_l, 1, 1, 0, 1,
        8, 0, 0, 2, 0, 8, 7, 0, 2, 0, 2, 3, 3, 0, 7, 1, 3, 0, 7, 0,
        3,
        2, 3, 4, 0, 2, 0,
        6, 2, 2, 4, 0, 2, 0, 2, 0, 3, 0, 4, 0, 1, 0,
        6, 2, 0, 4, 0, 2, 0, 8, 0, 0, 2, 0, 2, 1, 3, 0, 7, 0, 1, 0,
        0, *bud,
    ]


# ---------------------------------------------------------------------------
# Stage-2 K1.bin structured proof-certificate commitment (`proof_payload`)
# ---------------------------------------------------------------------------

CERT_MAGIC_HI = 0x57524C41  # "WRLA" = 1465011265 (matches k1_checker.wrela.spec!)
CERT_MAGIC_LO = 0x4B310001  # "K1\x00\x01"
CERT_MAGIC = (CERT_MAGIC_HI << 32) | CERT_MAGIC_LO
CERT_SEED = CERT_MAGIC_HI
CERT_MULT = 1315
CERT_ADD = 17

FAM_ARGMIN = 1
FAM_ARGMAX = 2
FAM_SUM = 3
FAM_COUNT = 4
FAM_CONTAINS = 5
FAM_DOT = 6
FAM_FIRST = 7
FAM_BSEARCH = 8


def make_family_tag(family_id: int, mode_subtag: int, cand_word_count: int) -> int:
    return ((family_id & 0xFFFF) << 32) | ((mode_subtag & 0xFFFF) << 16) | (cand_word_count & 0xFFFF)


def compute_cert_digest(prefix_words: List[int]) -> int:
    h = CERT_SEED & MASK64
    for w in prefix_words:
        h = (((h ^ (w & MASK64)) * CERT_MULT) + CERT_ADD) & MASK64
    return h


def make_cert_words(prefix_words: List[int], family_id: int, mode_subtag: int, cand_word_count: int) -> List[int]:
    return [
        CERT_MAGIC,
        make_family_tag(family_id, mode_subtag, cand_word_count),
        compute_cert_digest(prefix_words),
    ]


# ---------------------------------------------------------------------------
# Lean 4 chunked-fetch & Zkr seed-free proof emitter
# ---------------------------------------------------------------------------

def emit_chunked_fetch_and_noseed(prog_name: str, instrs: List[AsmInstr], chunk_sz: int = 16) -> str:
    chunks = [instrs[i:i + chunk_sz] for i in range(0, len(instrs), chunk_sz)]
    lines: List[str] = []
    for ci, ch in enumerate(chunks):
        ws = ", ".join(f"0x{ins.word & 0xFFFFFFFF:08x}#32" for ins in ch)
        lines.append(f"private def pwChunk{ci} : List InstWord := [{ws}]")
    m = len(chunks) - 1
    lines.append(f"private def pwTail{m} : List InstWord := pwChunk{m}")
    for ci in range(m - 1, -1, -1):
        lines.append(f"private def pwTail{ci} : List InstWord := pwChunk{ci} ++ pwTail{ci + 1}")
    args = " ".join(f"x{i}" for i in range(chunk_sz))
    cons = " :: ".join(f"x{i}" for i in range(chunk_sz))
    lst = ", ".join(f"x{i}" for i in range(chunk_sz))
    lines.append(f"""
private theorem append_chunk {{α : Type}} ({args} : α) (t1 t2 : List α) (h : t1 = t2) :
    {cons} :: t1 = [{lst}] ++ t2 := by
  subst h; rfl
""")
    proof_expr = "rfl"
    for _ in range(m):
        underscores = " ".join("_" for _ in range(chunk_sz))
        proof_expr = f"append_chunk {underscores} _ _ ({proof_expr})"
    lines.append(f"private theorem pw_eq_tail0 : {prog_name} = pwTail0 :=\n  {proof_expr}")
    tail_names = ", ".join(f"pwTail{ci}" for ci in range(len(chunks)))
    lines.append(
        f"private theorem {prog_name}_len : {prog_name}.length = {len(instrs)} := by\n"
        f"  rw [pw_eq_tail0]; simp only [{tail_names}, List.length_append]; rfl"
    )
    # Seed-free theorem via `decode_encode` over 16-word chunks (O(N), instant, zero `decode` reduction!)
    for ci, ch in enumerate(chunks):
        insts = ", ".join(ins.lean for ins in ch)
        lines.append(f"private def pwChunkInstrs{ci} : List Instr := [{insts}]")
        lines.append(
            f"private theorem pwChunk{ci}_noSeed : ∀ w ∈ pwChunk{ci}, isSeedWord w = false :=\n"
            f"  noSeed_of_map_encode pwChunkInstrs{ci} rfl (fun i hi => by\n"
            f"    simp only [pwChunkInstrs{ci}, List.mem_cons, List.not_mem_nil, or_false] at hi\n"
            f"    rcases hi with " + " | ".join("rfl" for _ in ch) + " <;> (unfold Instr.validEncoding; decide))"
        )
    lines.append(
        f"private theorem pwTail{m}_noSeed : ∀ w ∈ pwTail{m}, isSeedWord w = false := pwChunk{m}_noSeed"
    )
    for ci in range(m - 1, -1, -1):
        lines.append(
            f"private theorem pwTail{ci}_noSeed : ∀ w ∈ pwTail{ci}, isSeedWord w = false := fun w hw => by\n"
            f"  rcases List.mem_append.mp hw with h1 | h2\n"
            f"  · exact pwChunk{ci}_noSeed w h1\n"
            f"  · exact pwTail{ci + 1}_noSeed w h2"
        )
    lines.append(
        f"private theorem {prog_name}_noSeed : ∀ w ∈ {prog_name}, isSeedWord w = false :=\n"
        f"  pw_eq_tail0 ▸ pwTail0_noSeed"
    )
    lines.append("""
private theorem getElem?_append_shift {α : Type} (xs ys : List α) (n j : Nat)
    (h : xs.length = n) : (xs ++ ys)[n + j]? = ys[j]? := by
  subst h
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
""")
    lines.append(
        f"private theorem pw_tail_0 (j : Nat) : {prog_name}[0 + j]? = pwTail0[j]? := by\n"
        f"  rw [Nat.zero_add, pw_eq_tail0]"
    )
    for ci in range(1, len(chunks)):
        lines.append(
            f"private theorem pw_tail_{ci} (j : Nat) : {prog_name}[{chunk_sz * ci} + j]? = pwTail{ci}[j]? := by\n"
            f"  have h := pw_tail_{ci - 1} ({chunk_sz} + j)\n"
            f"  rw [show {chunk_sz * (ci - 1)} + ({chunk_sz} + j) = {chunk_sz * ci} + j by omega] at h\n"
            f"  rw [h]; exact getElem?_append_shift pwChunk{ci - 1} pwTail{ci} {chunk_sz} j rfl"
        )
    lines.append(f"""
private theorem fetch_chunk (chunk tail : List InstWord) (base j : Nat) (w : InstWord) (i : Instr)
    (htail : {prog_name}[base + j]? = (chunk ++ tail)[j]?)
    (hj : j < chunk.length) (hc : chunk[j]? = some w) (hw : encode i = w)
    (hb : 4 * (base + j) < 2 ^ 64) :
    loadWords CODE_BASE {prog_name} (CODE_BASE + BitVec.ofNat 64 (4 * (base + j))) = some (encode i) := by
  rw [loadWords_at CODE_BASE {prog_name} (base + j) hb, htail, List.getElem?_append_left hj, hc, hw]

private theorem fetch_last (chunk : List InstWord) (base j : Nat) (w : InstWord) (i : Instr)
    (htail : {prog_name}[base + j]? = chunk[j]?)
    (hc : chunk[j]? = some w) (hw : encode i = w)
    (hb : 4 * (base + j) < 2 ^ 64) :
    loadWords CODE_BASE {prog_name} (CODE_BASE + BitVec.ofNat 64 (4 * (base + j))) = some (encode i) := by
  rw [loadWords_at CODE_BASE {prog_name} (base + j) hb, htail, hc, hw]
""")
    for k, ins in enumerate(instrs):
        ci = k // chunk_sz
        j = k % chunk_sz
        base = ci * chunk_sz
        if ci < m:
            lines.append(
                f"private theorem hc{k} : loadWords CODE_BASE {prog_name} (CODE_BASE + BitVec.ofNat 64 (4 * {k})) = some (encode ({ins.lean})) :=\n"
                f"  fetch_chunk pwChunk{ci} pwTail{ci + 1} {base} {j} _ _ (pw_tail_{ci} {j}) (by decide) rfl rfl (by decide)"
            )
        else:
            lines.append(
                f"private theorem hc{k} : loadWords CODE_BASE {prog_name} (CODE_BASE + BitVec.ofNat 64 (4 * {k})) = some (encode ({ins.lean})) :=\n"
                f"  fetch_last pwChunk{ci} {base} {j} _ _ (pw_tail_{ci} {j}) rfl rfl (by decide)"
            )
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Lean 4 Shared Core Helpers
# ---------------------------------------------------------------------------

LEAN_CORE_HELPERS = r"""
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

private theorem eval_log_bound (g c n : Nat) :
    AxisBound.eval { linNum := 0, linDen := 1, logMul := g, quadMul := 0, constVal := c } n = g * natLog2 n + c := by
  simp [AxisBound.eval, ceilDiv_one]

private theorem eval_const_bound (c n : Nat) :
    AxisBound.eval { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := c } n = c := by
  unfold AxisBound.eval ceilDiv; simp

private theorem axis_eval_le_ceil_lin (a : AxisBound) (hden : 1 ≤ a.linDen) (n : Nat) :
    a.eval n ≤ ceilDiv a.linNum a.linDen * n + a.logMul * natLog2 n + a.quadMul * n * n + a.constVal := by
  unfold AxisBound.eval
  have h1 : ceilDiv (a.linNum * n) a.linDen ≤ ceilDiv a.linNum a.linDen * n := by
    unfold ceilDiv
    have hne : (a.linDen == 0) = false := by cases h : a.linDen <;> simp_all
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hpos : 0 < a.linDen := by omega
    have hmul : a.linNum ≤ ((a.linNum + a.linDen - 1) / a.linDen) * a.linDen := by
      have hdm := Nat.div_add_mod (a.linNum + a.linDen - 1) a.linDen
      have hlt := Nat.mod_lt (a.linNum + a.linDen - 1) hpos
      rw [Nat.mul_comm] at hdm; omega
    have hmn : a.linNum * n ≤ a.linDen * (((a.linNum + a.linDen - 1) / a.linDen) * n) := by
      rw [Nat.mul_comm a.linDen, Nat.mul_right_comm]; exact Nat.mul_le_mul_right n hmul
    rw [Nat.div_le_iff_le_mul_add_pred hpos]; omega
  omega

private theorem axis_eval_ge_lin_log_const (actLin actLog actConst : Nat) (a : AxisBound)
    (hden : 1 ≤ a.linDen)
    (hlin : actLin * a.linDen ≤ a.linNum)
    (hlog : actLog ≤ a.logMul)
    (hcon : actConst ≤ a.constVal) (n : Nat) :
    actLin * n + actLog * natLog2 n + actConst ≤ a.eval n := by
  unfold AxisBound.eval ceilDiv
  have hne : (a.linDen == 0) = false := by cases h : a.linDen <;> simp_all
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < a.linDen := by omega
  have h1 : actLin * n ≤ (a.linNum * n + a.linDen - 1) / a.linDen := by
    rw [Nat.le_div_iff_mul_le hpos]
    have h2 : actLin * n * a.linDen = (actLin * a.linDen) * n := by rw [Nat.mul_right_comm]
    rw [h2]
    have h3 : (actLin * a.linDen) * n ≤ a.linNum * n := Nat.mul_le_mul_right n hlin
    omega
  have h4 : actLog * natLog2 n ≤ a.logMul * natLog2 n := Nat.mul_le_mul_right _ hlog
  omega

private theorem budget_lin_within (totLin totConst : Nat) (b : BudgetExpr)
    (hden : 1 ≤ b.linDen) (hlin : totLin * b.linDen ≤ b.linNum) (hcon : totConst ≤ b.constVal) (n : Nat) :
    totLin * n + totConst ≤ b.eval n := by
  unfold BudgetExpr.eval ceilDiv
  have hne : (b.linDen == 0) = false := by cases h : b.linDen <;> simp_all
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hpos : 0 < b.linDen := by omega
  have h1 : totLin * n ≤ (b.linNum * n + b.linDen - 1) / b.linDen := by
    rw [Nat.le_div_iff_mul_le hpos]
    have h2 : totLin * n * b.linDen = (totLin * b.linDen) * n := by rw [Nat.mul_right_comm]
    rw [h2]
    have h3 : (totLin * b.linDen) * n ≤ b.linNum * n := Nat.mul_le_mul_right n hlin
    omega
  omega

private theorem totalCorrect_pure_cost_mono {d : PureSpecDef} {words : List InstWord}
    {b1 b2 : CostBound}
    (htc : TotalCorrect (.pure d) words b1)
    (hval2 : b2.valid)
    (hdom : ∀ n, (b1.eval n).le (b2.eval n)) :
    TotalCorrect (.pure d) words b2 := by
  rcases htc with ⟨⟨_, harr, hall⟩, hlen, hdef⟩
  refine ⟨⟨hval2, harr, fun inp et st hdi => ?_⟩, hlen, fun inp hdi => ?_⟩
  · obtain ⟨steps, s', hrun, hpc, hcost, hv⟩ := hall inp et st hdi
    exact ⟨steps, s', hrun, hpc, CostVec.le_trans hcost (hdom _), hv⟩
  · obtain ⟨steps, s', hrun, hpc, hcost, hv⟩ := hdef inp hdi
    exact ⟨steps, s', hrun, hpc, CostVec.le_trans hcost (hdom _), hv⟩

private theorem denotePureValid_of_unique {d : PureSpecDef} {inp : PureInput} {ans : Word}
    (hout : d.outWords = 1)
    (hens : denotePureEnsures d inp [ans])
    (huniq : ∀ v : Word, denotePureEnsures d inp [v] → v = ans) :
    denotePureValid d inp [ans] := by
  unfold denotePureValid
  cases d.tie with
  | any => exact hens
  | smallest =>
    refine ⟨hout, hens, fun v hv hve => ?_⟩
    have heq := huniq v hve
    subst heq
    exact Nat.lt_irrefl _ hv
  | largest =>
    refine ⟨hout, hens, fun v hv hve => ?_⟩
    have heq := huniq v hve
    subst heq
    exact Nat.lt_irrefl _ hv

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

private theorem ptr_add_nat (k d : Nat) (hkd : k + d ≤ MAX_ARRAY_LEN) (hd : 8 * d < 2048) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * d)) =
      IN_BASE + BitVec.ofNat 64 (8 * (k + d)) := by
  apply BitVec.eq_of_toNat_eq
  have hse : (BitVec.signExtend 64 (BitVec.ofNat 12 (8 * d))).toNat = 8 * d := by
    rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 12 (8 * d)).msb = false := by
      rw [BitVec.msb_eq_decide]
      have ht : (BitVec.ofNat 12 (8 * d)).toNat = 8 * d := Nat.mod_eq_of_lt (by omega)
      rw [ht]; exact decide_eq_false (by omega)
    simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, Nat.add_zero]
    have ht : (BitVec.ofNat 12 (8 * d)).toNat = 8 * d := Nat.mod_eq_of_lt (by omega)
    rw [ht]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : IN_BASE.toNat + 8 * k + 8 * d < 2 ^ 64 := by
    have hib : IN_BASE.toNat = 0x40000000 := rfl
    have hma : MAX_ARRAY_LEN = 1024 := rfl
    omega
  rw [BitVec.toNat_add, ptr_toNat k (by omega), hse, ptr_toNat (k + d) hkd, Nat.mod_eq_of_lt h2]
  omega

private theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) :=
  ptr_add_nat k 1 hk (by decide)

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

private theorem code_pc_add4 (k : Nat) (_hk : k < 1020) :
    (CODE_BASE + BitVec.ofNat 64 (4 * k)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h4 : (4#64 : Word).toNat = 4 := rfl
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h4, hcb]
  omega

private theorem word_and_even_mask (w : Word) (heven : w.toNat % 2 = 0) :
    (w &&& 0xfffffffffffffffe#64) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    have h0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
      simp [heven]
    rw [h0, Bool.false_and]
  | succ i' =>
    have hmask : ∀ j : Fin 64, 1 ≤ j.val → (0xfffffffffffffffe#64 : Word).getLsbD j.val = true := by decide
    rw [hmask ⟨i' + 1, hi⟩ (Nat.succ_le_succ (Nat.zero_le _)), Bool.and_true]

private theorem code_pc_mask (k : Nat) (_hk : k < 1020) :
    ((CODE_BASE + BitVec.ofNat 64 (4 * k) + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) =
      CODE_BASE + BitVec.ofNat 64 (4 * k) := by
  rw [add_zero_imm]
  apply word_and_even_mask
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hcb]
  omega

private theorem code_pc_aligned (k : Nat) (hk : k < 1020) :
    isAlignedPC ((CODE_BASE + BitVec.ofNat 64 (4 * k) + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64) = true := by
  rw [code_pc_mask k hk]
  unfold isAlignedPC
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  have hval : (CODE_BASE + BitVec.ofNat 64 (4 * k)).toNat = 0x80000000 + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hcb]; omega
  rw [hval]; exact decide_eq_true (by omega)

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

private theorem not_ult_eq_ule (a b : Word) : (!BitVec.ult a b) = BitVec.ule b a := by
  unfold BitVec.ult BitVec.ule
  by_cases h : a.toNat < b.toNat
  · have h2 : ¬ b.toNat ≤ a.toNat := by omega
    simp [h, h2]
  · have h2 : b.toNat ≤ a.toNat := by omega
    simp [h, h2]

private def cmpNeg : CmpOp → CmpOp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

private theorem evalCmp_cmpNeg (op : CmpOp) (a b : Word) :
    evalCmp (cmpNeg op) a b = !(evalCmp op a b) := by
  cases op with
  | eq => simp [cmpNeg, evalCmp, bne]
  | ne => simp [cmpNeg, evalCmp, bne]
  | lt => simp [cmpNeg, evalCmp, not_ult_eq_ule]
  | le =>
    simp only [cmpNeg, evalCmp]
    rw [← not_ult_eq_ule b a, Bool.not_not]
  | gt => simp [cmpNeg, evalCmp, not_ult_eq_ule]
  | ge =>
    simp only [cmpNeg, evalCmp]
    rw [← not_ult_eq_ule a b, Bool.not_not]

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
  | zero => simp [Nat.add_zero]
  | succ j' =>
    have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
    have h1 := hrest j' hj'
    have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
    rw [heq]
    have houtBase : OUT_BASE.toNat = 0x40004000 := rfl
    have hmaxArr : MAX_ARRAY_LEN = 1024 := rfl
    have ha : (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤ 2 ^ 64 := by
      rw [out_toNat idx (by omega)]; omega
    have hb : (OUT_BASE + BitVec.ofNat 64 (8 * ((idx + 1) + j'))).toNat + 8 ≤ 2 ^ 64 := by
      rw [out_toNat ((idx + 1) + j') (by omega)]; omega
    have hdisj :
        (OUT_BASE + BitVec.ofNat 64 (8 * idx)).toNat + 8 ≤
          (OUT_BASE + BitVec.ofNat 64 (8 * ((idx + 1) + j'))).toNat := by
      rw [out_toNat idx (by omega), out_toNat ((idx + 1) + j') (by omega)]; omega
    rw [readDword_writeDword_disjoint m _ _ v ha hb (Or.inl hdisj)]
    exact h1

private theorem readOutWords_of_outMatches {m : Word → BitVec 8} {ws : List Word}
    (h : OutMatches m 0 ws) : readOutWords m ws.length = ws := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  rw [readOutWords_getElem m ws.length i hi2]
  have h1 := h i hi2
  rw [Nat.zero_add] at h1
  exact h1

private theorem tie_of_le2 {w : Word} (h : w.toNat ≤ 2) :
    w = 0#64 ∨ w = 1#64 ∨ w = 2#64 := by
  have hn : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 := by omega
  rcases hn with h0 | h1 | h2
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h2))

private def tieOfWord (w : Word) : TiePolicy :=
  if w == 0#64 then .any else if w == 1#64 then .smallest else .largest

private theorem tie_isLarge_iff (w : Word) (h : w.toNat ≤ 2) :
    (tieOfWord w == .largest) = (w == 2#64) := by
  rcases tie_of_le2 h with rfl | rfl | rfl <;> rfl

private theorem cmp_of_le5 {w : Word} (h : w.toNat ≤ 5) :
    w = 0#64 ∨ w = 1#64 ∨ w = 2#64 ∨ w = 3#64 ∨ w = 4#64 ∨ w = 5#64 := by
  have hn : w.toNat = 0 ∨ w.toNat = 1 ∨ w.toNat = 2 ∨ w.toNat = 3 ∨ w.toNat = 4 ∨ w.toNat = 5 := by omega
  rcases hn with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h1))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h5)))))

private def cmpOfWord (w : Word) : CmpOp :=
  if w == 0#64 then .eq
  else if w == 1#64 then .ne
  else if w == 2#64 then .lt
  else if w == 3#64 then .le
  else if w == 4#64 then .gt
  else .ge

private def cmpWord : CmpOp → Word
  | .eq => 0#64
  | .ne => 1#64
  | .lt => 2#64
  | .le => 3#64
  | .gt => 4#64
  | .ge => 5#64

private theorem decodeCmpOpWire_cmpOfWord {w : Word} (h : w.toNat ≤ 5) :
    decodeCmpOpWire w = some (cmpOfWord w) := by
  rcases cmp_of_le5 h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem cmpNeg_word_eq (op : CmpOp) :
    cmpWord (cmpNeg op) = if BitVec.ult (cmpWord op) 2#64 then (cmpWord op) ^^^ 1#64 else 7#64 - cmpWord op := by
  cases op <;> rfl

private theorem decodeCmpOpWire_cmpWord (op : CmpOp) :
    decodeCmpOpWire (cmpWord op) = some op := by
  cases op <;> rfl

private def cmpBranchInstr (op : CmpOp) (off : BitVec 13) (neg : Bool) : Instr :=
  match op, neg with
  | .eq, false => .BEQ  .x29 .x12 off
  | .eq, true  => .BNE  .x29 .x12 off
  | .ne, false => .BNE  .x29 .x12 off
  | .ne, true  => .BEQ  .x29 .x12 off
  | .lt, false => .BLTU .x29 .x12 off
  | .lt, true  => .BGEU .x29 .x12 off
  | .le, false => .BGEU .x12 .x29 off
  | .le, true  => .BLTU .x12 .x29 off
  | .gt, false => .BLTU .x12 .x29 off
  | .gt, true  => .BGEU .x12 .x29 off
  | .ge, false => .BGEU .x29 .x12 off
  | .ge, true  => .BLTU .x29 .x12 off

private theorem step_cmpBranch (op : CmpOp) (off : BitVec 13) (neg : Bool) (s : MachineState)
    (x y : Word) (hcode : s.code s.pc = some (encode (cmpBranchInstr op off neg)))
    (hv : off.toNat % 2 = 0)
    (halign : isAlignedPC (s.pc + BitVec.signExtend 64 off) = true)
    (hx29 : s.getReg .x29 = x) (hx12 : s.getReg .x12 = y) :
    StepPC s (if (if neg then !(evalCmp op x y) else evalCmp op x y)
              then s.pc + BitVec.signExtend 64 off else s.pc + 4#64)
      { alu := 0, mem := 0, branch := 1, mulDiv := 0 } := by
  cases op <;> cases neg
  · have hs := step_BEQ s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; exact mk_step_pc hs
  · have hs := step_BNE s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; simpa [evalCmp, bne] using mk_step_pc hs
  · have hs := step_BNE s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; exact mk_step_pc hs
  · have hs := step_BEQ s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; simpa [evalCmp, bne] using mk_step_pc hs
  · have hs := step_BLTU s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; exact mk_step_pc hs
  · have hs := step_BGEU s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; exact mk_step_pc hs
  · have hs := step_BGEU s .x12 .x29 off hcode hv (fun _ => halign)
    rw [hx29, hx12, not_ult_eq_ule] at hs; exact mk_step_pc hs
  · have hs := step_BLTU s .x12 .x29 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs
    have hnot : (!(BitVec.ule x y)) = BitVec.ult y x := by
      rw [← not_ult_eq_ule y x, Bool.not_not]
    simpa [evalCmp, hnot] using mk_step_pc hs
  · have hs := step_BLTU s .x12 .x29 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; exact mk_step_pc hs
  · have hs := step_BGEU s .x12 .x29 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs; exact mk_step_pc hs
  · have hs := step_BGEU s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12, not_ult_eq_ule] at hs; exact mk_step_pc hs
  · have hs := step_BLTU s .x29 .x12 off hcode hv (fun _ => halign)
    rw [hx29, hx12] at hs
    have hnot : (!(BitVec.ule y x)) = BitVec.ult x y := by
      rw [← not_ult_eq_ule x y, Bool.not_not]
    simpa [evalCmp, hnot] using mk_step_pc hs

private theorem bv64_add_one_nat (c : Nat) :
    BitVec.ofNat 64 c + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem bv64_add_one_lt (m : Nat) (_hm : m + 1 < 2 ^ 64) :
    BitVec.ofNat 64 m + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (m + 1) :=
  bv64_add_one_nat m

private theorem nat_log2_div2 (d : Nat) (h : 2 ≤ d) : Nat.log2 d = Nat.log2 (d / 2) + 1 := by
  rw [Nat.log2_def]; simp [h]

private theorem nat_log2_zero_eq_one (d : Nat) (h1 : 1 ≤ d) (h0 : Nat.log2 d = 0) : d = 1 := by
  by_cases h2 : 2 ≤ d
  · have := nat_log2_div2 d h2; omega
  · omega

private theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : 2 ≤ a
    · have hb : 2 ≤ b := by omega
      rw [nat_log2_div2 a ha, nat_log2_div2 b hb]
      have := ih (a / 2) (by omega) (b := b / 2) (by omega)
      omega
    · have h0 : Nat.log2 a = 0 := by rw [Nat.log2_def]; simp [ha]
      omega

private theorem bv64_mid_calc (lo hi : Nat) (hsum : lo + hi < 2 ^ 64) :
    BitVec.ushiftRight (BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) 1 = BitVec.ofNat 64 ((lo + hi) / 2) := by
  apply BitVec.eq_of_toNat_eq
  have hadd : (BitVec.ofNat 64 lo + BitVec.ofNat 64 hi).toNat = lo + hi := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  change ((BitVec.ofNat 64 lo + BitVec.ofNat 64 hi) >>> 1).toNat = (BitVec.ofNat 64 ((lo + hi) / 2)).toNat
  rw [BitVec.toNat_ushiftRight, hadd, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ult_ofNat (a b : Nat) (ha : a ≤ MAX_ARRAY_LEN) (hb : b ≤ MAX_ARRAY_LEN) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult; rw [bv64_toNat_ofNat_lt a ha, bv64_toNat_ofNat_lt b hb]

private theorem isSeedWord_of_encode {w : InstWord} (i : Instr)
    (hv : i.validEncoding) (hw : encode i = w) : isSeedWord w = false := by
  subst hw; unfold isSeedWord; rw [decode_encode i hv]

private theorem noSeed_of_map_encode {ws : List InstWord} (is : List Instr)
    (heq : ws = is.map encode) (hv : ∀ i ∈ is, i.validEncoding) :
    ∀ w ∈ ws, isSeedWord w = false := by
  intro w hw
  rw [heq] at hw
  rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
  exact isSeedWord_of_encode i (hv i hi) rfl

private theorem word_add_one_ne_self (x : Word) : x + 1#64 ≠ x := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at h1
  have hv1 : (1#64 : Word).toNat = 1 := rfl
  rw [hv1] at h1
  have hlt := x.isLt
  omega
"""


# ---------------------------------------------------------------------------
# Lean 4 Verified Target Families (ALL 8 Pure procgen.rs Families + n=1 Ext!)
# ---------------------------------------------------------------------------

LEAN_TARGET_SUM = r"""
/-! ### Target Family 1: SumMod64 (9 RV64IM instructions, 4n+5) -/

private def sumSpec (minLen maxLen : Nat) (tie : TiePolicy) (bud : BudgetExpr) : WrelaSpec :=
  .pure
    { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
      scalarCount := 0
      outWords    := 1
      outIsArray  := false
      requires    := []
      ensures     := [.cmp .eq (.outWord 0) (.sumRange (.lit 0#64) (.arrLen 0) (.arrElem 0 (.bvar 0)))]
      tie         := tie
      budget      := bud }

private def sumWords : List InstWord :=
  [ 0x00000293#32, 0x00359593#32, 0x00b505b3#32, 0x00053e83#32,
    0x01d282b3#32, 0x00850513#32, 0xfeb56ae3#32, 0x00028513#32, 0x00008067#32 ]

private def sumBound : CostBound :=
  { alu    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }
    mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem sum_fetch (k : Nat) (w : InstWord) (i : Instr)
    (hk : sumWords[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE sumWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE sumWords k hb, hk, hw]

private theorem sum_noSeed : ∀ w ∈ sumWords, isSeedWord w = false :=
  noSeed_of_map_encode
    [.ADDI .x5 .x0 0#12, .SLLI .x11 .x11 3#6, .ADD .x11 .x10 .x11, .LD .x29 .x10 0#12,
     .ADD .x5 .x5 .x29, .ADDI .x10 .x10 8#12, .BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12)),
     .ADDI .x10 .x5 0#12, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Instr.validEncoding; decide))

private theorem sum_totalCorrect (minLen maxLen : Nat) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (sumSpec minLen maxLen tie bud) sumWords sumBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) sum_noSeed
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha] at haLen
    | nil =>
      cases hs : inp.scalars with
      | cons _ _ => simp [hs] at hsLen
      | nil =>
        have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
        rw [hinp]
        have hc0 := sum_fetch 0 _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
        have hc1 := sum_fetch 1 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
        have hc2 := sum_fetch 2 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
        have hc3 := sum_fetch 3 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
        have hc4 := sum_fetch 4 _ (.ADD  .x5  .x5  .x29) rfl rfl (by decide)
        have hc5 := sum_fetch 5 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
        have hc6 := sum_fetch 6 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
        have hc7 := sum_fetch 7 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
        have hc8 := sum_fetch 8 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        let f : Word → Word := fun v => xs.getD v.toNat 0#64
        have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (acc : Word)
            (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
            s.code = loadWords CODE_BASE sumWords → s.mem = initMemWords IN_BASE xs →
            s.pc = CODE_BASE + 12#64 → s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) → s.getReg .x5 = acc →
            ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 28#64 ∧
              s'.code = loadWords CODE_BASE sumWords ∧ s'.getReg .x1 = HALT_ADDR ∧
              s'.getReg .x5 = sumRangeAux rem k acc f ∧
              s'.cost.le (s.cost + { alu := 2 * rem, mem := rem, branch := rem, mulDiv := 0 }) := by
          intro rem; induction rem with
          | zero => intro _ _ _ _ h1r; omega
          | succ rem' ih =>
            intro s k acc hsum _ hsc hsm hpc hx1 hx10 hx11 hx5
            have hk_lt : k < xs.length := by omega
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
              (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hc3) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE sumWords := hcd1'.trans hsc
            have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
              rw [reg_eq hr1, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
            obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
              (step_ADD s1 .x5 .x5 .x29 (by rw [hcd1, hp1]; exact hc4))
            have hp2 : s2.pc = CODE_BASE + 20#64 := by rw [hp2', hp1]; rfl
            have hcd2 : s2.code = loadWords CODE_BASE sumWords := hcd2'.trans hcd1
            have hx5_2 : s2.getReg .x5 = acc + f (BitVec.ofNat 64 k) := by
              rw [reg_eq hr2, reg_ne hr1 .x5 (by decide), hx5, hx29]
              simp only [f, bv64_toNat_ofNat_lt k (by omega), getD_eq hk_lt]
            obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
              (step_ADDI s2 .x10 .x10 8#12 (by rw [hcd2, hp2]; exact hc5))
            have hp3 : s3.pc = CODE_BASE + 24#64 := by rw [hp3', hp2]; rfl
            have hcd3 : s3.code = loadWords CODE_BASE sumWords := hcd3'.trans hcd2
            have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
              rw [reg_eq hr3, reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide), hx10]
              exact ptr_add8 k (by omega)
            have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
              rw [reg_ne hr3 .x11 (by decide), reg_ne hr2 .x11 (by decide), reg_ne hr1 .x11 (by decide), hx11]
            obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
              (step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12)) (by rw [hcd3, hp3]; exact hc6)
                (by decide) (fun _ => by rw [hp3]; rfl))
            have hult : BitVec.ult (s3.getReg .x10) (s3.getReg .x11) = decide (k + 1 < xs.length) := by
              rw [hx10_3, hx11_3]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
            have hrun4 : stepN 4 s = some s4 := by
              rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
            cases rem' with
            | zero =>
              have hnl : ¬ (k + 1 < xs.length) := by omega
              refine ⟨4, s4, hrun4,
                by rw [hp4', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp3]; rfl,
                hcd4'.trans hcd3, (hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))),
                by rw [hr4 .x5, reg_ne hr3 .x5 (by decide), hx5_2]; rfl,
                by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
            | succ rem'' =>
              have hlt : k + 1 < xs.length := by omega
              obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hcoe⟩ :=
                ih s4 (k + 1) (acc + f (BitVec.ofNat 64 k)) (by omega) (by omega)
                  (hcd4'.trans hcd3) (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hsm))))
                  (by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl)
                  ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))))
                  ((hr4 .x10).trans hx10_3) ((hr4 .x11).trans hx11_3) ((hr4 .x5).trans ((reg_ne hr3 .x5 (by decide)).trans hx5_2))
              refine ⟨4 + str, se, stepN_trans hrun4 hrr, hpe, hce, hx1e, hx5e, ?_⟩
              rw [hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha', hm', hb', hd'⟩ := hcoe
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha' hm' hb' hd' ⊢ <;> omega
        let s0 := initPureState sumWords { arrays := [xs], scalars := [] }
        obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
          (step_ADDI s0 .x5 .x0 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc0))
        have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
        have hcd1 : p1.code = loadWords CODE_BASE sumWords := hcd1'
        obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
          (step_SLLI p1 .x11 .x11 3#6 (by rw [hcd1, hp1]; exact hc1))
        have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
        have hcd2 : p2.code = loadWords CODE_BASE sumWords := hcd2'.trans hcd1
        obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
          (step_ADD p2 .x11 .x10 .x11 (by rw [hcd2, hp2]; exact hc2))
        have hx11_3 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          rw [reg_eq hr3, reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide), initPureState_x10,
              reg_eq hr2, reg_ne hr1 .x11 (by decide)]
          exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
        have hrun_pro : stepN 3 s0 = some p3 := by
          rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
        have hp3_c : p3.cost = { alu := 3, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco3, hco2, hco1]; rfl
        obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hcod⟩ :=
          hloop xs.length p3 0 0#64 (by omega) h1len (hcd3'.trans hcd2)
            (hm3'.trans (hm2'.trans (hm1'.trans (by simp [s0]))))
            (by rw [hp3', hp2]; rfl)
            ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _))))
            ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans (by rw [initPureState_x10]; rfl))))
            hx11_3
            ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans ((reg_eq hr1).trans (by rfl))))
        obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r⟩ := mk_step_reg (by decide)
          (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hc7))
        have he1_pc : e1.pc = CODE_BASE + 32#64 := by rw [he1_pc', hpd]; rfl
        have he1_x1 : e1.getReg .x1 = HALT_ADDR := (reg_ne he1_r .x1 (by decide)).trans hx1d
        have he2r := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd'.trans hcd, he1_pc]; exact hc8) (by rw [he1_x1]; rfl)
        rw [MachineState.setReg_x0] at he2r
        obtain ⟨sf, he2, he2_pc', _, _, he2_c, he2_r⟩ := mk_step_pc he2r
        have hx10f : sf.getReg .x10 = sumRangeAux xs.length 0 0#64 f := by
          rw [he2_r .x10, reg_eq he1_r, hx5d, add_zero_imm]
        refine ⟨(3 + stl) + 2, sf,
          stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 sf he2, stepN_zero]),
          by rw [he2_pc', he1_x1]; rfl, ?_, ?_⟩
        · rw [he2_c, he1_c]; rw [hp3_c] at hcod; obtain ⟨ha', hm', hb', hd'⟩ := hcod
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, sumBound, ceilDiv_one,
            CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha' hm' hb' hd' ⊢ <;> omega
        · simp only [Bool.false_eq_true, ↓reduceIte]
          apply denotePureValid_of_unique rfl
          · refine ⟨rfl, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero,
                hx10f, bv64_toNat_ofNat_lt xs.length hmax]
              change (sumRangeAux xs.length 0 0#64 f == sumRangeAux (xs.length - 0) 0 0#64 f) = true
              simp
            · exact absurd hp' List.not_mem_nil
          · intro v hve
            have h1 := hve.2 _ (List.mem_cons_self ..)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero,
              bv64_toNat_ofNat_lt xs.length hmax] at h1
            have heq := eq_of_beq h1
            rw [hx10f]; simpa [f] using heq

private theorem sum_withinBudget (minLen maxLen : Nat) (tie : TiePolicy) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlin : 4 * bud.linDen ≤ bud.linNum) (hcon : 5 ≤ bud.constVal) :
    WithinBudget (sumSpec minLen maxLen tie bud) sumBound := by
  unfold sumSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : sumBound.totalSteps n = 4 * n + 5 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, sumBound, eval_lin_bound]; omega
  rw [htot]
  exact budget_lin_within 4 5 bud hden hlin hcon n

private theorem sum_nonVacuous (minLen maxLen : Nat) (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen)
    (hmax : maxLen ≤ MAX_ARRAY_LEN) (tie : TiePolicy) (bud : BudgetExpr) :
    NonVacuous (sumSpec minLen maxLen tie bud) := by
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate minLen 0#64], scalars := [] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp; omega, fun _ hp => absurd hp List.not_mem_nil⟩
    intro i hi _
    cases i with
    | zero => simp [MAX_ARRAY_LEN] at hmax ⊢; omega
    | succ _ => simp at hi
  · intro inp _
    let rhs := evalExpr (EvalEnv.ofPure inp []) (.sumRange (.lit 0#64) (.arrLen 0) (.arrElem 0 (.bvar 0)))
    refine ⟨[rhs + 1#64], rfl, fun hens => ?_⟩
    have h1' := hens.2 _ (List.mem_cons_self ..)
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1'
    exact word_add_one_ne_self rhs (eq_of_beq h1')
"""

LEAN_TARGET_COUNT = r"""
/-! ### Target Family 2: CountPred(op) (10 RV64IM instructions, 5n+5, all 6 CmpOps) -/

private def countSpec (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) : WrelaSpec :=
  .pure
    { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
      scalarCount := 1
      outWords    := 1
      outIsArray  := false
      requires    := []
      ensures     := [.cmp .eq (.outWord 0) (.countRange (.lit 0#64) (.arrLen 0) (.cmp op (.arrElem 0 (.bvar 0)) (.scalar 0)))]
      tie         := tie
      budget      := bud }

private def countWords (op : CmpOp) : List InstWord :=
  [ 0x00000293#32, 0x00359593#32, 0x00b505b3#32, 0x00053e83#32,
    encode (cmpBranchInstr op 8#13 true),
    0x00128293#32, 0x00850513#32, 0xfeb568e3#32, 0x00028513#32, 0x00008067#32 ]

private def countBound : CostBound :=
  { alu    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 4 }
    mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem count_noSeed (op : CmpOp) : ∀ w ∈ countWords op, isSeedWord w = false :=
  noSeed_of_map_encode
    [.ADDI .x5 .x0 0#12, .SLLI .x11 .x11 3#6, .ADD .x11 .x10 .x11, .LD .x29 .x10 0#12,
     cmpBranchInstr op 8#13 true, .ADDI .x5 .x5 1#12, .ADDI .x10 .x10 8#12,
     .BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 16)), .ADDI .x10 .x5 0#12, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · trivial
      · cases op <;> (unfold cmpBranchInstr Instr.validEncoding; decide)
      · trivial
      · trivial
      · unfold Instr.validEncoding; decide
      · trivial
      · trivial)

private theorem count_fetch (op : CmpOp) (k : Nat) (w : InstWord) (i : Instr)
    (hk : (countWords op)[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE (countWords op) (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE (countWords op) k hb, hk, hw]

private theorem count_totalCorrect (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (countSpec minLen maxLen op tie bud) (countWords op) countBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by cases op <;> decide)
    (fun _ h => h.2.2.2.2.2.2.2.1) (count_noSeed op)
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha] at haLen
    | nil =>
      cases hs : inp.scalars with
      | nil => simp [hs] at hsLen
      | cons arg srest =>
        cases srest with
        | cons _ _ => simp [hs] at hsLen
        | nil =>
          have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = { arrays := [xs], scalars := [arg] } := by cases inp; simp_all
          rw [hinp]
          have hc0 := count_fetch op 0 _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
          have hc1 := count_fetch op 1 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
          have hc2 := count_fetch op 2 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
          have hc3 := count_fetch op 3 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
          have hc4 : loadWords CODE_BASE (countWords op) (CODE_BASE + BitVec.ofNat 64 (4 * 4)) =
              some (encode (cmpBranchInstr op 8#13 true)) :=
            count_fetch op 4 _ (cmpBranchInstr op 8#13 true) rfl rfl (by decide)
          have hc5 := count_fetch op 5 _ (.ADDI .x5  .x5  1#12) rfl rfl (by decide)
          have hc6 := count_fetch op 6 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
          have hc7 := count_fetch op 7 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
          have hc8 := count_fetch op 8 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
          have hc9 := count_fetch op 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          let f : Word → Bool := fun v => evalCmp op (xs.getD v.toNat 0#64) arg
          have hloop : ∀ (rem : Nat) (s : MachineState) (k acc : Nat)
              (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE (countWords op) → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 12#64 → s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
              s.getReg .x12 = arg → s.getReg .x5 = BitVec.ofNat 64 acc →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 32#64 ∧
                s'.code = loadWords CODE_BASE (countWords op) ∧ s'.getReg .x1 = HALT_ADDR ∧
                s'.getReg .x5 = BitVec.ofNat 64 (countRangeAux rem k acc f) ∧
                s'.cost.le (s.cost + { alu := 2 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k acc hsum _ hsc hsm hpc hx1 hx10 hx11 hx12 hx5
              have hk_lt : k < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hc3) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE (countWords op) := hcd1'.trans hsc
              have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
                rw [reg_eq hr1, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
              have hx12_1 : s1.getReg .x12 = arg := (reg_ne hr1 .x12 (by decide)).trans hx12
              have hx5_1 : s1.getReg .x5 = BitVec.ofNat 64 acc := (reg_ne hr1 .x5 (by decide)).trans hx5
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
                step_cmpBranch op 8#13 true s1 (xs[k]'hk_lt) arg (by rw [hcd1, hp1]; exact hc4)
                  (by decide) (by rw [hp1]; rfl) hx29 hx12_1
              have hfk : f (BitVec.ofNat 64 k) = evalCmp op (xs[k]'hk_lt) arg := by
                simp only [f, bv64_toNat_ofNat_lt k (by omega), getD_eq hk_lt]
              -- Join at pc+24 (w6) with updated x5 = BitVec.ofNat 64 (if f k then acc + 1 else acc)
              have hjoin : ∃ stj sj, stepN stj s = some sj ∧ sj.pc = CODE_BASE + 24#64 ∧
                  sj.code = loadWords CODE_BASE (countWords op) ∧ sj.mem = initMemWords IN_BASE xs ∧
                  sj.getReg .x1 = HALT_ADDR ∧ sj.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                  sj.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧ sj.getReg .x12 = arg ∧
                  sj.getReg .x5 = BitVec.ofNat 64 (if f (BitVec.ofNat 64 k) then acc + 1 else acc) ∧
                  sj.cost.le (s.cost + { alu := 1, mem := 1, branch := 1, mulDiv := 0 }) := by
                cases hcond : evalCmp op (xs[k]'hk_lt) arg with
                | false =>
                  rw [hcond] at hp2'
                  refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                    by rw [hp2', hp1]; rfl, hcd2'.trans hcd1, hm2'.trans (hm1'.trans hsm),
                    (hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1),
                    (hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10),
                    (hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11),
                    (hr2 .x12).trans hx12_1,
                    by rw [hr2 .x5, hx5_1, hfk, hcond]; rfl,
                    by rw [hco2, hco1, CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl _) ⟨by decide, by decide, by decide, by decide⟩⟩
                | true =>
                  rw [hcond] at hp2'
                  have hp2 : s2.pc = CODE_BASE + 20#64 := by rw [hp2', hp1]; rfl
                  have hcd2 : s2.code = loadWords CODE_BASE (countWords op) := hcd2'.trans hcd1
                  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                    (step_ADDI s2 .x5 .x5 1#12 (by rw [hcd2, hp2]; exact hc5))
                  refine ⟨3, s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
                    by rw [hp3', hp2]; rfl, hcd3'.trans hcd2, hm3'.trans (hm2'.trans (hm1'.trans hsm)),
                    (reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)),
                    (reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)),
                    (reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)),
                    (reg_ne hr3 .x12 (by decide)).trans ((hr2 .x12).trans hx12_1),
                    by rw [reg_eq hr3, hr2 .x5, hx5_1, hfk, hcond]; exact bv64_add_one_nat acc,
                    by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; exact CostVec.le_refl _⟩
              obtain ⟨stj, sj, hrj, hpj, hcdj, hmj, hx1j, hx10j, hx11j, hx12j, hx5j, hcoj⟩ := hjoin
              obtain ⟨si, hsi, hpi', hcdi', hmi', hcoi, hri⟩ := mk_step_reg (by decide)
                (step_ADDI sj .x10 .x10 8#12 (by rw [hcdj, hpj]; exact hc6))
              have hpi : si.pc = CODE_BASE + 28#64 := by rw [hpi', hpj]; rfl
              have hcdi : si.code = loadWords CODE_BASE (countWords op) := hcdi'.trans hcdj
              have hx10i : si.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [reg_eq hri, hx10j]; exact ptr_add8 k (by omega)
              have hx11i : si.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
                (reg_ne hri .x11 (by decide)).trans hx11j
              obtain ⟨sb, hsb, hpb', hcdb', hmb', hcob, hrb⟩ := mk_step_pc
                (step_BLTU si .x10 .x11 (BitVec.ofNat 13 (8192 - 16)) (by rw [hcdi, hpi]; exact hc7)
                  (by decide) (fun _ => by rw [hpi]; rfl))
              have hult : BitVec.ult (si.getReg .x10) (si.getReg .x11) = decide (k + 1 < xs.length) := by
                rw [hx10i, hx11i]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
              have hrun_it : stepN (stj + 2) s = some sb :=
                stepN_trans hrj (by rw [stepN_cons 1 sj si hsi, stepN_cons 0 si sb hsb, stepN_zero])
              have hco_it : sb.cost.le (s.cost + { alu := 2, mem := 1, branch := 2, mulDiv := 0 }) := by
                rw [hcob, hcoi, CostVec.add_assoc]
                exact CostVec.le_trans (CostVec.add_le_add hcoj (CostVec.le_refl _)) (by rw [CostVec.add_assoc]; exact CostVec.le_refl _)
              let acc' := if f (BitVec.ofNat 64 k) then acc + 1 else acc
              cases rem' with
              | zero =>
                have hnl : ¬ (k + 1 < xs.length) := by omega
                refine ⟨stj + 2, sb, hrun_it,
                  by rw [hpb', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hpi]; rfl,
                  hcdb'.trans hcdi, (hrb .x1).trans ((reg_ne hri .x1 (by decide)).trans hx1j),
                  by rw [hrb .x5, reg_ne hri .x5 (by decide), hx5j]; rfl, hco_it⟩
              | succ rem'' =>
                have hlt : k + 1 < xs.length := by omega
                obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hcoe⟩ :=
                  ih sb (k + 1) acc' (by omega) (by omega) (hcdb'.trans hcdi) (hmb'.trans (hmi'.trans hmj))
                    (by rw [hpb', hult, decide_eq_true hlt]; simp only [↓reduceIte, hpi]; rfl)
                    ((hrb .x1).trans ((reg_ne hri .x1 (by decide)).trans hx1j))
                    ((hrb .x10).trans hx10i) ((hrb .x11).trans hx11i)
                    ((hrb .x12).trans ((reg_ne hri .x12 (by decide)).trans hx12j))
                    ((hrb .x5).trans ((reg_ne hri .x5 (by decide)).trans hx5j))
                refine ⟨(stj + 2) + str, se, stepN_trans hrun_it hrr, hpe, hce, hx1e, hx5e, ?_⟩
                exact costVec_le_add_le hco_it hcoe ⟨by simp; omega, by simp; omega, by simp; omega, by simp⟩
          let s0 := initPureState (countWords op) { arrays := [xs], scalars := [arg] }
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x0 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
          have hcd1 : p1.code = loadWords CODE_BASE (countWords op) := hcd1'
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_SLLI p1 .x11 .x11 3#6 (by rw [hcd1, hp1]; exact hc1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE (countWords op) := hcd2'.trans hcd1
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
            (step_ADD p2 .x11 .x10 .x11 (by rw [hcd2, hp2]; exact hc2))
          have hx11_3 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
            rw [reg_eq hr3, reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide), initPureState_x10,
                reg_eq hr2, reg_ne hr1 .x11 (by decide)]
            exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
          have hrun_pro : stepN 3 s0 = some p3 := by
            rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
          have hp3_c : p3.cost = { alu := 3, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco3, hco2, hco1]; rfl
          obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hcod⟩ :=
            hloop xs.length p3 0 0 (by omega) h1len (hcd3'.trans hcd2)
              (hm3'.trans (hm2'.trans (hm1'.trans (by simp [s0]))))
              (by rw [hp3', hp2]; rfl)
              ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _))))
              ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans (by rw [initPureState_x10]; rfl))))
              hx11_3
              ((reg_ne hr3 .x12 (by decide)).trans ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans (by simp [s0, pureMetaArgs]))))
              ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans ((reg_eq hr1).trans (by rfl))))
          obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r⟩ := mk_step_reg (by decide)
            (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hc8))
          have he1_pc : e1.pc = CODE_BASE + 36#64 := by rw [he1_pc', hpd]; rfl
          have he1_x1 : e1.getReg .x1 = HALT_ADDR := (reg_ne he1_r .x1 (by decide)).trans hx1d
          have he2r := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd'.trans hcd, he1_pc]; exact hc9) (by rw [he1_x1]; rfl)
          rw [MachineState.setReg_x0] at he2r
          obtain ⟨sf, he2, he2_pc', _, _, he2_c, he2_r⟩ := mk_step_pc he2r
          have hx10f : sf.getReg .x10 = BitVec.ofNat 64 (countRangeAux xs.length 0 0 f) := by
            rw [he2_r .x10, reg_eq he1_r, hx5d, add_zero_imm]
          refine ⟨(3 + stl) + 2, sf,
            stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 sf he2, stepN_zero]),
            by rw [he2_pc', he1_x1]; rfl, ?_, ?_⟩
          · rw [he2_c, he1_c]; rw [hp3_c] at hcod; obtain ⟨ha', hm', hb', hd'⟩ := hcod
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, countBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha' hm' hb' hd' ⊢ <;> omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply denotePureValid_of_unique rfl
            · refine ⟨rfl, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · simp only [evalPred, evalExpr, evalPredBool, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero,
                  hx10f, bv64_toNat_ofNat_lt xs.length hmax]
                change (BitVec.ofNat 64 (countRangeAux xs.length 0 0 f) == BitVec.ofNat 64 (countRangeAux (xs.length - 0) 0 0 f)) = true
                simp
              · exact absurd hp' List.not_mem_nil
            · intro v hve
              have h1 := hve.2 _ (List.mem_cons_self ..)
              simp only [evalPred, evalExpr, evalPredBool, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero,
                bv64_toNat_ofNat_lt xs.length hmax] at h1
              change (v == BitVec.ofNat 64 (countRangeAux xs.length 0 0 f)) = true at h1
              rw [hx10f]; exact eq_of_beq h1

private theorem count_withinBudget (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlin : 5 * bud.linDen ≤ bud.linNum) (hcon : 5 ≤ bud.constVal) :
    WithinBudget (countSpec minLen maxLen op tie bud) countBound := by
  unfold countSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : countBound.totalSteps n = 5 * n + 5 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, countBound, eval_lin_bound]; omega
  rw [htot]
  exact budget_lin_within 5 5 bud hden hlin hcon n

private theorem count_nonVacuous (minLen maxLen : Nat) (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen)
    (hmax : maxLen ≤ MAX_ARRAY_LEN) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) :
    NonVacuous (countSpec minLen maxLen op tie bud) := by
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate minLen 0#64], scalars := [0#64] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp; omega, fun _ hp => absurd hp List.not_mem_nil⟩
    intro i hi _
    cases i with
    | zero => simp [MAX_ARRAY_LEN] at hmax ⊢; omega
    | succ _ => simp at hi
  · intro inp _
    let rhs := evalExpr (EvalEnv.ofPure inp []) (.countRange (.lit 0#64) (.arrLen 0) (.cmp op (.arrElem 0 (.bvar 0)) (.scalar 0)))
    refine ⟨[rhs + 1#64], rfl, fun hens => ?_⟩
    have h1' := hens.2 _ (List.mem_cons_self ..)
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1'
    exact word_add_one_ne_self rhs (eq_of_beq h1')
"""

LEAN_TARGET_EXTREMUM = r"""
/-! ### Target Family 3 & 4: Argmin / Argmax (15 instrs, 6n+3; + 2-instr n=1 fast path) -/

private def extremumSpec (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy) (bud : BudgetExpr) : WrelaSpec :=
  .pure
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
      budget      := bud }

private def extremumW7Instr (isMax isLarge : Bool) : Instr :=
  match isMax, isLarge with
  | false, false => .BGEU .x29 .x5  12#13
  | false, true  => .BLTU .x5  .x29 12#13
  | true,  false => .BGEU .x5  .x29 12#13
  | true,  true  => .BLTU .x29 .x5  12#13

private def extremumWords (isMax isLarge : Bool) : List InstWord :=
  [ 0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32,
    0x00850393#32, 0x00b3fe63#32, 0x0003be83#32,
    encode (extremumW7Instr isMax isLarge),
    0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32,
    0x40a30533#32, 0x00355513#32, 0x00008067#32 ]

private def extremumBound : CostBound :=
  { alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
    mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private def extLe (isMax : Bool) (best x : Word) : Bool :=
  if isMax then BitVec.ule x best else BitVec.ule best x

private def extLt (isMax : Bool) (best x : Word) : Bool :=
  if isMax then BitVec.ult x best else BitVec.ult best x

private def extTieInv (isMax isLarge : Bool) (xs : List Word) (bound bi : Nat) : Prop :=
  if isLarge then ∀ j, bi < j → j < bound → extLt isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true
  else ∀ j, j < bi → extLt isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true

private theorem extLe_refl (isMax : Bool) (a : Word) : extLe isMax a a = true := by
  cases isMax <;> exact ule_refl a

private theorem extLe_trans {isMax : Bool} {a b c : Word}
    (h1 : extLe isMax a b = true) (h2 : extLe isMax b c = true) : extLe isMax a c = true := by
  cases isMax
  · exact ule_trans h1 h2
  · exact ule_trans h2 h1

private theorem extLe_of_lt {isMax : Bool} {a b : Word} (h : extLt isMax a b = true) : extLe isMax a b = true := by
  cases isMax <;> exact ule_of_ult h

private theorem extLe_of_not_lt {isMax : Bool} {a b : Word} (h : extLt isMax a b = false) : extLe isMax b a = true := by
  cases isMax <;> exact ule_of_not_ult h

private theorem extLt_of_lt_le {isMax : Bool} {a b c : Word}
    (h1 : extLt isMax a b = true) (h2 : extLe isMax b c = true) : extLt isMax a c = true := by
  cases isMax
  · exact ult_of_ult_ule h1 h2
  · exact ult_of_ule_ult h2 h1

private theorem extLt_not_le {isMax : Bool} {a b : Word}
    (h1 : extLt isMax a b = true) (h2 : extLe isMax b a = true) : False := by
  cases isMax
  · have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega
  · have := of_decide_eq_true h1; have := of_decide_eq_true h2; omega

private theorem ext_fetch (isMax isLarge : Bool) (k : Nat) (w : InstWord) (i : Instr)
    (hk : (extremumWords isMax isLarge)[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE (extremumWords isMax isLarge) (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE (extremumWords isMax isLarge) k hb, hk, hw]

private theorem ext_hc0 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) CODE_BASE = some (encode (.LD .x5 .x10 0#12)) := ext_fetch a b 0 _ _ rfl rfl (by decide)
private theorem ext_hc1 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 4#64) = some (encode (.ADDI .x6 .x10 0#12)) := ext_fetch a b 1 _ _ rfl rfl (by decide)
private theorem ext_hc2 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 8#64) = some (encode (.SLLI .x11 .x11 3#6)) := ext_fetch a b 2 _ _ rfl rfl (by decide)
private theorem ext_hc3 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 12#64) = some (encode (.ADD .x11 .x10 .x11)) := ext_fetch a b 3 _ _ rfl rfl (by decide)
private theorem ext_hc4 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 16#64) = some (encode (.ADDI .x7 .x10 8#12)) := ext_fetch a b 4 _ _ rfl rfl (by decide)
private theorem ext_hc5 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 20#64) = some (encode (.BGEU .x7 .x11 28#13)) := ext_fetch a b 5 _ _ rfl rfl (by decide)
private theorem ext_hc6 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 24#64) = some (encode (.LD .x29 .x7 0#12)) := ext_fetch a b 6 _ _ rfl rfl (by decide)
private theorem ext_hc7 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 28#64) = some (encode (extremumW7Instr a b)) := ext_fetch a b 7 _ _ rfl rfl (by decide)
private theorem ext_hc8 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 32#64) = some (encode (.ADDI .x5 .x29 0#12)) := ext_fetch a b 8 _ _ rfl rfl (by decide)
private theorem ext_hc9 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 36#64) = some (encode (.ADDI .x6 .x7 0#12)) := ext_fetch a b 9 _ _ rfl rfl (by decide)
private theorem ext_hc10 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 40#64) = some (encode (.ADDI .x7 .x7 8#12)) := ext_fetch a b 10 _ _ rfl rfl (by decide)
private theorem ext_hc11 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 44#64) = some (encode (.BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)))) := ext_fetch a b 11 _ _ rfl rfl (by decide)
private theorem ext_hc12 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 48#64) = some (encode (.SUB .x10 .x6 .x10)) := ext_fetch a b 12 _ _ rfl rfl (by decide)
private theorem ext_hc13 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 52#64) = some (encode (.SRLI .x10 .x10 3#6)) := ext_fetch a b 13 _ _ rfl rfl (by decide)
private theorem ext_hc14 (a b : Bool) : loadWords CODE_BASE (extremumWords a b) (CODE_BASE + 56#64) = some (encode (.JALR .x0 .x1 0#12)) := ext_fetch a b 14 _ _ rfl rfl (by decide)

private theorem ext_step7 (isMax isLarge : Bool) (s : MachineState) (cur best : Word)
    (hsc : s.code = loadWords CODE_BASE (extremumWords isMax isLarge))
    (hpc : s.pc = CODE_BASE + 28#64)
    (hx29 : s.getReg .x29 = cur) (hx5 : s.getReg .x5 = best) :
    StepPC s (if (if isLarge then extLt isMax best cur else !extLt isMax cur best)
              then CODE_BASE + 40#64 else CODE_BASE + 32#64)
      { alu := 0, mem := 0, branch := 1, mulDiv := 0 } := by
  cases isMax <;> cases isLarge
  · have h := step_BGEU s .x29 .x5 12#13 (by rw [hsc, hpc]; exact ext_hc7 false false) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [hx29, hx5, hpc] at h; exact mk_step_pc h
  · have h := step_BLTU s .x5 .x29 12#13 (by rw [hsc, hpc]; exact ext_hc7 false true) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [hx29, hx5, hpc] at h; exact mk_step_pc h
  · have h := step_BGEU s .x5 .x29 12#13 (by rw [hsc, hpc]; exact ext_hc7 true false) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [hx29, hx5, hpc] at h; exact mk_step_pc h
  · have h := step_BLTU s .x29 .x5 12#13 (by rw [hsc, hpc]; exact ext_hc7 true true) (by decide) (fun _ => by rw [hpc]; rfl)
    rw [hx29, hx5, hpc] at h; exact mk_step_pc h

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
      (hrun : stepN 3 s = some s') (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = BitVec.ofNat 64 bi)
      (hcost : s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 })

private theorem ext_epi (isMax isLarge : Bool) (s : MachineState) (bi : Nat)
    (hsc : s.code = loadWords CODE_BASE (extremumWords isMax isLarge))
    (hpc : s.pc = CODE_BASE + 48#64) (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE) (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hbi : bi ≤ MAX_ARRAY_LEN) : ExtEpiRes s bi := by
  rcases mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact ext_hc12 isMax isLarge)) with
    ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 52#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  rcases mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact ext_hc13 isMax isLarge)) with
    ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + 56#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hx1' : s2.getReg .x1 = HALT_ADDR := (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
  have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact ext_hc14 isMax isLarge) (by rw [hx1']; rfl)
  rw [MachineState.setReg_x0] at hs3r
  rcases mk_step_pc hs3r with ⟨s3, hs3, hp3', _, _, hco3, hr3⟩
  refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
    by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
  have hx10_1 : s1.getReg .x10 = (IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE :=
    (reg_eq hr1).trans (by rw [hx6, hx10])
  have hx10_2 : s2.getReg .x10 = BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE) 3 :=
    (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  exact (hr3 .x10).trans (hx10_2.trans (epilogue_index_of_ptr bi hbi))

private inductive ExtJoinRes (isMax isLarge : Bool) (xs : List Word) (s : MachineState) (k : Nat) : Prop where
  | mk (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (hbi1 : bi1 < k + 1)
      (hrun : stepN st_mid s = some s_skip) (hpc : s_skip.pc = CODE_BASE + 40#64)
      (hcode : s_skip.code = loadWords CODE_BASE (extremumWords isMax isLarge))
      (hmem : s_skip.mem = initMemWords IN_BASE xs)
      (hx1 : s_skip.getReg .x1 = HALT_ADDR) (hx10 : s_skip.getReg .x10 = IN_BASE)
      (hx11 : s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
      (hx6 : s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1))
      (hx5 : s_skip.getReg .x5 = xs.getD bi1 0#64)
      (hcost : s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }))
      (hle : ∀ j, j < k + 1 → extLe isMax (xs.getD bi1 0#64) (xs.getD j 0#64) = true)
      (hst : extTieInv isMax isLarge xs (k + 1) bi1)

private theorem ext_iter_join (isMax isLarge : Bool) (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN)
    (s : MachineState) (k bi : Nat) (hk : k < xs.length) (hbi : bi < k)
    (hsc : s.code = loadWords CODE_BASE (extremumWords isMax isLarge))
    (hsm : s.mem = initMemWords IN_BASE xs) (hpc : s.pc = CODE_BASE + 24#64)
    (hx1 : s.getReg .x1 = HALT_ADDR) (hx10 : s.getReg .x10 = IN_BASE)
    (hx11 : s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
    (hx7 : s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hx5 : s.getReg .x5 = xs.getD bi 0#64)
    (hinv_le : ∀ j, j < k → extLe isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true)
    (hinv_st : extTieInv isMax isLarge xs k bi) :
    ExtJoinRes isMax isLarge xs s k := by
  rcases mk_step_reg (by decide) (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact ext_hc6 isMax isLarge)
    (by rw [hx7, add_zero_imm]; exact inBase_valid_dword k (Nat.lt_of_lt_of_le hk hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 28#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  have hcd1 : s1.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd1'.trans hsc
  have hm1 : s1.mem = initMemWords IN_BASE xs := hm1'.trans hsm
  have hx29 : s1.getReg .x29 = xs.getD k 0#64 :=
    (reg_eq hr1).trans (by rw [hsm, hx7, add_zero_imm, getD_eq hk]; exact readDword_initPureMem xs k hk hmax)
  have hx5_1 : s1.getReg .x5 = xs.getD bi 0#64 := (reg_ne hr1 .x5 (by decide)).trans hx5
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
  have hx10_1 : s1.getReg .x10 = IN_BASE := (reg_ne hr1 .x10 (by decide)).trans hx10
  have hx11_1 : s1.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := (reg_ne hr1 .x11 (by decide)).trans hx11
  have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) := (reg_ne hr1 .x7 (by decide)).trans hx7
  have hx6_1 : s1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) := (reg_ne hr1 .x6 (by decide)).trans hx6
  rcases ext_step7 isMax isLarge s1 (xs.getD k 0#64) (xs.getD bi 0#64) hcd1 hp1 hx29 hx5_1 with
    ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
  cases hcond : (if isLarge then extLt isMax (xs.getD bi 0#64) (xs.getD k 0#64) else !extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64)) with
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
        cases isLarge
        · exact extLe_of_not_lt (by cases h : extLt isMax (xs.getD j 0#64) (xs.getD bi 0#64) <;> simp_all)
        · exact extLe_of_lt hcond
    · cases isLarge
      · exact hinv_st
      · intro j hgt hj
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hjk => exact hinv_st j hgt hjk
        | inr hjeq => subst hjeq; exact hcond
  | false =>
    rw [hcond, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hp2'
    have hcd2 : s2.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd2'.trans hcd1
    rcases mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact ext_hc8 isMax isLarge)) with
      ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
    have hp3 : s3.pc = CODE_BASE + 36#64 := hp3'.trans (congrArg (· + 4#64) hp2')
    have hcd3 : s3.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd3'.trans hcd2
    rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact ext_hc9 isMax isLarge)) with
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
        cases isLarge
        · have hst : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) = true := by
            cases h : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) <;> simp_all
          exact extLe_trans (extLe_of_lt hst) (hinv_le j hjk)
        · exact extLe_trans (extLe_of_not_lt hcond) (hinv_le j hjk)
      | inr hjeq => subst hjeq; exact extLe_refl isMax _
    · cases isLarge
      · dsimp only [extTieInv] at hcond ⊢
        have hst : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) = true := by
          cases h : extLt isMax (xs.getD k 0#64) (xs.getD bi 0#64) <;> simp_all
        intro j hjk; exact extLt_of_lt_le hst (hinv_le j hjk)
      · intro j hgt hj; omega

private inductive ExtLoopRes (isMax isLarge : Bool) (xs : List Word) (s : MachineState) (rem : Nat) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s') (hpc : s'.pc = CODE_BASE + 48#64)
      (hcode : s'.code = loadWords CODE_BASE (extremumWords isMax isLarge))
      (hx1 : s'.getReg .x1 = HALT_ADDR) (hx10 : s'.getReg .x10 = IN_BASE)
      (hcost : s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }))
      (bi' : Nat) (hbi' : bi' < xs.length)
      (hx6 : s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi'))
      (hle : ∀ j, j < xs.length → extLe isMax (xs.getD bi' 0#64) (xs.getD j 0#64) = true)
      (hst : extTieInv isMax isLarge xs xs.length bi')

private theorem ext_loop (isMax isLarge : Bool) (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE (extremumWords isMax isLarge) →
      s.mem = initMemWords IN_BASE xs → s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      bi < k → s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs.getD bi 0#64 →
      (∀ j, j < k → extLe isMax (xs.getD bi 0#64) (xs.getD j 0#64) = true) →
      extTieInv isMax isLarge xs k bi →
      ExtLoopRes isMax isLarge xs s rem := by
  intro rem; induction rem with
  | zero => intro _ _ _ _ h1r; exact absurd h1r (by decide)
  | succ rem' ih =>
    intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
    have hk_lt : k < xs.length := hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem')
    rcases ext_iter_join isMax isLarge xs hmax s k bi hk_lt hbi hsc hsm hpc hx1 hx10 hx11 hx7 hx6 hx5 hinv_le hinv_st with
      ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
       hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩
    rcases mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact ext_hc10 isMax isLarge)) with
      ⟨s_inc, hs_inc, hp_inc', hcd_inc', hm_inc', hco_inc, hr_inc⟩
    have hp_inc : s_inc.pc = CODE_BASE + 44#64 := hp_inc'.trans (congrArg (· + 4#64) hsk_pc)
    have hcd_inc : s_inc.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd_inc'.trans hsk_code
    have hx7_inc : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) :=
      (reg_eq hr_inc).trans (by rw [hsk_x7]; exact ptr_add8 k (Nat.lt_of_lt_of_le hk_lt hmax))
    have hx11_inc : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
      (reg_ne hr_inc .x11 (by decide)).trans hsk_x11
    rcases mk_step_pc
      (step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd_inc, hp_inc]; exact ext_hc11 isMax isLarge)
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
        fun j hj => hinv1_le j (hk1_eq.symm ▸ hj), hk1_eq ▸ hinv1_st⟩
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

private inductive ExtProRes (isMax isLarge : Bool) (xs : List Word) : Prop where
  | mk (p6 : MachineState)
      (hrun : stepN 6 (initPureState (extremumWords isMax isLarge) { arrays := [xs], scalars := [] }) = some p6)
      (hpc : p6.pc = if !decide (1 < xs.length) then CODE_BASE + 48#64 else CODE_BASE + 24#64)
      (hcode : p6.code = loadWords CODE_BASE (extremumWords isMax isLarge))
      (hmem : p6.mem = initMemWords IN_BASE xs)
      (hx1 : p6.getReg .x1 = HALT_ADDR) (hx10 : p6.getReg .x10 = IN_BASE)
      (hx11 : p6.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : p6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1))
      (hx6 : p6.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0))
      (hx5 : p6.getReg .x5 = xs.getD 0 0#64)
      (hcost : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 })

private theorem ext_pro (isMax isLarge : Bool) (xs : List Word) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ExtProRes isMax isLarge xs := by
  let s0 := initPureState (extremumWords isMax isLarge) { arrays := [xs], scalars := [] }
  rcases mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by rw [initPureState_code, initPureState_pc]; exact ext_hc0 isMax isLarge)
      (by rw [initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by decide))) with
    ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
  have hcd1 : p1.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd1'
  rcases mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact ext_hc1 isMax isLarge)) with
    ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : p2.pc = CODE_BASE + 8#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hcd2 : p2.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact ext_hc2 isMax isLarge)) with
    ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : p3.pc = CODE_BASE + 12#64 := hp3'.trans (congrArg (· + 4#64) hp2)
  have hcd3 : p3.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact ext_hc3 isMax isLarge)) with
    ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : p4.pc = CODE_BASE + 16#64 := hp4'.trans (congrArg (· + 4#64) hp3)
  have hcd4 : p4.code = loadWords CODE_BASE (extremumWords isMax isLarge) := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact ext_hc4 isMax isLarge)) with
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
  have hx5_1 : p1.getReg .x5 = xs.getD 0 0#64 :=
    (reg_eq hr1).trans (by rw [hm0, initPureState_x10, add_zero_imm, getD_eq h1len]; exact readDword_initPureMem xs 0 h1len hmax)
  have hx5_5 : p5.getReg .x5 = xs.getD 0 0#64 :=
    (reg_ne hr5 .x5 (by decide)).trans ((reg_ne hr4 .x5 (by decide)).trans ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans hx5_1)))
  have hx6_2 : p2.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  have hx6_5 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) :=
    (reg_ne hr5 .x6 (by decide)).trans ((reg_ne hr4 .x6 (by decide)).trans ((reg_ne hr3 .x6 (by decide)).trans hx6_2))
  rcases mk_step_pc
    (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact ext_hc5 isMax isLarge) (by decide) (fun _ => by rw [hp5]; rfl)) with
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

private theorem extremum_noSeed (a b : Bool) : ∀ w ∈ extremumWords a b, isSeedWord w = false :=
  noSeed_of_map_encode
    [.LD .x5 .x10 0#12, .ADDI .x6 .x10 0#12, .SLLI .x11 .x11 3#6, .ADD .x11 .x10 .x11,
     .ADDI .x7 .x10 8#12, .BGEU .x7 .x11 28#13, .LD .x29 .x7 0#12, extremumW7Instr a b,
     .ADDI .x5 .x29 0#12, .ADDI .x6 .x7 0#12, .ADDI .x7 .x7 8#12,
     .BLTU .x7 .x11 (BitVec.ofNat 13 (8192 - 20)), .SUB .x10 .x6 .x10,
     .SRLI .x10 .x10 3#6, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · trivial
      · trivial
      · unfold Instr.validEncoding; decide
      · trivial
      · cases a <;> cases b <;> (unfold extremumW7Instr Instr.validEncoding; decide)
      · trivial
      · trivial
      · trivial
      · unfold Instr.validEncoding; decide
      · trivial
      · trivial
      · trivial)

private theorem extremum_totalCorrect (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (extremumSpec isMax minLen maxLen tie bud)
      (extremumWords isMax (tie == .largest)) extremumBound := by
  let isL := (tie == .largest)
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by cases isMax <;> cases isL <;> decide)
    (fun _ h => h.2.2.2.2.2.2.2.1) (extremum_noSeed isMax isL)
  intro inp hdom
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
            stepN steps (initPureState (extremumWords isMax isL) { arrays := [xs], scalars := [] }) = some s_fin ∧
            s_fin.pc = HALT_ADDR ∧ s_fin.cost.le (extremumBound.eval xs.length) ∧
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
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hens_ok : denotePureEnsures { arrayBounds := [{ minLen := minLen, maxLen := maxLen }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [.cmp .lt (.outWord 0) (.arrLen 0), .forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (if isMax then .bvar 0 else .outWord 0)) (.arrElem 0 (if isMax then .outWord 0 else .bvar 0)))], tie := tie, budget := bud } { arrays := [xs], scalars := [] } [s_fin.getReg .x10] := by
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

private theorem extremum_withinBudget (isMax : Bool) (minLen maxLen : Nat) (tie : TiePolicy) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlin : 6 * bud.linDen ≤ bud.linNum) (hcon : 3 ≤ bud.constVal) :
    WithinBudget (extremumSpec isMax minLen maxLen tie bud) extremumBound := by
  unfold extremumSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : extremumBound.totalSteps n = 6 * n + 3 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, extremumBound, eval_lin_bound]; omega
  rw [htot]
  exact budget_lin_within 6 3 bud hden hlin hcon n

private theorem extremum_nonVacuous (isMax : Bool) (minLen maxLen : Nat)
    (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen) (hmax : maxLen ≤ MAX_ARRAY_LEN)
    (tie : TiePolicy) (bud : BudgetExpr) :
    NonVacuous (extremumSpec isMax minLen maxLen tie bud) := by
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate minLen 0#64], scalars := [] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp; omega, fun _ hp => absurd hp List.not_mem_nil⟩
    intro i hi _
    cases i with
    | zero => simp [MAX_ARRAY_LEN] at hmax ⊢; omega
    | succ _ => simp at hi
  · intro inp hdom
    rcases inp with ⟨arrays, scalars⟩
    rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
    cases arrays with
    | nil => exact absurd haLen Nat.zero_ne_one
    | cons xs rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj haLen) (Nat.succ_ne_zero _)
      | nil =>
        have hb0 := hbounds 0 Nat.zero_lt_one Nat.zero_lt_one
        have hxs_max : xs.length ≤ MAX_ARRAY_LEN := Nat.le_trans hb0.2.2.1 hb0.2.2.2
        refine ⟨[BitVec.ofNat 64 xs.length], rfl, fun hens => ?_⟩
        have hlt := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
        change BitVec.ult (BitVec.ofNat 64 xs.length) (BitVec.ofNat 64 xs.length) = true at hlt
        unfold BitVec.ult at hlt
        exact Nat.lt_irrefl _ (of_decide_eq_true hlt)

/-- Tighter 2-instruction constant-time `argmin`/`argmax` binary valid when `maxLen = 1` (cost 2 steps!). -/
private def extremumSingleWords : List InstWord := [0x00000513#32, 0x00008067#32]

private def extremumSingleBound : CostBound :=
  { alu    := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mem    := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem extremumSingle_noSeed : ∀ w ∈ extremumSingleWords, isSeedWord w = false :=
  noSeed_of_map_encode [.ADDI .x10 .x0 0#12, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> trivial)

private theorem extremumSingle_totalCorrect (isMax : Bool) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (extremumSpec isMax 1 1 tie bud) extremumSingleWords extremumSingleBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) extremumSingle_noSeed
  intro inp hdom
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
        simp only [List.getElem_cons_zero] at hb0
        have hlen1 : xs.length = 1 := by omega
        let s0 := initPureState extremumSingleWords { arrays := [xs], scalars := [] }
        have hc0 : loadWords CODE_BASE extremumSingleWords CODE_BASE = some (encode (.ADDI .x10 .x0 0#12)) :=
          loadWords_at CODE_BASE extremumSingleWords 0 (by decide)
        have hc1 : loadWords CODE_BASE extremumSingleWords (CODE_BASE + 4#64) = some (encode (.JALR .x0 .x1 0#12)) :=
          loadWords_at CODE_BASE extremumSingleWords 1 (by decide)
        obtain ⟨s1, hs1, hp1, hcd1, _, hco1, hr1⟩ := mk_step_reg (by decide)
          (step_ADDI s0 .x10 .x0 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc0))
        have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _)
        have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1, hp1, initPureState_pc]; exact hc1) (by rw [hx1_1]; rfl)
        rw [MachineState.setReg_x0] at hs2r
        obtain ⟨s2, hs2, hp2, _, _, hco2, hr2⟩ := mk_step_pc hs2r
        have hx10 : s2.getReg .x10 = 0#64 := (hr2 .x10).trans ((reg_eq hr1).trans (by rfl))
        refine ⟨2, s2, by change stepN 2 s0 = some s2; rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
          by rw [hp2, hx1_1]; rfl, ?_, ?_⟩
        · rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s0, extremumSingleBound, CostBound.eval, eval_const_bound]
        · simp only [Bool.false_eq_true, ↓reduceIte, hx10]
          apply denotePureValid_of_unique rfl
          · refine ⟨rfl, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, hlen1]
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · intro j _ hjlt
                simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero, hlen1] at hjlt
                have hj0 : j = 0 := by
                  change j < (1#64 : Word).toNat at hjlt
                  have h1n : (1#64 : Word).toNat = 1 := rfl
                  omega
                subst hj0; cases isMax <;> exact ule_refl _
              · exact absurd hp'' List.not_mem_nil
          · intro v hve
            have h1 := hve.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hlen1] at h1
            unfold BitVec.ult at h1
            have hlt : v.toNat < (1#64 : Word).toNat := of_decide_eq_true h1
            have h1n : (1#64 : Word).toNat = 1 := rfl
            exact BitVec.eq_of_toNat_eq (by change v.toNat = 0; omega)
"""

LEAN_TARGET_CONTAINS = r"""
/-! ### Target Family 5: Contains(op) (10 RV64IM instructions, 4n+4, all 6 CmpOps) -/

private def containsSpec (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) : WrelaSpec :=
  .pure
    { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
      scalarCount := 1
      outWords    := 1
      outIsArray  := false
      requires    := []
      ensures     :=
        [ .cmp .le (.outWord 0) (.lit 1#64),
          .iff (.cmp .eq (.outWord 0) (.lit 1#64))
            (.existsR (.lit 0#64) (.arrLen 0) (.cmp op (.arrElem 0 (.bvar 0)) (.scalar 0))) ]
      tie         := tie
      budget      := bud }

private def containsWords (op : CmpOp) : List InstWord :=
  [ 0x00359593#32, 0x00b505b3#32, 0x00053e83#32,
    encode (cmpBranchInstr op 20#13 false),
    0x00850513#32, 0xfeb56ae3#32, 0x00000513#32, 0x00008067#32,
    0x00100513#32, 0x00008067#32 ]

private def containsBound : CostBound :=
  { alu    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }
    mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem contains_noSeed (op : CmpOp) : ∀ w ∈ containsWords op, isSeedWord w = false :=
  noSeed_of_map_encode
    [.SLLI .x11 .x11 3#6, .ADD .x11 .x10 .x11, .LD .x29 .x10 0#12,
     cmpBranchInstr op 20#13 false, .ADDI .x10 .x10 8#12,
     .BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12)), .ADDI .x10 .x0 0#12, .JALR .x0 .x1 0#12,
     .ADDI .x10 .x0 1#12, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · cases op <;> (unfold cmpBranchInstr Instr.validEncoding; decide)
      · trivial
      · unfold Instr.validEncoding; decide
      · trivial
      · trivial
      · trivial
      · trivial)

private theorem contains_fetch (op : CmpOp) (k : Nat) (w : InstWord) (i : Instr)
    (hk : (containsWords op)[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE (containsWords op) (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE (containsWords op) k hb, hk, hw]

private theorem contains_totalCorrect (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (containsSpec minLen maxLen op tie bud) (containsWords op) containsBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by cases op <;> decide)
    (fun _ h => h.2.2.2.2.2.2.2.1) (contains_noSeed op)
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha] at haLen
    | nil =>
      cases hs : inp.scalars with
      | nil => simp [hs] at hsLen
      | cons arg srest =>
        cases srest with
        | cons _ _ => simp [hs] at hsLen
        | nil =>
          have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = { arrays := [xs], scalars := [arg] } := by cases inp; simp_all
          rw [hinp]
          have hc0 := contains_fetch op 0 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
          have hc1 := contains_fetch op 1 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
          have hc2 := contains_fetch op 2 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
          have hc3 : loadWords CODE_BASE (containsWords op) (CODE_BASE + BitVec.ofNat 64 (4 * 3)) =
              some (encode (cmpBranchInstr op 20#13 false)) :=
            contains_fetch op 3 _ (cmpBranchInstr op 20#13 false) rfl rfl (by decide)
          have hc4 := contains_fetch op 4 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
          have hc5 := contains_fetch op 5 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
          have hc6 := contains_fetch op 6 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
          have hc7 := contains_fetch op 7 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hc8 := contains_fetch op 8 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
          have hc9 := contains_fetch op 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
              (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE (containsWords op) → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 8#64 → s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
              s.getReg .x12 = arg →
              (∀ j (hj : j < k), evalCmp op (xs[j]'(by omega)) arg = false) →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = HALT_ADDR ∧
                s'.cost.le (s.cost + { alu := rem + 1, mem := rem, branch := 2 * rem + 1, mulDiv := 0 }) ∧
                ((s'.getReg .x10 = 1#64 ∧ ∃ j, ∃ hj : j < xs.length, evalCmp op (xs[j]'hj) arg = true) ∨
                 (s'.getReg .x10 = 0#64 ∧ ∀ j (hj : j < xs.length), evalCmp op (xs[j]'hj) arg = false)) := by
            intro rem; induction rem with
            | zero => intro _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k hsum _ hsc hsm hpc hx1 hx10 hx11 hx12 hprev
              have hk_lt : k < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hc2) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE (containsWords op) := hcd1'.trans hsc
              have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
                rw [reg_eq hr1, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
              have hx12_1 : s1.getReg .x12 = arg := (reg_ne hr1 .x12 (by decide)).trans hx12
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
                step_cmpBranch op 20#13 false s1 (xs[k]'hk_lt) arg (by rw [hcd1, hp1]; exact hc3)
                  (by decide) (by rw [hp1]; rfl) hx29 hx12_1
              cases hcond : evalCmp op (xs[k]'hk_lt) arg with
              | true =>
                rw [hcond] at hp2'
                have hp2 : s2.pc = CODE_BASE + 32#64 := by rw [hp2', hp1]; rfl
                have hcd2 : s2.code = loadWords CODE_BASE (containsWords op) := hcd2'.trans hcd1
                obtain ⟨s3, hs3, hp3', hcd3', _, hco3, hr3⟩ := mk_step_reg (by decide)
                  (step_ADDI s2 .x10 .x0 1#12 (by rw [hcd2, hp2]; exact hc8))
                have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2]; rfl
                have hx1_3 : s3.getReg .x1 = HALT_ADDR := (reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))
                have hs4r := step_JALR s3 .x0 .x1 0#12 (by rw [hcd3'.trans hcd2, hp3]; exact hc9) (by rw [hx1_3]; rfl)
                rw [MachineState.setReg_x0] at hs4r
                obtain ⟨s4, hs4, hp4', _, _, hco4, hr4⟩ := mk_step_pc hs4r
                refine ⟨4, s4, by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
                  by rw [hp4', hx1_3]; rfl,
                  by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨(hr4 .x10).trans ((reg_eq hr3).trans (by rfl)), k, hk_lt, hcond⟩⟩
              | false =>
                rw [hcond] at hp2'
                have hp2 : s2.pc = CODE_BASE + 16#64 := by rw [hp2', hp1]; rfl
                have hcd2 : s2.code = loadWords CODE_BASE (containsWords op) := hcd2'.trans hcd1
                obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                  (step_ADDI s2 .x10 .x10 8#12 (by rw [hcd2, hp2]; exact hc4))
                have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2]; rfl
                have hcd3 : s3.code = loadWords CODE_BASE (containsWords op) := hcd3'.trans hcd2
                have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                  rw [reg_eq hr3, hr2 .x10, reg_ne hr1 .x10 (by decide), hx10]; exact ptr_add8 k (by omega)
                have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
                  (reg_ne hr3 .x11 (by decide)).trans ((hr2 .x11).trans ((reg_ne hr1 .x11 (by decide)).trans hx11))
                obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
                  (step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12)) (by rw [hcd3, hp3]; exact hc5)
                    (by decide) (fun _ => by rw [hp3]; rfl))
                have hult : BitVec.ult (s3.getReg .x10) (s3.getReg .x11) = decide (k + 1 < xs.length) := by
                  rw [hx10_3, hx11_3]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
                have hrun4 : stepN 4 s = some s4 := by
                  rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
                have hprev1 : ∀ j (hj : j < k + 1), evalCmp op (xs[j]'(by omega)) arg = false := by
                  intro j hj; by_cases hjk : j < k
                  · exact hprev j hjk
                  · have hjeq : j = k := by omega
                    subst hjeq; exact hcond
                cases rem' with
                | zero =>
                  have hnl : ¬ (k + 1 < xs.length) := by omega
                  have hp4 : s4.pc = CODE_BASE + 24#64 := by
                    rw [hp4', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp3]; rfl
                  have hcd4 : s4.code = loadWords CODE_BASE (containsWords op) := hcd4'.trans hcd3
                  obtain ⟨s5, hs5, hp5', hcd5', _, hco5, hr5⟩ := mk_step_reg (by decide)
                    (step_ADDI s4 .x10 .x0 0#12 (by rw [hcd4, hp4]; exact hc6))
                  have hp5 : s5.pc = CODE_BASE + 28#64 := by rw [hp5', hp4]; rfl
                  have hx1_5 : s5.getReg .x1 = HALT_ADDR :=
                    (reg_ne hr5 .x1 (by decide)).trans ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))))
                  have hs6r := step_JALR s5 .x0 .x1 0#12 (by rw [hcd5'.trans hcd4, hp5]; exact hc7) (by rw [hx1_5]; rfl)
                  rw [MachineState.setReg_x0] at hs6r
                  obtain ⟨s6, hs6, hp6', _, _, hco6, hr6⟩ := mk_step_pc hs6r
                  refine ⟨4 + 2, s6,
                    stepN_trans hrun4 (by rw [stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]),
                    by rw [hp6', hx1_5]; rfl,
                    by rw [hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨(hr6 .x10).trans ((reg_eq hr5).trans (by rfl)), fun j hj => hprev1 j (by omega)⟩⟩
                | succ rem'' =>
                  have hlt : k + 1 < xs.length := by omega
                  obtain ⟨str, se, hrr, hpe, hcoe, hres⟩ :=
                    ih s4 (k + 1) (by omega) (by omega) (hcd4'.trans hcd3)
                      (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hsm))))
                      (by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl)
                      ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))))
                      ((hr4 .x10).trans hx10_3) ((hr4 .x11).trans hx11_3)
                      ((hr4 .x12).trans ((reg_ne hr3 .x12 (by decide)).trans ((hr2 .x12).trans hx12_1)))
                      hprev1
                  refine ⟨4 + str, se, stepN_trans hrun4 hrr, hpe, ?_, hres⟩
                  rw [hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha', hm', hb', hd'⟩ := hcoe
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha' hm' hb' hd' ⊢ <;> omega
          let s0 := initPureState (containsWords op) { arrays := [xs], scalars := [arg] }
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_SLLI s0 .x11 .x11 3#6 (by rw [initPureState_code, initPureState_pc]; exact hc0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
          have hcd1 : p1.code = loadWords CODE_BASE (containsWords op) := hcd1'
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_ADD p1 .x11 .x10 .x11 (by rw [hcd1, hp1]; exact hc1))
          have hx11_2 : p2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
            rw [reg_eq hr2, reg_ne hr1 .x10 (by decide), initPureState_x10, reg_eq hr1]
            exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
          have hrun_pro : stepN 2 s0 = some p2 := by
            rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero]
          have hp2_c : p2.cost = { alu := 2, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco2, hco1]; rfl
          obtain ⟨stl, sf, hrl, hpf, hcol, hres⟩ :=
            hloop xs.length p2 0 (by omega) h1len (hcd2'.trans hcd1)
              (hm2'.trans (hm1'.trans (by simp [s0])))
              (by rw [hp2', hp1]; rfl)
              ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _)))
              ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans (by rw [initPureState_x10]; rfl)))
              hx11_2
              ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans (by simp [s0, pureMetaArgs])))
              (fun j hj => by omega)
          refine ⟨2 + stl, sf, stepN_trans hrun_pro hrl, hpf, ?_, ?_⟩
          · rw [hp2_c] at hcol; obtain ⟨ha', hm', hb', hd'⟩ := hcol
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, containsBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha' hm' hb' hd' ⊢ <;> omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply denotePureValid_of_unique rfl
            · refine ⟨rfl, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · rcases hres with ⟨hx10, _⟩ | ⟨hx10, _⟩ <;> simp [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, hx10]
              · rcases List.mem_cons.mp hp' with rfl | hp''
                · rcases hres with ⟨hx10, j, hj, hmatch⟩ | ⟨hx10, hall⟩
                  · simp only [evalPred, evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, hx10]
                    constructor
                    · intro _; exact ⟨j, Nat.zero_le _, by rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hj,
                        by rw [bv64_toNat_ofNat_lt j (by omega), getD_eq hj]; exact hmatch⟩
                    · intro _; rfl
                  · simp only [evalPred, evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, hx10]
                    constructor
                    · intro h0; exact absurd h0 (by decide)
                    · rintro ⟨j, _, hjlt, hmatch⟩
                      rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                      rw [bv64_toNat_ofNat_lt j (by omega), getD_eq hjlt, hall j hjlt] at hmatch
                      exact Bool.noConfusion hmatch
                · exact absurd hp'' List.not_mem_nil
            · intro v hve
              have hle1 := hve.2 _ (List.mem_cons_self ..)
              have hiff := hve.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              simp only [evalPred, evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero] at hle1 hiff
              dsimp only [evalCmp] at hle1
              rcases hres with ⟨hx10, j, hj, hmatch⟩ | ⟨hx10, hall⟩
              · rw [hx10]
                have hex : ∃ k, (0#64 : Word).toNat ≤ k ∧ k < (BitVec.ofNat 64 xs.length).toNat ∧
                    evalCmp op (xs.getD (BitVec.ofNat 64 k).toNat 0#64) arg = true :=
                  ⟨j, Nat.zero_le _, by rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hj,
                   by rw [bv64_toNat_ofNat_lt j (by omega), getD_eq hj]; exact hmatch⟩
                exact eq_of_beq (hiff.mpr hex)
              · rw [hx10]
                have hne1 : v ≠ 1#64 := by
                  intro h1; subst h1
                  obtain ⟨j, _, hjlt, hmatch⟩ := hiff.mp rfl
                  rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                  rw [bv64_toNat_ofNat_lt j (by omega), getD_eq hjlt, hall j hjlt] at hmatch
                  exact Bool.noConfusion hmatch
                have hle_n : v.toNat ≤ 1 := of_decide_eq_true hle1
                have hv0 : v.toNat = 0 := by
                  cases hv : v.toNat with
                  | zero => rfl
                  | succ k =>
                    have hk0 : k = 0 := by omega
                    subst hk0
                    exact absurd (BitVec.eq_of_toNat_eq hv) hne1
                exact BitVec.eq_of_toNat_eq hv0

private theorem contains_withinBudget (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlin : 4 * bud.linDen ≤ bud.linNum) (hcon : 4 ≤ bud.constVal) :
    WithinBudget (containsSpec minLen maxLen op tie bud) containsBound := by
  unfold containsSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : containsBound.totalSteps n = 4 * n + 4 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, containsBound, eval_lin_bound]; omega
  rw [htot]
  exact budget_lin_within 4 4 bud hden hlin hcon n

private theorem contains_nonVacuous (minLen maxLen : Nat) (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen)
    (hmax : maxLen ≤ MAX_ARRAY_LEN) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) :
    NonVacuous (containsSpec minLen maxLen op tie bud) := by
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate minLen 0#64], scalars := [0#64] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp; omega, fun _ hp => absurd hp List.not_mem_nil⟩
    intro i hi _
    cases i with
    | zero => simp [MAX_ARRAY_LEN] at hmax ⊢; omega
    | succ _ => simp at hi
  · intro inp _
    refine ⟨[2#64], rfl, fun hens => ?_⟩
    have h1' := hens.2 _ (List.mem_cons_self ..)
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1'
    exact absurd h1' (by decide)
"""

LEAN_TARGET_DOT = r"""
/-! ### Target Family 6: DotProduct (13 RV64IM instructions, 7n+6, multi-array) -/

private def dotSpec (min0 max0 min1 max1 : Nat) (tie : TiePolicy) (bud : BudgetExpr) : WrelaSpec :=
  .pure
    { arrayBounds := [{ minLen := min0, maxLen := max0 }, { minLen := min1, maxLen := max1 }]
      scalarCount := 0
      outWords    := 1
      outIsArray  := false
      requires    := [.cmp .eq (.arrLen 0) (.arrLen 1)]
      ensures     := [.cmp .eq (.outWord 0) (.sumRange (.lit 0#64) (.arrLen 0) (.binOp .mul (.arrElem 0 (.bvar 0)) (.arrElem 1 (.bvar 0))))]
      tie         := tie
      budget      := bud }

private def dotWords : List InstWord :=
  [ 0x00000293#32, 0x00359313#32, 0x006503b3#32, 0x00038e13#32,
    0x00053e83#32, 0x0003bf03#32, 0x03ee8eb3#32, 0x01d282b3#32,
    0x00850513#32, 0x00838393#32, 0xffc564e3#32, 0x00028513#32, 0x00008067#32 ]

private def dotBound : CostBound :=
  { alu    := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }
    mem    := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem dot_fetch (k : Nat) (w : InstWord) (i : Instr)
    (hk : dotWords[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE dotWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE dotWords k hb, hk, hw]

private theorem dot_noSeed : ∀ w ∈ dotWords, isSeedWord w = false :=
  noSeed_of_map_encode
    [.ADDI .x5 .x0 0#12, .SLLI .x6 .x11 3#6, .ADD .x7 .x10 .x6, .ADDI .x28 .x7 0#12,
     .LD .x29 .x10 0#12, .LD .x30 .x7 0#12, .MUL .x29 .x29 .x30, .ADD .x5 .x5 .x29,
     .ADDI .x10 .x10 8#12, .ADDI .x7 .x7 8#12, .BLTU .x10 .x28 (BitVec.ofNat 13 (8192 - 24)),
     .ADDI .x10 .x5 0#12, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Instr.validEncoding; decide))

private theorem dot_totalCorrect (min0 max0 min1 max1 : Nat) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (dotSpec min0 max0 min1 max1 tie bud) dotWords dotBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) dot_noSeed
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, hsumLen, hreqs⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons a rest =>
    cases rest with
    | nil => simp [ha] at haLen
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ => simp [ha] at haLen
      | nil =>
        cases hs : inp.scalars with
        | cons _ _ => simp [hs] at hsLen
        | nil =>
          have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have hb1 := hbounds 1 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_succ, List.getElem_cons_zero] at hb1
          have h1len : 1 ≤ a.length := by omega
          have hsum_ab : a.length + b.length ≤ MAX_ARRAY_LEN := by simp [ha] at hsumLen; omega
          have hmax_a : a.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = { arrays := [a, b], scalars := [] } := by cases inp; simp_all
          rw [hinp]
          have hreq0 := hreqs _ (List.mem_cons_self ..)
          rw [hinp] at hreq0
          simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, List.getD_cons_succ] at hreq0
          have hab_len : a.length = b.length := by
            have h := congrArg BitVec.toNat (eq_of_beq hreq0)
            rw [bv64_toNat_ofNat_lt a.length hmax_a, bv64_toNat_ofNat_lt b.length (by omega)] at h; exact h
          have hc0  := dot_fetch 0  _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
          have hc1  := dot_fetch 1  _ (.SLLI .x6  .x11 3#6)  rfl rfl (by decide)
          have hc2  := dot_fetch 2  _ (.ADD  .x7  .x10 .x6)  rfl rfl (by decide)
          have hc3  := dot_fetch 3  _ (.ADDI .x28 .x7  0#12) rfl rfl (by decide)
          have hc4  := dot_fetch 4  _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
          have hc5  := dot_fetch 5  _ (.LD   .x30 .x7  0#12) rfl rfl (by decide)
          have hc6  := dot_fetch 6  _ (.MUL  .x29 .x29 .x30) rfl rfl (by decide)
          have hc7  := dot_fetch 7  _ (.ADD  .x5  .x5  .x29) rfl rfl (by decide)
          have hc8  := dot_fetch 8  _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
          have hc9  := dot_fetch 9  _ (.ADDI .x7  .x7  8#12) rfl rfl (by decide)
          have hc10 := dot_fetch 10 _ (.BLTU .x10 .x28 (BitVec.ofNat 13 (8192 - 24))) rfl rfl (by decide)
          have hc11 := dot_fetch 11 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
          have hc12 := dot_fetch 12 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          let f : Word → Word := fun v => a.getD v.toNat 0#64 * b.getD v.toNat 0#64
          have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (acc : Word)
              (_hsum : k + rem = a.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE dotWords → s.mem = initMemWords IN_BASE (a ++ b) →
              s.pc = CODE_BASE + 16#64 → s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) →
              s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * a.length) → s.getReg .x5 = acc →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 44#64 ∧
                s'.code = loadWords CODE_BASE dotWords ∧ s'.getReg .x1 = HALT_ADDR ∧
                s'.getReg .x5 = sumRangeAux rem k acc f ∧
                s'.cost.le (s.cost + { alu := 3 * rem, mem := 2 * rem, branch := rem, mulDiv := rem }) := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k acc hsum _ hsc hsm hpc hx1 hx10 hx7 hx28 hx5
              have hk_lt : k < a.length := by omega
              have hbk_lt : k < b.length := by omega
              have hab_lt : a.length + k < (a ++ b).length := by simp; omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hc4) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 20#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE dotWords := hcd1'.trans hsc
              have hx29_1 : s1.getReg .x29 = a[k]'hk_lt := by
                rw [reg_eq hr1, hsm, hx10, add_zero_imm,
                    readDword_initPureMem (a ++ b) k (by simp; omega) (by simp; exact hsum_ab),
                    List.getElem_append_left hk_lt]
              have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := (reg_ne hr1 .x7 (by decide)).trans hx7
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
                (step_LD s1 .x30 .x7 0#12 (by rw [hcd1, hp1]; exact hc5) (by rw [hx7_1, add_zero_imm]; exact inBase_valid_dword (a.length + k) (by omega)))
              have hp2 : s2.pc = CODE_BASE + 24#64 := by rw [hp2', hp1]; rfl
              have hcd2 : s2.code = loadWords CODE_BASE dotWords := hcd2'.trans hcd1
              have hx30_2 : s2.getReg .x30 = b[k]'hbk_lt := by
                rw [reg_eq hr2, hm1', hsm, hx7_1, add_zero_imm,
                    readDword_initPureMem (a ++ b) (a.length + k) hab_lt (by simp; exact hsum_ab),
                    List.getElem_append_right (Nat.le_add_right _ _)]
                simp
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                (step_MUL s2 .x29 .x29 .x30 (by rw [hcd2, hp2]; exact hc6))
              have hp3 : s3.pc = CODE_BASE + 28#64 := by rw [hp3', hp2]; rfl
              have hcd3 : s3.code = loadWords CODE_BASE dotWords := hcd3'.trans hcd2
              have hx29_3 : s3.getReg .x29 = f (BitVec.ofNat 64 k) := by
                rw [reg_eq hr3, reg_ne hr2 .x29 (by decide), hx29_1, hx30_2]
                simp only [f, bv64_toNat_ofNat_lt k (by omega), getD_eq hk_lt, getD_eq hbk_lt]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
                (step_ADD s3 .x5 .x5 .x29 (by rw [hcd3, hp3]; exact hc7))
              have hp4 : s4.pc = CODE_BASE + 32#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE dotWords := hcd4'.trans hcd3
              have hx5_4 : s4.getReg .x5 = acc + f (BitVec.ofNat 64 k) := by
                rw [reg_eq hr4, reg_ne hr3 .x5 (by decide), reg_ne hr2 .x5 (by decide), reg_ne hr1 .x5 (by decide), hx5, hx29_3]
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide)
                (step_ADDI s4 .x10 .x10 8#12 (by rw [hcd4, hp4]; exact hc8))
              have hp5 : s5.pc = CODE_BASE + 36#64 := by rw [hp5', hp4]; rfl
              have hcd5 : s5.code = loadWords CODE_BASE dotWords := hcd5'.trans hcd4
              have hx10_5 : s5.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [reg_eq hr5, reg_ne hr4 .x10 (by decide), reg_ne hr3 .x10 (by decide),
                    reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide), hx10]
                exact ptr_add8 k (by omega)
              obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_reg (by decide)
                (step_ADDI s5 .x7 .x7 8#12 (by rw [hcd5, hp5]; exact hc9))
              have hp6 : s6.pc = CODE_BASE + 40#64 := by rw [hp6', hp5]; rfl
              have hcd6 : s6.code = loadWords CODE_BASE dotWords := hcd6'.trans hcd5
              have hx7_6 : s6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + (k + 1))) := by
                rw [reg_eq hr6, reg_ne hr5 .x7 (by decide), reg_ne hr4 .x7 (by decide),
                    reg_ne hr3 .x7 (by decide), reg_ne hr2 .x7 (by decide), hx7_1]
                simpa [Nat.add_assoc] using ptr_add8 (a.length + k) (by omega)
              have hx10_6 : s6.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := (reg_ne hr6 .x10 (by decide)).trans hx10_5
              have hx28_6 : s6.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * a.length) :=
                (reg_ne hr6 .x28 (by decide)).trans ((reg_ne hr5 .x28 (by decide)).trans ((reg_ne hr4 .x28 (by decide)).trans
                  ((reg_ne hr3 .x28 (by decide)).trans ((reg_ne hr2 .x28 (by decide)).trans ((reg_ne hr1 .x28 (by decide)).trans hx28)))))
              obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc
                (step_BLTU s6 .x10 .x28 (BitVec.ofNat 13 (8192 - 24)) (by rw [hcd6, hp6]; exact hc10)
                  (by decide) (fun _ => by rw [hp6]; rfl))
              have hult : BitVec.ult (s6.getReg .x10) (s6.getReg .x28) = decide (k + 1 < a.length) := by
                rw [hx10_6, hx28_6]; exact ptr_ult_iff (k + 1) a.length (by omega) hmax_a
              have hrun7 : stepN 7 s = some s7 := by
                rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3, stepN_cons 3 s3 s4 hs4,
                    stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]
              have hx1_7 : s7.getReg .x1 = HALT_ADDR :=
                (hr7 .x1).trans ((reg_ne hr6 .x1 (by decide)).trans ((reg_ne hr5 .x1 (by decide)).trans
                  ((reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans
                    ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))))))
              have hx5_7 : s7.getReg .x5 = acc + f (BitVec.ofNat 64 k) :=
                (hr7 .x5).trans ((reg_ne hr6 .x5 (by decide)).trans ((reg_ne hr5 .x5 (by decide)).trans hx5_4))
              cases rem' with
              | zero =>
                have hnl : ¬ (k + 1 < a.length) := by omega
                refine ⟨7, s7, hrun7,
                  by rw [hp7', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp6]; rfl,
                  hcd7'.trans hcd6, hx1_7, hx5_7,
                  by rw [hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
              | succ rem'' =>
                have hlt : k + 1 < a.length := by omega
                obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hcoe⟩ :=
                  ih s7 (k + 1) (acc + f (BitVec.ofNat 64 k)) (by omega) (by omega)
                    (hcd7'.trans hcd6) (hm7'.trans (hm6'.trans (hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hsm)))))))
                    (by rw [hp7', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp6]; rfl)
                    hx1_7 ((hr7 .x10).trans hx10_6) ((hr7 .x7).trans hx7_6) ((hr7 .x28).trans hx28_6) hx5_7
                refine ⟨7 + str, se, stepN_trans hrun7 hrr, hpe, hce, hx1e, hx5e, ?_⟩
                rw [hco7, hco6, hco5, hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha', hm', hb', hd'⟩ := hcoe
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha' hm' hb' hd' ⊢ <;> omega
          let s0 := initPureState dotWords { arrays := [a, b], scalars := [] }
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x0 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
          have hcd1 : p1.code = loadWords CODE_BASE dotWords := hcd1'
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_SLLI p1 .x6 .x11 3#6 (by rw [hcd1, hp1]; exact hc1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE dotWords := hcd2'.trans hcd1
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
            (step_ADD p2 .x7 .x10 .x6 (by rw [hcd2, hp2]; exact hc2))
          have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
          have hcd3 : p3.code = loadWords CODE_BASE dotWords := hcd3'.trans hcd2
          have hp3_x7 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * a.length) := by
            rw [reg_eq hr3, reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide), initPureState_x10,
                reg_eq hr2, reg_ne hr1 .x11 (by decide)]
            have hx11 : s0.getReg .x11 = BitVec.ofNat 64 a.length := by simp [s0, pureMetaArgs]
            rw [hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 a.length hmax_a)
          obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
            (step_ADDI p3 .x28 .x7 0#12 (by rw [hcd3, hp3]; exact hc3))
          have hrun_pro : stepN 4 s0 = some p4 := by
            rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1s, stepN_cons 1 p2 p3 hp2s, stepN_cons 0 p3 p4 hp3s, stepN_zero]
          have hp4_c : p4.cost = { alu := 4, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco4, hco3, hco2, hco1]; rfl
          obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hcod⟩ :=
            hloop a.length p4 0 0#64 (by omega) h1len (hcd4'.trans hcd3)
              (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans (by simp [s0])))))
              (by rw [hp4', hp3]; rfl)
              ((reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _)))))
              ((reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans (by rw [initPureState_x10]; rfl)))))
              (by rw [reg_ne hr4 .x7 (by decide), hp3_x7]; simp)
              (by rw [reg_eq hr4, hp3_x7, add_zero_imm])
              ((reg_ne hr4 .x5 (by decide)).trans ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans ((reg_eq hr1).trans (by rfl)))))
          obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r⟩ := mk_step_reg (by decide)
            (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hc11))
          have he1_pc : e1.pc = CODE_BASE + 48#64 := by rw [he1_pc', hpd]; rfl
          have he1_x1 : e1.getReg .x1 = HALT_ADDR := (reg_ne he1_r .x1 (by decide)).trans hx1d
          have he2r := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd'.trans hcd, he1_pc]; exact hc12) (by rw [he1_x1]; rfl)
          rw [MachineState.setReg_x0] at he2r
          obtain ⟨sf, he2, he2_pc', _, _, he2_c, he2_r⟩ := mk_step_pc he2r
          have hx10f : sf.getReg .x10 = sumRangeAux a.length 0 0#64 f := by
            rw [he2_r .x10, reg_eq he1_r, hx5d, add_zero_imm]
          refine ⟨(4 + stl) + 2, sf,
            stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 sf he2, stepN_zero]),
            by rw [he2_pc', he1_x1]; rfl, ?_, ?_⟩
          · rw [he2_c, he1_c]; rw [hp4_c] at hcod; obtain ⟨ha', hm', hb', hd'⟩ := hcod
            have hsz : pureInputSize [a, b] = a.length := by simp [pureInputSize, hab_len]
            rw [hsz]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostBound.eval, AxisBound.eval, dotBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha' hm' hb' hd' ⊢ <;> omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply denotePureValid_of_unique rfl
            · refine ⟨rfl, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofPure, EvalEnv.pushBVar,
                  List.getD_cons_zero, List.getD_cons_succ, hx10f, bv64_toNat_ofNat_lt a.length hmax_a]
                change (sumRangeAux a.length 0 0#64 f == sumRangeAux (a.length - 0) 0 0#64 f) = true
                simp
              · exact absurd hp' List.not_mem_nil
            · intro v hve
              have h1 := hve.2 _ (List.mem_cons_self ..)
              simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofPure, EvalEnv.pushBVar,
                List.getD_cons_zero, List.getD_cons_succ, bv64_toNat_ofNat_lt a.length hmax_a] at h1
              rw [hx10f]; simpa [f] using eq_of_beq h1

private theorem dot_withinBudget (min0 max0 min1 max1 : Nat) (tie : TiePolicy) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlin : 7 * bud.linDen ≤ bud.linNum) (hcon : 6 ≤ bud.constVal) :
    WithinBudget (dotSpec min0 max0 min1 max1 tie bud) dotBound := by
  unfold dotSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : dotBound.totalSteps n = 7 * n + 6 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, dotBound, eval_lin_bound]; omega
  rw [htot]
  exact budget_lin_within 7 6 bud hden hlin hcon n

private theorem dot_nonVacuous (min0 max0 min1 max1 : Nat)
    (h10 : 1 ≤ min0) (hle0 : min0 ≤ max0) (h11 : 1 ≤ min1) (hle1 : min1 ≤ max1)
    (hsum : max0 + max1 ≤ MAX_ARRAY_LEN) (hov0 : min0 ≤ max1) (hov1 : min1 ≤ max0)
    (tie : TiePolicy) (bud : BudgetExpr) :
    NonVacuous (dotSpec min0 max0 min1 max1 tie bud) := by
  let m := max min0 min1
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate m 0#64, List.replicate m 0#64], scalars := [] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp [MAX_ARRAY_LEN] at hsum ⊢; omega, ?_⟩
    · intro i hi _
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl <;> (simp [MAX_ARRAY_LEN] at hsum ⊢; omega)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
      · exact absurd hp' List.not_mem_nil
  · intro inp _
    let rhs := evalExpr (EvalEnv.ofPure inp []) (.sumRange (.lit 0#64) (.arrLen 0) (.binOp .mul (.arrElem 0 (.bvar 0)) (.arrElem 1 (.bvar 0))))
    refine ⟨[rhs + 1#64], rfl, fun hens => ?_⟩
    have h1' := hens.2 _ (List.mem_cons_self ..)
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1'
    exact word_add_one_ne_self rhs (eq_of_beq h1')
"""

LEAN_TARGET_FIRST = r"""
/-! ### Target Family 7: FirstIndex(op) (10 RV64IM instructions, 4n+6, all 6 CmpOps) -/

private def firstSpec (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) : WrelaSpec :=
  .pure
    { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
      scalarCount := 1
      outWords    := 1
      outIsArray  := false
      requires    := []
      ensures     :=
        [ .or
            (.and
              (.and (.cmp .lt (.outWord 0) (.arrLen 0))
                    (.cmp op (.arrElem 0 (.outWord 0)) (.scalar 0)))
              (.forallR (.lit 0#64) (.outWord 0) (.cmp (cmpNeg op) (.arrElem 0 (.bvar 0)) (.scalar 0))))
            (.and (.cmp .eq (.outWord 0) (.arrLen 0))
                  (.forallR (.lit 0#64) (.arrLen 0) (.cmp (cmpNeg op) (.arrElem 0 (.bvar 0)) (.scalar 0)))) ]
      tie         := tie
      budget      := bud }

private def firstWords (op : CmpOp) : List InstWord :=
  [ 0x00050293#32, 0x00359313#32, 0x00650333#32, 0x0002be83#32,
    encode (cmpBranchInstr op 12#13 false),
    0x00828293#32, 0xfe62eae3#32, 0x40a28533#32, 0x00355513#32, 0x00008067#32 ]

private def firstBound : CostBound :=
  { alu    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }
    mem    := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }
    branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem first_noSeed (op : CmpOp) : ∀ w ∈ firstWords op, isSeedWord w = false :=
  noSeed_of_map_encode
    [.ADDI .x5 .x10 0#12, .SLLI .x6 .x11 3#6, .ADD .x6 .x10 .x6, .LD .x29 .x5 0#12,
     cmpBranchInstr op 12#13 false, .ADDI .x5 .x5 8#12,
     .BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 12)), .SUB .x10 .x5 .x10,
     .SRLI .x10 .x10 3#6, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · trivial
      · cases op <;> (unfold cmpBranchInstr Instr.validEncoding; decide)
      · trivial
      · unfold Instr.validEncoding; decide
      · trivial
      · trivial
      · trivial)

private theorem first_fetch (op : CmpOp) (k : Nat) (w : InstWord) (i : Instr)
    (hk : (firstWords op)[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE (firstWords op) (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE (firstWords op) k hb, hk, hw]

private theorem first_totalCorrect (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) :
    TotalCorrect (firstSpec minLen maxLen op tie bud) (firstWords op) firstBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by cases op <;> decide)
    (fun _ h => h.2.2.2.2.2.2.2.1) (first_noSeed op)
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha] at haLen
    | nil =>
      cases hs : inp.scalars with
      | nil => simp [hs] at hsLen
      | cons arg srest =>
        cases srest with
        | cons _ _ => simp [hs] at hsLen
        | nil =>
          have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = { arrays := [xs], scalars := [arg] } := by cases inp; simp_all
          rw [hinp]
          have hc0 := first_fetch op 0 _ (.ADDI .x5  .x10 0#12) rfl rfl (by decide)
          have hc1 := first_fetch op 1 _ (.SLLI .x6  .x11 3#6)  rfl rfl (by decide)
          have hc2 := first_fetch op 2 _ (.ADD  .x6  .x10 .x6)  rfl rfl (by decide)
          have hc3 := first_fetch op 3 _ (.LD   .x29 .x5  0#12) rfl rfl (by decide)
          have hc4 : loadWords CODE_BASE (firstWords op) (CODE_BASE + BitVec.ofNat 64 (4 * 4)) =
              some (encode (cmpBranchInstr op 12#13 false)) :=
            first_fetch op 4 _ (cmpBranchInstr op 12#13 false) rfl rfl (by decide)
          have hc5 := first_fetch op 5 _ (.ADDI .x5  .x5  8#12) rfl rfl (by decide)
          have hc6 := first_fetch op 6 _ (.BLTU .x5  .x6  (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
          have hc7 := first_fetch op 7 _ (.SUB  .x10 .x5  .x10) rfl rfl (by decide)
          have hc8 := first_fetch op 8 _ (.SRLI .x10 .x10 3#6)  rfl rfl (by decide)
          have hc9 := first_fetch op 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hepi : ∀ (s : MachineState) (idx : Nat),
              s.code = loadWords CODE_BASE (firstWords op) → s.pc = CODE_BASE + 28#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
              s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * idx) → idx ≤ xs.length →
              ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x10 = BitVec.ofNat 64 idx ∧
                s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } := by
            intro s idx hsc hpc hx1 hx10 hx5 hidx
            obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_SUB s .x10 .x5 .x10 (by rw [hsc, hpc]; exact hc7))
            have hp1 : s1.pc = CODE_BASE + 32#64 := by rw [hp1', hpc]; rfl
            obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1'.trans hsc, hp1]; exact hc8))
            have hp2 : s2.pc = CODE_BASE + 36#64 := by rw [hp2', hp1]; rfl
            have hx1' : s2.getReg .x1 = HALT_ADDR := (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
            have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2'.trans (hcd1'.trans hsc), hp2]; exact hc9) (by rw [hx1']; rfl)
            rw [MachineState.setReg_x0] at hs3r
            obtain ⟨s3, hs3, hp3', _, _, hco3, hr3⟩ := mk_step_pc hs3r
            refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
              by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
            have hx10_1 : s1.getReg .x10 = (IN_BASE + BitVec.ofNat 64 (8 * idx)) - IN_BASE := (reg_eq hr1).trans (by rw [hx5, hx10])
            have hx10_2 : s2.getReg .x10 = BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * idx)) - IN_BASE) 3 := (reg_eq hr2).trans (by rw [hx10_1]; rfl)
            exact (hr3 .x10).trans (hx10_2.trans (epilogue_index_of_ptr idx (by omega)))
          have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
              (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE (firstWords op) → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 12#64 → s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
              s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) → s.getReg .x12 = arg →
              (∀ j (hj : j < k), evalCmp op (xs[j]'(by omega)) arg = false) →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 28#64 ∧
                s'.code = loadWords CODE_BASE (firstWords op) ∧ s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x10 = IN_BASE ∧
                s'.cost.le (s.cost + { alu := rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) ∧
                ∃ idx, idx ≤ xs.length ∧ s'.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * idx) ∧
                  ((∃ h : idx < xs.length, evalCmp op (xs[idx]'h) arg = true ∧
                    ∀ j (hj : j < xs.length), j < idx → evalCmp op (xs[j]'hj) arg = false) ∨
                   (idx = xs.length ∧ ∀ j (hj : j < xs.length), evalCmp op (xs[j]'hj) arg = false)) := by
            intro rem; induction rem with
            | zero => intro _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k hsum _ hsc hsm hpc hx1 hx10 hx5 hx6 hx12 hprev
              have hk_lt : k < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x5 0#12 (by rw [hsc, hpc]; exact hc3) (by rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE (firstWords op) := hcd1'.trans hsc
              have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
                rw [reg_eq hr1, hsm, hx5, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
              have hx12_1 : s1.getReg .x12 = arg := (reg_ne hr1 .x12 (by decide)).trans hx12
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
                step_cmpBranch op 12#13 false s1 (xs[k]'hk_lt) arg (by rw [hcd1, hp1]; exact hc4)
                  (by decide) (by rw [hp1]; rfl) hx29 hx12_1
              cases hcond : evalCmp op (xs[k]'hk_lt) arg with
              | true =>
                rw [hcond] at hp2'
                refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                  by rw [hp2', hp1]; rfl, hcd2'.trans hcd1,
                  (hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1),
                  (hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10),
                  by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  k, by omega, (hr2 .x5).trans ((reg_ne hr1 .x5 (by decide)).trans hx5),
                  Or.inl ⟨hk_lt, hcond, fun j _ hlt => hprev j hlt⟩⟩
              | false =>
                rw [hcond] at hp2'
                have hp2 : s2.pc = CODE_BASE + 20#64 := by rw [hp2', hp1]; rfl
                have hcd2 : s2.code = loadWords CODE_BASE (firstWords op) := hcd2'.trans hcd1
                obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                  (step_ADDI s2 .x5 .x5 8#12 (by rw [hcd2, hp2]; exact hc5))
                have hp3 : s3.pc = CODE_BASE + 24#64 := by rw [hp3', hp2]; rfl
                have hcd3 : s3.code = loadWords CODE_BASE (firstWords op) := hcd3'.trans hcd2
                have hx5_3 : s3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                  rw [reg_eq hr3, hr2 .x5, reg_ne hr1 .x5 (by decide), hx5]; exact ptr_add8 k (by omega)
                have hx6_3 : s3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
                  (reg_ne hr3 .x6 (by decide)).trans ((hr2 .x6).trans ((reg_ne hr1 .x6 (by decide)).trans hx6))
                obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
                  (step_BLTU s3 .x5 .x6 (BitVec.ofNat 13 (8192 - 12)) (by rw [hcd3, hp3]; exact hc6)
                    (by decide) (fun _ => by rw [hp3]; rfl))
                have hult : BitVec.ult (s3.getReg .x5) (s3.getReg .x6) = decide (k + 1 < xs.length) := by
                  rw [hx5_3, hx6_3]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
                have hrun4 : stepN 4 s = some s4 := by
                  rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
                have hprev1 : ∀ j (hj : j < k + 1), evalCmp op (xs[j]'(by omega)) arg = false := by
                  intro j hj; by_cases hjk : j < k
                  · exact hprev j hjk
                  · have hjeq : j = k := by omega
                    subst hjeq; exact hcond
                cases rem' with
                | zero =>
                  have hnl : ¬ (k + 1 < xs.length) := by omega
                  refine ⟨4, s4, hrun4,
                    by rw [hp4', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp3]; rfl,
                    hcd4'.trans hcd3,
                    (hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))),
                    (hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10))),
                    by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    k + 1, by omega, (hr4 .x5).trans hx5_3, Or.inr ⟨by omega, fun j hj => hprev1 j (by omega)⟩⟩
                | succ rem'' =>
                  have hlt : k + 1 < xs.length := by omega
                  obtain ⟨str, se, hrr, hpe, hce, hx1e, hx10e, hcoe, idx, hidx, hx5e, hpr⟩ :=
                    ih s4 (k + 1) (by omega) (by omega) (hcd4'.trans hcd3)
                      (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hsm))))
                      (by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl)
                      ((hr4 .x1).trans ((reg_ne hr3 .x1 (by decide)).trans ((hr2 .x1).trans ((reg_ne hr1 .x1 (by decide)).trans hx1))))
                      ((hr4 .x10).trans ((reg_ne hr3 .x10 (by decide)).trans ((hr2 .x10).trans ((reg_ne hr1 .x10 (by decide)).trans hx10))))
                      ((hr4 .x5).trans hx5_3) ((hr4 .x6).trans hx6_3)
                      ((hr4 .x12).trans ((reg_ne hr3 .x12 (by decide)).trans ((hr2 .x12).trans hx12_1))) hprev1
                  refine ⟨4 + str, se, stepN_trans hrun4 hrr, hpe, hce, hx1e, hx10e, ?_, idx, hidx, hx5e, hpr⟩
                  rw [hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha', hm', hb', hd'⟩ := hcoe
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha' hm' hb' hd' ⊢ <;> omega
          let s0 := initPureState (firstWords op) { arrays := [xs], scalars := [arg] }
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x10 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
          have hcd1 : p1.code = loadWords CODE_BASE (firstWords op) := hcd1'
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_SLLI p1 .x6 .x11 3#6 (by rw [hcd1, hp1]; exact hc1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE (firstWords op) := hcd2'.trans hcd1
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
            (step_ADD p2 .x6 .x10 .x6 (by rw [hcd2, hp2]; exact hc2))
          have hx6_3 : p3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
            rw [reg_eq hr3, reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide), initPureState_x10,
                reg_eq hr2, reg_ne hr1 .x11 (by decide)]
            exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
          have hrun_pro : stepN 3 s0 = some p3 := by
            rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
          have hp3_c : p3.cost = { alu := 3, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco3, hco2, hco1]; rfl
          obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, idx, hidx, hx5d, hpr⟩ :=
            hloop xs.length p3 0 (by omega) h1len (hcd3'.trans hcd2)
              (hm3'.trans (hm2'.trans (hm1'.trans (by simp [s0]))))
              (by rw [hp3', hp2]; rfl)
              ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _))))
              ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans (initPureState_x10 _ _))))
              ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans ((reg_eq hr1).trans (by rw [initPureState_x10]; rfl))))
              hx6_3
              ((reg_ne hr3 .x12 (by decide)).trans ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans (by simp [s0, pureMetaArgs]))))
              (fun j hj => by omega)
          obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi sd idx hcd hpd hx1d hx10d hx5d hidx
          have hto : (sf.getReg .x10).toNat = idx := by rw [hx10f]; exact bv64_toNat_ofNat_lt idx (by omega)
          refine ⟨(3 + stl) + 3, sf, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf, ?_, ?_⟩
          · rw [hcf]; rw [hp3_c] at hcod; obtain ⟨ha', hm', hb', hd'⟩ := hcod
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, firstBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha' hm' hb' hd' ⊢ <;> omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply denotePureValid_of_unique rfl
            · refine ⟨rfl, fun p hp => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hp'
              · simp only [evalPred, evalExpr, EvalEnv.ofPure, List.getD_cons_zero]
                rcases hpr with ⟨hlt, hmatch, hbef⟩ | ⟨heq, hall⟩
                · left
                  refine ⟨⟨by dsimp only [evalCmp]; unfold BitVec.ult; rw [hto, bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hlt, ?_⟩, ?_⟩
                  · rw [hto, getD_eq hlt]; exact hmatch
                  · intro j _ hjlt; rw [hto] at hjlt
                    simp only [EvalEnv.pushBVar, List.getD_cons_zero]
                    rw [bv64_toNat_ofNat_lt j (by omega), getD_eq (by omega), evalCmp_cmpNeg, hbef j (by omega) hjlt]; rfl
                · right
                  refine ⟨by dsimp only [evalCmp]; rw [hx10f, heq, beq_self_eq_true], fun j _ hjlt => ?_⟩
                  rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                  simp only [EvalEnv.pushBVar, List.getD_cons_zero]
                  rw [bv64_toNat_ofNat_lt j (by omega), getD_eq hjlt, evalCmp_cmpNeg, hall j hjlt]; rfl
              · exact absurd hp' List.not_mem_nil
            · intro v hve
              have h1 := hve.2 _ (List.mem_cons_self ..)
              simp only [evalPred, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at h1
              rw [hx10f]
              rcases hpr with ⟨hlt, hmatch, hbef⟩ | ⟨heq, hall⟩
              · rcases h1 with ⟨⟨hvlt, hvm⟩, hvbef⟩ | ⟨hveq, hvall⟩
                · have hvlt_n : v.toNat < xs.length := by
                    dsimp only [evalCmp] at hvlt; unfold BitVec.ult at hvlt
                    rw [bv64_toNat_ofNat_lt xs.length hmax] at hvlt; exact of_decide_eq_true hvlt
                  rw [getD_eq hvlt_n] at hvm
                  have hne1 : ¬ v.toNat < idx := fun hlt' => by
                    have := hbef v.toNat hvlt_n hlt'; rw [hvm] at this; exact Bool.noConfusion this
                  have hne2 : ¬ idx < v.toNat := fun hlt' => by
                    have hneg := hvbef idx (Nat.zero_le _) hlt'
                    simp only [EvalEnv.pushBVar, List.getD_cons_zero] at hneg
                    rw [bv64_toNat_ofNat_lt idx (by omega), getD_eq hlt, evalCmp_cmpNeg, hmatch] at hneg
                    exact Bool.noConfusion hneg
                  have heq_n : v.toNat = idx := by omega
                  exact BitVec.eq_of_toNat_eq (by rw [heq_n, bv64_toNat_ofNat_lt idx (by omega)])
                · have hneg := hvall idx (Nat.zero_le _) (by rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hlt)
                  simp only [EvalEnv.pushBVar, List.getD_cons_zero] at hneg
                  rw [bv64_toNat_ofNat_lt idx (by omega), getD_eq hlt, evalCmp_cmpNeg, hmatch] at hneg
                  exact Bool.noConfusion hneg
              · rcases h1 with ⟨⟨hvlt, hvm⟩, _⟩ | ⟨hveq, _⟩
                · have hvlt_n : v.toNat < xs.length := by
                    dsimp only [evalCmp] at hvlt; unfold BitVec.ult at hvlt
                    rw [bv64_toNat_ofNat_lt xs.length hmax] at hvlt; exact of_decide_eq_true hvlt
                  rw [getD_eq hvlt_n, hall v.toNat hvlt_n] at hvm; exact Bool.noConfusion hvm
                · subst heq; exact eq_of_beq hveq

private theorem first_withinBudget (minLen maxLen : Nat) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlin : 4 * bud.linDen ≤ bud.linNum) (hcon : 6 ≤ bud.constVal) :
    WithinBudget (firstSpec minLen maxLen op tie bud) firstBound := by
  unfold firstSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : firstBound.totalSteps n = 4 * n + 6 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, firstBound, eval_lin_bound]; omega
  rw [htot]
  exact budget_lin_within 4 6 bud hden hlin hcon n

private theorem first_nonVacuous (minLen maxLen : Nat) (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen)
    (hmax : maxLen ≤ MAX_ARRAY_LEN) (op : CmpOp) (tie : TiePolicy) (bud : BudgetExpr) :
    NonVacuous (firstSpec minLen maxLen op tie bud) := by
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate minLen 0#64], scalars := [0#64] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp; omega, fun _ hp => absurd hp List.not_mem_nil⟩
    intro i hi _
    cases i with
    | zero => simp [MAX_ARRAY_LEN] at hmax ⊢; omega
    | succ _ => simp at hi
  · intro inp hdom
    rcases inp with ⟨arrays, scalars⟩
    rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
    cases arrays with
    | nil => exact absurd haLen Nat.zero_ne_one
    | cons xs rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj haLen) (Nat.succ_ne_zero _)
      | nil =>
        have hb0 := hbounds 0 Nat.zero_lt_one Nat.zero_lt_one
        have hxs_max : xs.length ≤ MAX_ARRAY_LEN := Nat.le_trans hb0.2.2.1 hb0.2.2.2
        refine ⟨[BitVec.ofNat 64 (xs.length + 1)], rfl, fun hens => ?_⟩
        have h1' := hens.2 _ (List.mem_cons_self ..)
        simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1'
        have hto1 : (BitVec.ofNat 64 (xs.length + 1)).toNat = xs.length + 1 :=
          Nat.mod_eq_of_lt (by unfold MAX_ARRAY_LEN at hxs_max; omega)
        have hto0 : (BitVec.ofNat 64 xs.length).toNat = xs.length := bv64_toNat_ofNat_lt xs.length hxs_max
        rcases h1' with ⟨⟨hlt, _⟩, _⟩ | ⟨heq, _⟩
        · unfold BitVec.ult at hlt; rw [hto1, hto0] at hlt; have := of_decide_eq_true hlt; omega
        · have h := congrArg BitVec.toNat (eq_of_beq heq); rw [hto1, hto0] at h; omega
"""

LEAN_TARGET_BSEARCH = r"""
/-! ### Target Family 8: BinarySearch (17 RV64IM instructions, 10*log2(n)+14, sorted require) -/

private def bsearchSpec (minLen maxLen : Nat) (bud : BudgetExpr) : WrelaSpec :=
  .pure
    { arrayBounds := [{ minLen := minLen, maxLen := maxLen }]
      scalarCount := 1
      outWords    := 1
      outIsArray  := false
      requires    :=
        [ .forallR (.lit 0#64) (.arrLen 0)
            (.forallR (.bvar 0) (.arrLen 0)
              (.cmp .le (.arrElem 0 (.bvar 1)) (.arrElem 0 (.bvar 0)))) ]
      ensures     :=
        [ .cmp .le (.outWord 0) (.arrLen 0),
          .imp (.cmp .lt (.outWord 0) (.arrLen 0)) (.cmp .eq (.arrElem 0 (.outWord 0)) (.scalar 0)),
          .imp (.cmp .eq (.outWord 0) (.arrLen 0))
            (.forallR (.lit 0#64) (.arrLen 0) (.cmp .ne (.arrElem 0 (.bvar 0)) (.scalar 0))) ]
      tie         := .any
      budget      := bud }

private def bsearchWords : List InstWord :=
  [ 0x00000293#32, 0x00058313#32, 0x006283b3#32, 0x0013d393#32,
    0x00339e13#32, 0x01c50e33#32, 0x000e3e83#32, 0x02ce8063#32,
    0x00cee663#32, 0x00038313#32, 0x0080006f#32, 0x00138293#32,
    0xfc62ece3#32, 0x00058513#32, 0x00008067#32, 0x00038513#32,
    0x00008067#32 ]

private def bsearchBound : CostBound :=
  { alu    := { linNum := 0, linDen := 1, logMul := 5, quadMul := 0, constVal := 8 }
    mem    := { linNum := 0, linDen := 1, logMul := 1, quadMul := 0, constVal := 1 }
    branch := { linNum := 0, linDen := 1, logMul := 4, quadMul := 0, constVal := 5 }
    mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

private theorem bsearch_fetch (k : Nat) (w : InstWord) (i : Instr)
    (hk : bsearchWords[k]? = some w) (hw : encode i = w) (hb : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE bsearchWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE bsearchWords k hb, hk, hw]

private theorem bsearch_noSeed : ∀ w ∈ bsearchWords, isSeedWord w = false :=
  noSeed_of_map_encode
    [.ADDI .x5 .x0 0#12, .ADDI .x6 .x11 0#12, .ADD .x7 .x5 .x6, .SRLI .x7 .x7 1#6,
     .SLLI .x28 .x7 3#6, .ADD .x28 .x10 .x28, .LD .x29 .x28 0#12, .BEQ .x29 .x12 32#13,
     .BLTU .x29 .x12 12#13, .ADDI .x6 .x7 0#12, .JAL .x0 8#21, .ADDI .x5 .x7 1#12,
     .BLTU .x5 .x6 (BitVec.ofNat 13 (8192 - 40)), .ADDI .x10 .x11 0#12, .JALR .x0 .x1 0#12,
     .ADDI .x10 .x7 0#12, .JALR .x0 .x1 0#12] rfl
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold Instr.validEncoding; decide))

private theorem bsearch_totalCorrect (minLen maxLen : Nat) (bud : BudgetExpr) :
    TotalCorrect (bsearchSpec minLen maxLen bud) bsearchWords bsearchBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) bsearch_noSeed
  intro inp hdom
  rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, hreqs⟩
  cases ha : inp.arrays with
  | nil => simp [ha] at haLen
  | cons xs rest =>
    cases rest with
    | cons _ _ => simp [ha] at haLen
    | nil =>
      cases hs : inp.scalars with
      | nil => simp [hs] at hsLen
      | cons target srest =>
        cases srest with
        | cons _ _ => simp [hs] at hsLen
        | nil =>
          have hb0 := hbounds 0 (by simp) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = { arrays := [xs], scalars := [target] } := by cases inp; simp_all
          rw [hinp]
          have hsorted : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → (xs[i]'hi).toNat ≤ (xs[j]'hj).toNat := by
            intro i j hi hj hij
            have hr0 := hreqs _ (List.mem_cons_self ..)
            rw [hinp] at hr0
            have hle := hr0 i (Nat.zero_le _) (by simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hi)
              j (by simp only [evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt i (by omega)]; exact hij)
              (by simp only [evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hj)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, List.getD_cons_succ] at hle
            rw [bv64_toNat_ofNat_lt i (by omega), bv64_toNat_ofNat_lt j (by omega), getD_eq hi, getD_eq hj] at hle
            exact of_decide_eq_true hle
          have hc0  := bsearch_fetch 0  _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
          have hc1  := bsearch_fetch 1  _ (.ADDI .x6  .x11 0#12) rfl rfl (by decide)
          have hc2  := bsearch_fetch 2  _ (.ADD  .x7  .x5  .x6)  rfl rfl (by decide)
          have hc3  := bsearch_fetch 3  _ (.SRLI .x7  .x7  1#6)  rfl rfl (by decide)
          have hc4  := bsearch_fetch 4  _ (.SLLI .x28 .x7  3#6)  rfl rfl (by decide)
          have hc5  := bsearch_fetch 5  _ (.ADD  .x28 .x10 .x28) rfl rfl (by decide)
          have hc6  := bsearch_fetch 6  _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
          have hc7  := bsearch_fetch 7  _ (.BEQ  .x29 .x12 32#13) rfl rfl (by decide)
          have hc8  := bsearch_fetch 8  _ (.BLTU .x29 .x12 12#13) rfl rfl (by decide)
          have hc9  := bsearch_fetch 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
          have hc10 := bsearch_fetch 10 _ (.JAL  .x0  8#21)      rfl rfl (by decide)
          have hc11 := bsearch_fetch 11 _ (.ADDI .x5  .x7  1#12) rfl rfl (by decide)
          have hc12 := bsearch_fetch 12 _ (.BLTU .x5  .x6  (BitVec.ofNat 13 (8192 - 40))) rfl rfl (by decide)
          have hc13 := bsearch_fetch 13 _ (.ADDI .x10 .x11 0#12) rfl rfl (by decide)
          have hc14 := bsearch_fetch 14 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hc15 := bsearch_fetch 15 _ (.ADDI .x10 .x7  0#12) rfl rfl (by decide)
          have hc16 := bsearch_fetch 16 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hfound : ∀ (s : MachineState) (mid : Nat),
              s.code = loadWords CODE_BASE bsearchWords → s.pc = CODE_BASE + 60#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x7 = BitVec.ofNat 64 mid →
              ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = BitVec.ofNat 64 mid ∧
                sf.cost = s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
            intro s mid hsc hpc hx1 hx7
            obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x7 0#12 (by rw [hsc, hpc]; exact hc15))
            have hp1 : s1.pc = CODE_BASE + 64#64 := by rw [hp1', hpc]; rfl
            have hx1' : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
            have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1'.trans hsc, hp1]; exact hc16) (by rw [hx1']; rfl)
            rw [MachineState.setReg_x0] at hs2r
            obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
            exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
              by rw [hp2', hx1']; rfl, (hr2 .x10).trans ((reg_eq hr1).trans (by rw [hx7, add_zero_imm])),
              by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩
          have hnotfound : ∀ (s : MachineState),
              s.code = loadWords CODE_BASE bsearchWords → s.pc = CODE_BASE + 52#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x11 = BitVec.ofNat 64 xs.length →
              ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = BitVec.ofNat 64 xs.length ∧
                sf.cost = s.cost + { alu := 1, mem := 0, branch := 1, mulDiv := 0 } := by
            intro s hsc hpc hx1 hx11
            obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x11 0#12 (by rw [hsc, hpc]; exact hc13))
            have hp1 : s1.pc = CODE_BASE + 56#64 := by rw [hp1', hpc]; rfl
            have hx1' : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
            have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1'.trans hsc, hp1]; exact hc14) (by rw [hx1']; rfl)
            rw [MachineState.setReg_x0] at hs2r
            obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
            exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
              by rw [hp2', hx1']; rfl, (hr2 .x10).trans ((reg_eq hr1).trans (by rw [hx11, add_zero_imm])),
              by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩
          -- Shared single-iteration probe helper (steps w2..w6, computing mid and loading xs[mid])
          have hprobe : ∀ (s : MachineState) (lo hi : Nat) (_hlt : lo < hi) (_hhi : hi ≤ xs.length),
              s.code = loadWords CODE_BASE bsearchWords → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 8#64 → s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
              s.getReg .x11 = BitVec.ofNat 64 xs.length → s.getReg .x12 = target →
              s.getReg .x5 = BitVec.ofNat 64 lo → s.getReg .x6 = BitVec.ofNat 64 hi →
              ∃ s5, stepN 5 s = some s5 ∧ s5.pc = CODE_BASE + 28#64 ∧
                s5.code = loadWords CODE_BASE bsearchWords ∧ s5.mem = initMemWords IN_BASE xs ∧
                s5.getReg .x1 = HALT_ADDR ∧ s5.getReg .x10 = IN_BASE ∧
                s5.getReg .x11 = BitVec.ofNat 64 xs.length ∧ s5.getReg .x12 = target ∧
                s5.getReg .x5 = BitVec.ofNat 64 lo ∧ s5.getReg .x6 = BitVec.ofNat 64 hi ∧
                s5.getReg .x7 = BitVec.ofNat 64 ((lo + hi) / 2) ∧
                s5.getReg .x29 = xs[(lo + hi) / 2]'(by omega) ∧
                s5.cost = s.cost + { alu := 4, mem := 1, branch := 0, mulDiv := 0 } := by
            intro s lo hi hlt hhi hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6
            let mid := (lo + hi) / 2
            have hmid_xs : mid < xs.length := by omega
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide) (step_ADD s .x7 .x5 .x6 (by rw [hsc, hpc]; exact hc2))
            have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE bsearchWords := hcd1'.trans hsc
            obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_SRLI s1 .x7 .x7 1#6 (by rw [hcd1, hp1]; exact hc3))
            have hp2 : s2.pc = CODE_BASE + 16#64 := by rw [hp2', hp1]; rfl
            have hcd2 : s2.code = loadWords CODE_BASE bsearchWords := hcd2'.trans hcd1
            have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 mid := by
              rw [reg_eq hr2, reg_eq hr1, hx5, hx6]
              exact bv64_mid_calc lo hi (by unfold MAX_ARRAY_LEN at hmax; omega)
            obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI s2 .x28 .x7 3#6 (by rw [hcd2, hp2]; exact hc4))
            have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2]; rfl
            have hcd3 : s3.code = loadWords CODE_BASE bsearchWords := hcd3'.trans hcd2
            obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADD s3 .x28 .x10 .x28 (by rw [hcd3, hp3]; exact hc5))
            have hp4 : s4.pc = CODE_BASE + 24#64 := by rw [hp4', hp3]; rfl
            have hcd4 : s4.code = loadWords CODE_BASE bsearchWords := hcd4'.trans hcd3
            have hx28_4 : s4.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * mid) := by
              rw [reg_eq hr4, reg_ne hr3 .x10 (by decide), reg_ne hr2 .x10 (by decide), reg_ne hr1 .x10 (by decide),
                  hx10, reg_eq hr3, hx7_2]
              exact congrArg (IN_BASE + ·) (sll3_mul8 mid (by omega))
            obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide)
              (step_LD s4 .x29 .x28 0#12 (by rw [hcd4, hp4]; exact hc6) (by rw [hx28_4, add_zero_imm]; exact inBase_valid_dword mid (by omega)))
            refine ⟨s5,
              by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
              by rw [hp5', hp4]; rfl, hcd5'.trans hcd4,
              hm5'.trans (hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hsm)))),
              (reg_ne hr5 .x1 (by decide)).trans ((reg_ne hr4 .x1 (by decide)).trans ((reg_ne hr3 .x1 (by decide)).trans ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)))),
              (reg_ne hr5 .x10 (by decide)).trans ((reg_ne hr4 .x10 (by decide)).trans ((reg_ne hr3 .x10 (by decide)).trans ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans hx10)))),
              (reg_ne hr5 .x11 (by decide)).trans ((reg_ne hr4 .x11 (by decide)).trans ((reg_ne hr3 .x11 (by decide)).trans ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans hx11)))),
              (reg_ne hr5 .x12 (by decide)).trans ((reg_ne hr4 .x12 (by decide)).trans ((reg_ne hr3 .x12 (by decide)).trans ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans hx12)))),
              (reg_ne hr5 .x5 (by decide)).trans ((reg_ne hr4 .x5 (by decide)).trans ((reg_ne hr3 .x5 (by decide)).trans ((reg_ne hr2 .x5 (by decide)).trans ((reg_ne hr1 .x5 (by decide)).trans hx5)))),
              (reg_ne hr5 .x6 (by decide)).trans ((reg_ne hr4 .x6 (by decide)).trans ((reg_ne hr3 .x6 (by decide)).trans ((reg_ne hr2 .x6 (by decide)).trans ((reg_ne hr1 .x6 (by decide)).trans hx6)))),
              (reg_ne hr5 .x7 (by decide)).trans ((reg_ne hr4 .x7 (by decide)).trans ((reg_ne hr3 .x7 (by decide)).trans hx7_2)),
              (reg_eq hr5).trans (by rw [hm4'.trans (hm3'.trans (hm2'.trans (hm1'.trans hsm))), hx28_4, add_zero_imm]; exact readDword_initPureMem xs mid hmid_xs hmax),
              by rw [hco5, hco4, hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
          have hloop : ∀ (f : Nat) (s : MachineState) (lo hi : Nat),
              lo < hi → hi ≤ xs.length → Nat.log2 (hi - lo) ≤ f →
              s.code = loadWords CODE_BASE bsearchWords → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 8#64 → s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
              s.getReg .x11 = BitVec.ofNat 64 xs.length → s.getReg .x12 = target →
              s.getReg .x5 = BitVec.ofNat 64 lo → s.getReg .x6 = BitVec.ofNat 64 hi →
              (∀ j (hj : j < xs.length), j < lo → (xs[j]'hj).toNat < target.toNat) →
              (∀ j (hj : j < xs.length), hi ≤ j → target.toNat < (xs[j]'hj).toNat) →
              ∃ steps sf, stepN steps s = some sf ∧ sf.pc = HALT_ADDR ∧
                sf.cost.le (s.cost + { alu := 5 * f + 6, mem := f + 1, branch := 4 * f + 5, mulDiv := 0 }) ∧
                ((∃ idx, ∃ hidx : idx < xs.length, sf.getReg .x10 = BitVec.ofNat 64 idx ∧ xs[idx]'hidx = target) ∨
                 (sf.getReg .x10 = BitVec.ofNat 64 xs.length ∧ ∀ j (hj : j < xs.length), xs[j]'hj ≠ target)) := by
            intro f; induction f with
            | zero =>
              intro s lo hi hlt hhi hlog hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6 hleft hright
              have hlen1 : hi - lo = 1 := nat_log2_zero_eq_one (hi - lo) (by omega) (by omega)
              have hmid : (lo + hi) / 2 = lo := by omega
              have hlo_lt : lo < xs.length := by omega
              obtain ⟨s5, hr5, hp5, hcd5, hm5, hx1_5, hx10_5, hx11_5, hx12_5, hx5_5, hx6_5, hx7_5, hx29_5, hco5⟩ :=
                hprobe s lo hi hlt hhi hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6
              simp only [hmid] at hx7_5 hx29_5
              have hs6r := step_BEQ s5 .x29 .x12 32#13 (by rw [hcd5, hp5]; exact hc7) (by decide) (fun _ => by rw [hp5]; rfl)
              by_cases heq : xs[lo]'hlo_lt = target
              · have hbt : (s5.getReg .x29 == s5.getReg .x12) = true := by rw [hx29_5, hx12_5, heq]; simp
                rw [hbt] at hs6r; simp only [↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ := mk_step_pc hs6r
                obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hfound s6 lo (hcd6'.trans hcd5) (by rw [hp6', hp5]; rfl)
                  ((hr6 .x1).trans hx1_5) ((hr6 .x7).trans hx7_5)
                refine ⟨5 + 1 + 2, sf, stepN_trans (stepN_trans hr5 (by rw [stepN_one]; exact hs6)) hrf, hpf,
                  by rw [hcf, hco6, hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨lo, hlo_lt, hx10f, heq⟩⟩
              · have hbf : (s5.getReg .x29 == s5.getReg .x12) = false := by
                  rw [hx29_5, hx12_5]; exact beq_false_of_ne heq
                rw [hbf] at hs6r; simp only [Bool.false_eq_true, ↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ := mk_step_pc hs6r
                have hp6 : s6.pc = CODE_BASE + 32#64 := by rw [hp6', hp5]; rfl
                have hcd6 : s6.code = loadWords CODE_BASE bsearchWords := hcd6'.trans hcd5
                have hno_any : ∀ j (hj : j < xs.length), xs[j]'hj ≠ target := by
                  intro j hj hj_eq
                  by_cases hjl : j < lo
                  · have := hleft j hj hjl; rw [hj_eq] at this; omega
                  · by_cases hjg : hi ≤ j
                    · have := hright j hj hjg; rw [hj_eq] at this; omega
                    · have : j = lo := by omega
                      subst this; exact heq hj_eq
                have hs7r := step_BLTU s6 .x29 .x12 12#13 (by rw [hcd6, hp6]; exact hc8) (by decide) (fun _ => by rw [hp6]; rfl)
                cases hlt_t : BitVec.ult (xs[lo]'hlo_lt) target with
                | true =>
                  rw [hr6 .x29, hr6 .x12, hx29_5, hx12_5, hlt_t] at hs7r; simp only [↓reduceIte] at hs7r
                  obtain ⟨s7, hs7, hp7', hcd7', _, hco7, hr7⟩ := mk_step_pc hs7r
                  have hp7 : s7.pc = CODE_BASE + 44#64 := by rw [hp7', hp6]; rfl
                  have hcd7 : s7.code = loadWords CODE_BASE bsearchWords := hcd7'.trans hcd6
                  obtain ⟨s8, hs8, hp8', hcd8', _, hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x5 .x7 1#12 (by rw [hcd7, hp7]; exact hc11))
                  have hp8 : s8.pc = CODE_BASE + 48#64 := by rw [hp8', hp7]; rfl
                  have hcd8 : s8.code = loadWords CODE_BASE bsearchWords := hcd8'.trans hcd7
                  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 hi := by
                    rw [reg_eq hr8, hr7 .x7, hr6 .x7, hx7_5, show hi = lo + 1 by omega]
                    exact bv64_add_one_nat lo
                  have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 hi := (reg_ne hr8 .x6 (by decide)).trans ((hr7 .x6).trans ((hr6 .x6).trans hx6_5))
                  have hs9r := step_BLTU s8 .x5 .x6 (BitVec.ofNat 13 (8192 - 40)) (by rw [hcd8, hp8]; exact hc12) (by decide) (fun _ => by rw [hp8]; rfl)
                  rw [hx5_8, hx6_8, bv64_ult_ofNat hi hi (by omega) (by omega)] at hs9r; simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hs9r
                  obtain ⟨s9, hs9, hp9', hcd9', _, hco9, hr9⟩ := mk_step_pc hs9r
                  obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hnotfound s9 (hcd9'.trans hcd8) (by rw [hp9', hp8]; rfl)
                    ((hr9 .x1).trans ((reg_ne hr8 .x1 (by decide)).trans ((hr7 .x1).trans ((hr6 .x1).trans hx1_5))))
                    ((hr9 .x11).trans ((reg_ne hr8 .x11 (by decide)).trans ((hr7 .x11).trans ((hr6 .x11).trans hx11_5))))
                  refine ⟨5 + 4 + 2, sf, stepN_trans (stepN_trans hr5 (by rw [stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero])) hrf,
                    hpf, by rw [hcf, hco9, hco8, hco7, hco6, hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨hx10f, hno_any⟩⟩
                | false =>
                  rw [hr6 .x29, hr6 .x12, hx29_5, hx12_5, hlt_t] at hs7r; simp only [Bool.false_eq_true, ↓reduceIte] at hs7r
                  obtain ⟨s7, hs7, hp7', hcd7', _, hco7, hr7⟩ := mk_step_pc hs7r
                  have hp7 : s7.pc = CODE_BASE + 36#64 := by rw [hp7', hp6]; rfl
                  have hcd7 : s7.code = loadWords CODE_BASE bsearchWords := hcd7'.trans hcd6
                  obtain ⟨s8, hs8, hp8', hcd8', _, hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x6 .x7 0#12 (by rw [hcd7, hp7]; exact hc9))
                  have hp8 : s8.pc = CODE_BASE + 40#64 := by rw [hp8', hp7]; rfl
                  have hcd8 : s8.code = loadWords CODE_BASE bsearchWords := hcd8'.trans hcd7
                  have hs9r := step_JAL s8 .x0 8#21 (by rw [hcd8, hp8]; exact hc10) (by decide) (by rw [hp8]; rfl)
                  rw [MachineState.setReg_x0] at hs9r
                  obtain ⟨s9, hs9, hp9', hcd9', _, hco9, hr9⟩ := mk_step_pc hs9r
                  have hp9 : s9.pc = CODE_BASE + 48#64 := by rw [hp9', hp8]; rfl
                  have hcd9 : s9.code = loadWords CODE_BASE bsearchWords := hcd9'.trans hcd8
                  have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 lo := (hr9 .x5).trans ((reg_ne hr8 .x5 (by decide)).trans ((hr7 .x5).trans ((hr6 .x5).trans hx5_5)))
                  have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 lo := (hr9 .x6).trans ((reg_eq hr8).trans (by rw [hr7 .x7, hr6 .x7, hx7_5, add_zero_imm]))
                  have hs10r := step_BLTU s9 .x5 .x6 (BitVec.ofNat 13 (8192 - 40)) (by rw [hcd9, hp9]; exact hc12) (by decide) (fun _ => by rw [hp9]; rfl)
                  rw [hx5_9, hx6_9, bv64_ult_ofNat lo lo (by omega) (by omega)] at hs10r; simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hs10r
                  obtain ⟨s10, hs10, hp10', hcd10', _, hco10, hr10⟩ := mk_step_pc hs10r
                  obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hnotfound s10 (hcd10'.trans hcd9) (by rw [hp10', hp9]; rfl)
                    ((hr10 .x1).trans ((hr9 .x1).trans ((reg_ne hr8 .x1 (by decide)).trans ((hr7 .x1).trans ((hr6 .x1).trans hx1_5)))))
                    ((hr10 .x11).trans ((hr9 .x11).trans ((reg_ne hr8 .x11 (by decide)).trans ((hr7 .x11).trans ((hr6 .x11).trans hx11_5)))))
                  refine ⟨5 + 5 + 2, sf, stepN_trans (stepN_trans hr5 (by rw [stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])) hrf,
                    hpf, by rw [hcf, hco10, hco9, hco8, hco7, hco6, hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨hx10f, hno_any⟩⟩
            | succ f' ih =>
              intro s lo hi hlt hhi hlog hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6 hleft hright
              let mid := (lo + hi) / 2
              have hmid_xs : mid < xs.length := by omega
              obtain ⟨s5, hr5, hp5, hcd5, hm5, hx1_5, hx10_5, hx11_5, hx12_5, hx5_5, hx6_5, hx7_5, hx29_5, hco5⟩ :=
                hprobe s lo hi hlt hhi hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6
              have hs6r := step_BEQ s5 .x29 .x12 32#13 (by rw [hcd5, hp5]; exact hc7) (by decide) (fun _ => by rw [hp5]; rfl)
              by_cases heq : xs[mid]'hmid_xs = target
              · have hbt : (s5.getReg .x29 == s5.getReg .x12) = true := by rw [hx29_5, hx12_5, heq]; simp
                rw [hbt] at hs6r; simp only [↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ := mk_step_pc hs6r
                obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hfound s6 mid (hcd6'.trans hcd5) (by rw [hp6', hp5]; rfl)
                  ((hr6 .x1).trans hx1_5) ((hr6 .x7).trans hx7_5)
                refine ⟨5 + 1 + 2, sf, stepN_trans (stepN_trans hr5 (by rw [stepN_one]; exact hs6)) hrf, hpf,
                  by rw [hcf, hco6, hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨mid, hmid_xs, hx10f, heq⟩⟩
              · have hbf : (s5.getReg .x29 == s5.getReg .x12) = false := by
                  rw [hx29_5, hx12_5]; exact beq_false_of_ne heq
                rw [hbf] at hs6r; simp only [Bool.false_eq_true, ↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_pc hs6r
                have hp6 : s6.pc = CODE_BASE + 32#64 := by rw [hp6', hp5]; rfl
                have hcd6 : s6.code = loadWords CODE_BASE bsearchWords := hcd6'.trans hcd5
                have hs7r := step_BLTU s6 .x29 .x12 12#13 (by rw [hcd6, hp6]; exact hc8) (by decide) (fun _ => by rw [hp6]; rfl)
                have hjoin : ∃ (stj : Nat) (sj : MachineState) (lo1 hi1 : Nat),
                    stepN stj s = some sj ∧ sj.pc = CODE_BASE + 48#64 ∧
                    sj.code = loadWords CODE_BASE bsearchWords ∧ sj.mem = initMemWords IN_BASE xs ∧
                    sj.getReg .x1 = HALT_ADDR ∧ sj.getReg .x10 = IN_BASE ∧
                    sj.getReg .x11 = BitVec.ofNat 64 xs.length ∧ sj.getReg .x12 = target ∧
                    lo1 ≤ hi1 ∧ hi1 ≤ xs.length ∧ hi1 - lo1 ≤ (hi - lo) / 2 ∧
                    sj.getReg .x5 = BitVec.ofNat 64 lo1 ∧ sj.getReg .x6 = BitVec.ofNat 64 hi1 ∧
                    sj.cost.le (s.cost + { alu := 5, mem := 1, branch := 3, mulDiv := 0 }) ∧
                    (∀ j (hj : j < xs.length), j < lo1 → (xs[j]'hj).toNat < target.toNat) ∧
                    (∀ j (hj : j < xs.length), hi1 ≤ j → target.toNat < (xs[j]'hj).toNat) := by
                  cases hlt_t : BitVec.ult (xs[mid]'hmid_xs) target with
                  | true =>
                    rw [hr6 .x29, hr6 .x12, hx29_5, hx12_5, hlt_t] at hs7r; simp only [↓reduceIte] at hs7r
                    obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc hs7r
                    have hp7 : s7.pc = CODE_BASE + 44#64 := by rw [hp7', hp6]; rfl
                    have hcd7 : s7.code = loadWords CODE_BASE bsearchWords := hcd7'.trans hcd6
                    obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x5 .x7 1#12 (by rw [hcd7, hp7]; exact hc11))
                    have hvm_lt : (xs[mid]'hmid_xs).toNat < target.toNat := of_decide_eq_true hlt_t
                    refine ⟨5 + 3, s8, mid + 1, hi,
                      stepN_trans hr5 (by rw [stepN_cons 2 s5 s6 hs6, stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]),
                      by rw [hp8', hp7]; rfl, hcd8'.trans hcd7, hm8'.trans (hm7'.trans (hm6'.trans hm5)),
                      (reg_ne hr8 .x1 (by decide)).trans ((hr7 .x1).trans ((hr6 .x1).trans hx1_5)),
                      (reg_ne hr8 .x10 (by decide)).trans ((hr7 .x10).trans ((hr6 .x10).trans hx10_5)),
                      (reg_ne hr8 .x11 (by decide)).trans ((hr7 .x11).trans ((hr6 .x11).trans hx11_5)),
                      (reg_ne hr8 .x12 (by decide)).trans ((hr7 .x12).trans ((hr6 .x12).trans hx12_5)),
                      by omega, hhi, by omega,
                      (reg_eq hr8).trans (by rw [hr7 .x7, hr6 .x7, hx7_5]; exact bv64_add_one_nat mid),
                      (reg_ne hr8 .x6 (by decide)).trans ((hr7 .x6).trans ((hr6 .x6).trans hx6_5)),
                      by rw [hco8, hco7, hco6, hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      fun j hj hjm => by have := hsorted j mid hj hmid_xs (by omega); omega, hright⟩
                  | false =>
                    rw [hr6 .x29, hr6 .x12, hx29_5, hx12_5, hlt_t] at hs7r; simp only [Bool.false_eq_true, ↓reduceIte] at hs7r
                    obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc hs7r
                    have hp7 : s7.pc = CODE_BASE + 36#64 := by rw [hp7', hp6]; rfl
                    have hcd7 : s7.code = loadWords CODE_BASE bsearchWords := hcd7'.trans hcd6
                    obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x6 .x7 0#12 (by rw [hcd7, hp7]; exact hc9))
                    have hp8 : s8.pc = CODE_BASE + 40#64 := by rw [hp8', hp7]; rfl
                    have hcd8 : s8.code = loadWords CODE_BASE bsearchWords := hcd8'.trans hcd7
                    have hs9r := step_JAL s8 .x0 8#21 (by rw [hcd8, hp8]; exact hc10) (by decide) (by rw [hp8]; rfl)
                    rw [MachineState.setReg_x0] at hs9r
                    obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ := mk_step_pc hs9r
                    have hvm_gt : target.toNat < (xs[mid]'hmid_xs).toNat := by
                      have hge : target.toNat ≤ (xs[mid]'hmid_xs).toNat := Nat.le_of_not_lt (of_decide_eq_false hlt_t)
                      have hne : (xs[mid]'hmid_xs).toNat ≠ target.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
                      omega
                    refine ⟨5 + 4, s9, lo, mid,
                      stepN_trans hr5 (by rw [stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]),
                      by rw [hp9', hp8]; rfl, hcd9'.trans hcd8, hm9'.trans (hm8'.trans (hm7'.trans (hm6'.trans hm5))),
                      (hr9 .x1).trans ((reg_ne hr8 .x1 (by decide)).trans ((hr7 .x1).trans ((hr6 .x1).trans hx1_5))),
                      (hr9 .x10).trans ((reg_ne hr8 .x10 (by decide)).trans ((hr7 .x10).trans ((hr6 .x10).trans hx10_5))),
                      (hr9 .x11).trans ((reg_ne hr8 .x11 (by decide)).trans ((hr7 .x11).trans ((hr6 .x11).trans hx11_5))),
                      (hr9 .x12).trans ((reg_ne hr8 .x12 (by decide)).trans ((hr7 .x12).trans ((hr6 .x12).trans hx12_5))),
                      by omega, by omega, by omega,
                      (hr9 .x5).trans ((reg_ne hr8 .x5 (by decide)).trans ((hr7 .x5).trans ((hr6 .x5).trans hx5_5))),
                      (hr9 .x6).trans ((reg_eq hr8).trans (by rw [hr7 .x7, hr6 .x7, hx7_5, add_zero_imm])),
                      by rw [hco9, hco8, hco7, hco6, hco5]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      hleft, fun j hj hjm => by have := hsorted mid j hmid_xs hj hjm; omega⟩
                obtain ⟨stj, sj, lo1, hi1, hrj, hpj, hcdj, hmj, hx1j, hx10j, hx11j, hx12j, hle1, hhi1, hhalf, hx5j, hx6j, hcoj, hl1, hr1'⟩ := hjoin
                have hsbr_r := step_BLTU sj .x5 .x6 (BitVec.ofNat 13 (8192 - 40)) (by rw [hcdj, hpj]; exact hc12) (by decide) (fun _ => by rw [hpj]; rfl)
                obtain ⟨sb, hsb, hpb', hcdb', hmb', hcob, hrb⟩ := mk_step_pc hsbr_r
                have hult_j : BitVec.ult (sj.getReg .x5) (sj.getReg .x6) = decide (lo1 < hi1) := by
                  rw [hx5j, hx6j]; exact bv64_ult_ofNat lo1 hi1 (by omega) (by omega)
                by_cases hcont : lo1 < hi1
                · have hge2 : 2 ≤ hi - lo := by omega
                  have hlog_div : Nat.log2 (hi - lo) = Nat.log2 ((hi - lo) / 2) + 1 := nat_log2_div2 (hi - lo) hge2
                  have hlog1 : Nat.log2 (hi1 - lo1) ≤ f' := by have hm := nat_log2_mono hhalf; omega
                  obtain ⟨str, sf, hrr, hpf, hcf, hrf⟩ :=
                    ih sb lo1 hi1 hcont hhi1 hlog1 (hcdb'.trans hcdj) (hmb'.trans hmj)
                      (by rw [hpb', hult_j, decide_eq_true hcont]; simp only [↓reduceIte, hpj]; rfl)
                      ((hrb .x1).trans hx1j) ((hrb .x10).trans hx10j) ((hrb .x11).trans hx11j) ((hrb .x12).trans hx12j)
                      ((hrb .x5).trans hx5j) ((hrb .x6).trans hx6j) hl1 hr1'
                  refine ⟨stj + 1 + str, sf, stepN_trans (stepN_trans hrj (by rw [stepN_one]; exact hsb)) hrr, hpf, ?_, hrf⟩
                  have hsb_c : sb.cost.le (s.cost + { alu := 5, mem := 1, branch := 4, mulDiv := 0 }) := by
                    rw [hcob]; exact CostVec.le_trans (CostVec.add_le_add hcoj (CostVec.le_refl _)) (by rw [CostVec.add_assoc]; exact CostVec.le_refl _)
                  exact costVec_le_add_le hsb_c hcf ⟨by simp; omega, by simp; omega, by simp; omega, by simp⟩
                · have heq1 : lo1 = hi1 := by omega
                  obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hnotfound sb (hcdb'.trans hcdj)
                    (by rw [hpb', hult_j, decide_eq_false hcont]; simp only [Bool.false_eq_true, ↓reduceIte, hpj]; rfl)
                    ((hrb .x1).trans hx1j) ((hrb .x11).trans hx11j)
                  have hno_any : ∀ j (hj : j < xs.length), xs[j]'hj ≠ target := by
                    intro j hj hj_eq
                    by_cases hjl : j < lo1
                    · have := hl1 j hj hjl; rw [hj_eq] at this; omega
                    · have := hr1' j hj (by omega); rw [hj_eq] at this; omega
                  refine ⟨stj + 1 + 2, sf, stepN_trans (stepN_trans hrj (by rw [stepN_one]; exact hsb)) hrf, hpf, ?_, Or.inr ⟨hx10f, hno_any⟩⟩
                  rw [hcf, hcob]; obtain ⟨ha', hm', hb', hd'⟩ := hcoj
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha' hm' hb' hd' ⊢ <;> omega
          let s0 := initPureState bsearchWords { arrays := [xs], scalars := [target] }
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x0 0#12 (by rw [initPureState_code, initPureState_pc]; exact hc0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
          have hcd1 : p1.code = loadWords CODE_BASE bsearchWords := hcd1'
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_ADDI p1 .x6 .x11 0#12 (by rw [hcd1, hp1]; exact hc1))
          have hrun_pro : stepN 2 s0 = some p2 := by
            rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero]
          have hp2_c : p2.cost = { alu := 2, mem := 0, branch := 0, mulDiv := 0 } := by rw [hco2, hco1]; rfl
          obtain ⟨stl, sf, hrl, hpf, hcol, hres⟩ :=
            hloop (Nat.log2 xs.length) p2 0 xs.length (by omega) (Nat.le_refl _) (by simp)
              (hcd2'.trans hcd1) (hm2'.trans (hm1'.trans (by simp [s0])))
              (by rw [hp2', hp1]; rfl)
              ((reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans (initPureState_x1 _ _)))
              ((reg_ne hr2 .x10 (by decide)).trans ((reg_ne hr1 .x10 (by decide)).trans (initPureState_x10 _ _)))
              ((reg_ne hr2 .x11 (by decide)).trans ((reg_ne hr1 .x11 (by decide)).trans (by simp [s0, pureMetaArgs])))
              ((reg_ne hr2 .x12 (by decide)).trans ((reg_ne hr1 .x12 (by decide)).trans (by simp [s0, pureMetaArgs])))
              ((reg_ne hr2 .x5 (by decide)).trans ((reg_eq hr1).trans (by rfl)))
              ((reg_eq hr2).trans (by rw [reg_ne hr1 .x11 (by decide)]; simp [s0, pureMetaArgs]))
              (fun j _ hj => by omega) (fun j hj hjg => by omega)
          refine ⟨2 + stl, sf, stepN_trans hrun_pro hrl, hpf, ?_, ?_⟩
          · rw [hp2_c] at hcol; obtain ⟨ha', hm', hb', hd'⟩ := hcol
            have hnl2 : natLog2 xs.length = Nat.log2 xs.length := by
              unfold natLog2; simp [show (xs.length == 0) = false by cases h : xs.length <;> simp_all]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, bsearchBound, eval_log_bound, hnl2,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha' hm' hb' hd' ⊢ <;> omega
          · simp only [Bool.false_eq_true, ↓reduceIte, denotePureValid, denotePureEnsures]
            refine ⟨rfl, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
              rcases hres with ⟨idx, hidx, hx10, _⟩ | ⟨hx10, _⟩
              · rw [hx10]; unfold BitVec.ule; rw [bv64_toNat_ofNat_lt idx (by omega), bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true (by omega)
              · rw [hx10]; exact ule_refl _
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
                intro hlt
                rcases hres with ⟨idx, hidx, hx10, heq⟩ | ⟨hx10, _⟩
                · rw [hx10, bv64_toNat_ofNat_lt idx (by omega), getD_eq hidx, heq]; simp
                · rw [hx10] at hlt; unfold BitVec.ult at hlt; exact absurd (of_decide_eq_true hlt) (Nat.lt_irrefl _)
              · rcases List.mem_cons.mp hp'' with rfl | hp'''
                · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
                  intro heq_n
                  rcases hres with ⟨idx, hidx, hx10, _⟩ | ⟨hx10, hno⟩
                  · rw [hx10] at heq_n
                    have h := congrArg BitVec.toNat (eq_of_beq heq_n)
                    rw [bv64_toNat_ofNat_lt idx (by omega), bv64_toNat_ofNat_lt xs.length hmax] at h; omega
                  · intro j _ hjlt
                    rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                    simp only [EvalEnv.pushBVar, List.getD_cons_zero]
                    rw [bv64_toNat_ofNat_lt j (by omega), getD_eq hjlt]
                    exact bne_iff_ne.mpr (hno j hjlt)
                · exact absurd hp''' List.not_mem_nil

private theorem bsearch_withinBudget (minLen maxLen : Nat) (bud : BudgetExpr)
    (hden : 1 ≤ bud.linDen) (hlog : 10 ≤ bud.logMul) (hcon : 14 ≤ bud.constVal) :
    WithinBudget (bsearchSpec minLen maxLen bud) bsearchBound := by
  unfold bsearchSpec WithinBudget; dsimp only
  refine ⟨by decide, ⟨hden, by omega⟩, fun n _ _ => ?_⟩
  have htot : bsearchBound.totalSteps n = 10 * natLog2 n + 14 := by
    simp [CostBound.totalSteps, CostVec.total, CostBound.eval, bsearchBound, eval_log_bound]; omega
  rw [htot]
  unfold BudgetExpr.eval
  have h1 : 10 * natLog2 n ≤ bud.logMul * natLog2 n := Nat.mul_le_mul_right _ hlog
  omega

private theorem bsearch_nonVacuous (minLen maxLen : Nat) (h1 : 1 ≤ minLen) (hle : minLen ≤ maxLen)
    (hmax : maxLen ≤ MAX_ARRAY_LEN) (bud : BudgetExpr) :
    NonVacuous (bsearchSpec minLen maxLen bud) := by
  apply pureSpecNonVacuous_of_witness _ { arrays := [List.replicate minLen 0#64], scalars := [0#64] }
  · unfold pureDomain; dsimp only
    refine ⟨by decide, by decide, fun _ => rfl, by simp, rfl, rfl, ?_, by simp; omega, ?_⟩
    · intro i hi _
      cases i with
      | zero => simp [MAX_ARRAY_LEN] at hmax ⊢; omega
      | succ _ => simp at hi
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro i _ _ j _ _
        simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, List.getD_cons_succ]
        have hget : ∀ k, (List.replicate minLen 0#64).getD k 0#64 = 0#64 := fun k => by
          by_cases hk : k < minLen
          · rw [getD_eq (by simp [hk])]; simp
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
        rw [hget, hget]; rfl
      · exact absurd hp' List.not_mem_nil
  · intro inp hdom
    rcases inp with ⟨arrays, scalars⟩
    rcases hdom with ⟨_, _, _, _, haLen, hsLen, hbounds, _, _⟩
    cases arrays with
    | nil => exact absurd haLen Nat.zero_ne_one
    | cons xs rest =>
      cases rest with
      | cons _ _ => exact absurd (Nat.succ.inj haLen) (Nat.succ_ne_zero _)
      | nil =>
        have hb0 := hbounds 0 Nat.zero_lt_one Nat.zero_lt_one
        have hxs_max : xs.length ≤ MAX_ARRAY_LEN := Nat.le_trans hb0.2.2.1 hb0.2.2.2
        refine ⟨[BitVec.ofNat 64 (xs.length + 1)], rfl, fun hens => ?_⟩
        have h1' := hens.2 _ (List.mem_cons_self ..)
        simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1'
        unfold BitVec.ule at h1'
        have hto1 : (BitVec.ofNat 64 (xs.length + 1)).toNat = xs.length + 1 :=
          Nat.mod_eq_of_lt (by unfold MAX_ARRAY_LEN at hxs_max; omega)
        have hto0 : (BitVec.ofNat 64 xs.length).toNat = xs.length := bv64_toNat_ofNat_lt xs.length hxs_max
        rw [hto1, hto0] at h1'
        have := of_decide_eq_true h1'; omega
"""


# ---------------------------------------------------------------------------
# Lean 4 Prefix Wire Decoders for ALL 7 Pure Target Families
# (Usable by BOTH C.bin with tail=[] AND K1.bin with arbitrary tail!)
# ---------------------------------------------------------------------------

LEAN_WIRE_DECODERS = r"""
/-! ## Compositional `decodeSpecWirePrefix` Decoders (All 8 Pure procgen.rs Families) -/

private theorem decExpr_lit (n : Nat) (v : Word) (r : List Word) :
    decodeWExprWirePrefix (n + 1) (0#64 :: v :: r) = some (.lit v, r) := by
  rw [decodeWExprWirePrefix]

private theorem decExpr_scalar (n : Nat) (idx : Word) (r : List Word) :
    decodeWExprWirePrefix (n + 1) (1#64 :: idx :: r) = some (.scalar idx.toNat, r) := by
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

private theorem decExpr_binOp (n : Nat) (opW : Word) (op : ArithOp) (r r1 r2 : List Word) (e1 e2 : WExpr)
    (hop : decodeArithOpWire opW = some op)
    (h1 : decodeWExprWirePrefix n r = some (e1, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (e2, r2)) :
    decodeWExprWirePrefix (n + 1) (8#64 :: opW :: r) = some (.binOp op e1 e2, r2) := by
  rw [decodeWExprWirePrefix, hop]; dsimp only; rw [h1]; dsimp only; rw [h2]

private theorem decExpr_sumRange (n : Nat) (r r1 r2 r3 : List Word) (lo hi body : WExpr)
    (h1 : decodeWExprWirePrefix n r = some (lo, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (hi, r2))
    (h3 : decodeWExprWirePrefix n r2 = some (body, r3)) :
    decodeWExprWirePrefix (n + 1) (15#64 :: r) = some (.sumRange lo hi body, r3) := by
  rw [decodeWExprWirePrefix, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

private theorem decExpr_countRange (n : Nat) (r r1 r2 r3 : List Word) (lo hi : WExpr) (body : WPred)
    (h1 : decodeWExprWirePrefix n r = some (lo, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (hi, r2))
    (h3 : decodeWPredWirePrefix n r2 = some (body, r3)) :
    decodeWExprWirePrefix (n + 1) (16#64 :: r) = some (.countRange lo hi body, r3) := by
  rw [decodeWExprWirePrefix, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

private theorem decPred_cmp (n : Nat) (opW : Word) (op : CmpOp) (r r1 r2 : List Word) (e1 e2 : WExpr)
    (hop : decodeCmpOpWire opW = some op)
    (h1 : decodeWExprWirePrefix n r = some (e1, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (e2, r2)) :
    decodeWPredWirePrefix (n + 1) (2#64 :: opW :: r) = some (.cmp op e1 e2, r2) := by
  rw [decodeWPredWirePrefix, hop]; dsimp only; rw [h1]; dsimp only; rw [h2]

private theorem decPred_and (n : Nat) (r r1 r2 : List Word) (p q : WPred)
    (h1 : decodeWPredWirePrefix n r = some (p, r1))
    (h2 : decodeWPredWirePrefix n r1 = some (q, r2)) :
    decodeWPredWirePrefix (n + 1) (4#64 :: r) = some (.and p q, r2) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]

private theorem decPred_or (n : Nat) (r r1 r2 : List Word) (p q : WPred)
    (h1 : decodeWPredWirePrefix n r = some (p, r1))
    (h2 : decodeWPredWirePrefix n r1 = some (q, r2)) :
    decodeWPredWirePrefix (n + 1) (5#64 :: r) = some (.or p q, r2) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]

private theorem decPred_imp (n : Nat) (r r1 r2 : List Word) (p q : WPred)
    (h1 : decodeWPredWirePrefix n r = some (p, r1))
    (h2 : decodeWPredWirePrefix n r1 = some (q, r2)) :
    decodeWPredWirePrefix (n + 1) (6#64 :: r) = some (.imp p q, r2) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]

private theorem decPred_iff (n : Nat) (r r1 r2 : List Word) (p q : WPred)
    (h1 : decodeWPredWirePrefix n r = some (p, r1))
    (h2 : decodeWPredWirePrefix n r1 = some (q, r2)) :
    decodeWPredWirePrefix (n + 1) (7#64 :: r) = some (.iff p q, r2) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]

private theorem decPred_forallR (n : Nat) (r r1 r2 r3 : List Word) (lo hi : WExpr) (body : WPred)
    (h1 : decodeWExprWirePrefix n r = some (lo, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (hi, r2))
    (h3 : decodeWPredWirePrefix n r2 = some (body, r3)) :
    decodeWPredWirePrefix (n + 1) (8#64 :: r) = some (.forallR lo hi body, r3) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

private theorem decPred_existsR (n : Nat) (r r1 r2 r3 : List Word) (lo hi : WExpr) (body : WPred)
    (h1 : decodeWExprWirePrefix n r = some (lo, r1))
    (h2 : decodeWExprWirePrefix n r1 = some (hi, r2))
    (h3 : decodeWPredWirePrefix n r2 = some (body, r3)) :
    decodeWPredWirePrefix (n + 1) (9#64 :: r) = some (.existsR lo hi body, r3) := by
  rw [decodeWPredWirePrefix, h1]; dsimp only; rw [h2]; dsimp only; rw [h3]

private theorem decCounted_zero {α : Type} (dec : List Word → Option (α × List Word)) (r : List Word) :
    decodeCountedListWirePrefix dec (0#64 :: r) = some ([], r) := by
  unfold decodeCountedListWirePrefix; dsimp only
  rw [show (0#64 : Word).toNat = 0 from rfl, ite_eq_left_iff.mpr (fun h => absurd (Nat.zero_le _) h)]
  rfl

private theorem decCounted_one {α : Type} (dec : List Word → Option (α × List Word))
    {r r1 : List Word} {a : α} (hl : 1 ≤ r.length) (h1 : dec r = some (a, r1)) :
    decodeCountedListWirePrefix dec (1#64 :: r) = some ([a], r1) := by
  unfold decodeCountedListWirePrefix; dsimp only
  rw [show (1#64 : Word).toNat = 1 from rfl, ite_eq_left_iff.mpr (fun h => absurd hl h)]
  rw [decodeListWirePrefix, h1]; rfl

private theorem decCounted_two {α : Type} (dec : List Word → Option (α × List Word))
    {r r1 r2 : List Word} {a b : α} (hl : 2 ≤ r.length)
    (h1 : dec r = some (a, r1)) (h2 : dec r1 = some (b, r2)) :
    decodeCountedListWirePrefix dec (2#64 :: r) = some ([a, b], r2) := by
  unfold decodeCountedListWirePrefix; dsimp only
  rw [show (2#64 : Word).toNat = 2 from rfl, ite_eq_left_iff.mpr (fun h => absurd hl h)]
  rw [decodeListWirePrefix, h1]; dsimp only; rw [decodeListWirePrefix, h2]; rfl

private theorem decCounted_three {α : Type} (dec : List Word → Option (α × List Word))
    {r r1 r2 r3 : List Word} {a b c : α} (hl : 3 ≤ r.length)
    (h1 : dec r = some (a, r1)) (h2 : dec r1 = some (b, r2)) (h3 : dec r2 = some (c, r3)) :
    decodeCountedListWirePrefix dec (3#64 :: r) = some ([a, b, c], r3) := by
  unfold decodeCountedListWirePrefix; dsimp only
  rw [show (3#64 : Word).toNat = 3 from rfl, ite_eq_left_iff.mpr (fun h => absurd hl h)]
  rw [decodeListWirePrefix, h1]; dsimp only; rw [decodeListWirePrefix, h2]; dsimp only; rw [decodeListWirePrefix, h3]; rfl

private theorem decBudget_prefix (b0 b1 b2 b3 b4 : Word) (tail : List Word) (hden : 1 ≤ b1.toNat) :
    decodeBudgetExprWirePrefix (b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some ({ linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  unfold decodeBudgetExprWirePrefix; dsimp only
  rw [ite_eq_left_iff.mpr (fun h => absurd hden h)]

private theorem decTie_of_le2 (w : Word) (h : w.toNat ≤ 2) :
    decodeTiePolicyWire w = some (tieOfWord w) := by
  rcases tie_of_le2 h with rfl | rfl | rfl <;> rfl

private theorem decodeSpecWirePrefix_pure_eq (rest tail : List Word) (d : PureSpecDef)
    (h : decodePureSpecDefWirePrefix (rest.length + 1) rest = some (d, tail)) :
    decodeSpecWirePrefix (0#64 :: rest) = some (.pure d, tail) := by
  unfold decodeSpecWirePrefix
  simp only [List.length_cons, h]

private theorem decodeSpecWirePrefix_sum
    (w2 w3 w22 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (htie : w22.toNat ≤ 2) (hden : 1 ≤ b1.toNat) :
    decodeSpecWirePrefix
      (0#64 :: 1#64 :: w2 :: w3 :: 0#64 :: 1#64 :: 0#64 :: 0#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       3#64 :: 0#64 :: 7#64 :: 0#64 :: w22 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (sumSpec w2.toNat w3.toNat (tieOfWord w22)
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 24
  have hfl : (1#64 :: w2 :: w3 :: 0#64 :: 1#64 :: 0#64 :: 0#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       3#64 :: 0#64 :: 7#64 :: 0#64 :: w22 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 4 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_one decodeArrayBoundWirePrefix (by simp) rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  rw [decCounted_zero]; dsimp only
  have he : decodeWPredWirePrefix (fuel + 4)
      (2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       3#64 :: 0#64 :: 7#64 :: 0#64 :: w22 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (.cmp .eq (.outWord 0) (.sumRange (.lit 0#64) (.arrLen 0) (.arrElem 0 (.bvar 0))),
        w22 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_cmp (fuel + 3) 0#64 .eq _ _ _ _ _ rfl
      (decExpr_outWord (fuel + 2) 0#64 _)
      (decExpr_sumRange (fuel + 2) _ _ _ _ _ _ _
        (decExpr_lit (fuel + 1) 0#64 _)
        (decExpr_arrLen (fuel + 1) 0#64 _)
        (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _)))
  rw [decCounted_one _ (by simp) he]; dsimp only
  rw [decTie_of_le2 w22 htie]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl

private theorem decodeSpecWirePrefix_count
    (w2 w3 w19 w26 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (hop : w19.toNat ≤ 5) (htie : w26.toNat ≤ 2) (hden : 1 ≤ b1.toNat) :
    decodeSpecWirePrefix
      (0#64 :: 1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 0#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 16#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: w19 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w26 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (countSpec w2.toNat w3.toNat (cmpOfWord w19) (tieOfWord w26)
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 27
  have hfl : (1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 0#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 16#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: w19 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w26 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 5 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_one decodeArrayBoundWirePrefix (by simp) rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  rw [decCounted_zero]; dsimp only
  have he : decodeWPredWirePrefix (fuel + 5)
      (2#64 :: 0#64 :: 4#64 :: 0#64 :: 16#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: w19 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w26 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (.cmp .eq (.outWord 0) (.countRange (.lit 0#64) (.arrLen 0) (.cmp (cmpOfWord w19) (.arrElem 0 (.bvar 0)) (.scalar 0))),
        w26 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_cmp (fuel + 4) 0#64 .eq _ _ _ _ _ rfl
      (decExpr_outWord (fuel + 3) 0#64 _)
      (decExpr_countRange (fuel + 3) _ _ _ _ _ _ _
        (decExpr_lit (fuel + 2) 0#64 _)
        (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) w19 (cmpOfWord w19) _ _ _ _ _ (decodeCmpOpWire_cmpOfWord hop)
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
          (decExpr_scalar (fuel + 1) 0#64 _)))
  rw [decCounted_one _ (by simp) he]; dsimp only
  rw [decTie_of_le2 w26 htie]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl

private theorem decodeSpecWirePrefix_extremum (isMax : Bool)
    (w2 w3 w30 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (htie : w30.toNat ≤ 2) (hden : 1 ≤ b1.toNat) :
    decodeSpecWirePrefix
      (0#64 :: 1#64 :: w2 :: w3 :: 0#64 :: 1#64 :: 0#64 :: 0#64 :: 2#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
       3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
       3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 ::
       w30 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (extremumSpec isMax w2.toNat w3.toNat (tieOfWord w30)
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 32
  have hfl : (1#64 :: w2 :: w3 :: 0#64 :: 1#64 :: 0#64 :: 0#64 :: 2#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
       3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
       3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 ::
       w30 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 4 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_one decodeArrayBoundWirePrefix (by simp) rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  rw [decCounted_zero]; dsimp only
  let rest2 : List Word :=
    8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 3#64 ::
    3#64 :: 0#64 :: (if isMax then 7#64 else 4#64) :: 0#64 ::
    3#64 :: 0#64 :: (if isMax then 4#64 else 7#64) :: 0#64 ::
    w30 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail
  have hp1 : decodeWPredWirePrefix (fuel + 4) (2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: rest2) =
      some (.cmp .lt (.outWord 0) (.arrLen 0), rest2) :=
    decPred_cmp (fuel + 3) 2#64 .lt _ _ _ _ _ rfl (decExpr_outWord (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
  have hp2 : decodeWPredWirePrefix (fuel + 4) rest2 =
      some (.forallR (.lit 0#64) (.arrLen 0)
        (.cmp .le (.arrElem 0 (if isMax then .bvar 0 else .outWord 0)) (.arrElem 0 (if isMax then .outWord 0 else .bvar 0))),
        w30 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) := by
    dsimp only [rest2]
    cases isMax
    · exact decPred_forallR (fuel + 3) _ _ _ _ _ _ _ (decExpr_lit (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) 3#64 .le _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_outWord fuel 0#64 _))
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _)))
    · exact decPred_forallR (fuel + 3) _ _ _ _ _ _ _ (decExpr_lit (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) 3#64 .le _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_outWord fuel 0#64 _)))
  rw [decCounted_two _ (by simp [rest2]) hp1 hp2]; dsimp only
  rw [decTie_of_le2 w30 htie]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl

private theorem decodeSpecWirePrefix_contains
    (w2 w3 w28 w35 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (hop : w28.toNat ≤ 5) (htie : w35.toNat ≤ 2) (hden : 1 ≤ b1.toNat) :
    decodeSpecWirePrefix
      (0#64 :: 1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 0#64 :: 2#64 ::
       2#64 :: 3#64 :: 4#64 :: 0#64 :: 0#64 :: 1#64 ::
       7#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 0#64 :: 1#64 ::
       9#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: w28 ::
       3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w35 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (containsSpec w2.toNat w3.toNat (cmpOfWord w28) (tieOfWord w35)
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 36
  have hfl : (1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 0#64 :: 2#64 ::
       2#64 :: 3#64 :: 4#64 :: 0#64 :: 0#64 :: 1#64 ::
       7#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 0#64 :: 1#64 ::
       9#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: w28 ::
       3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w35 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 5 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_one decodeArrayBoundWirePrefix (by simp) rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  rw [decCounted_zero]; dsimp only
  let rest2 : List Word :=
    7#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 0#64 :: 1#64 ::
    9#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: w28 ::
    3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
    w35 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail
  have hp1 : decodeWPredWirePrefix (fuel + 5) (2#64 :: 3#64 :: 4#64 :: 0#64 :: 0#64 :: 1#64 :: rest2) =
      some (.cmp .le (.outWord 0) (.lit 1#64), rest2) :=
    decPred_cmp (fuel + 4) 3#64 .le _ _ _ _ _ rfl (decExpr_outWord (fuel + 3) 0#64 _) (decExpr_lit (fuel + 3) 1#64 _)
  have hp2 : decodeWPredWirePrefix (fuel + 5) rest2 =
      some (.iff (.cmp .eq (.outWord 0) (.lit 1#64))
        (.existsR (.lit 0#64) (.arrLen 0) (.cmp (cmpOfWord w28) (.arrElem 0 (.bvar 0)) (.scalar 0))),
        w35 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_iff (fuel + 4) _ _ _ _ _
      (decPred_cmp (fuel + 3) 0#64 .eq _ _ _ _ _ rfl (decExpr_outWord (fuel + 2) 0#64 _) (decExpr_lit (fuel + 2) 1#64 _))
      (decPred_existsR (fuel + 3) _ _ _ _ _ _ _
        (decExpr_lit (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) w28 (cmpOfWord w28) _ _ _ _ _ (decodeCmpOpWire_cmpOfWord hop)
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
          (decExpr_scalar (fuel + 1) 0#64 _)))
  rw [decCounted_two _ (by simp [rest2]) hp1 hp2]; dsimp only
  rw [decTie_of_le2 w35 htie]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl

private theorem decodeSpecWirePrefix_dot
    (w2 w3 w4 w5 w36 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (htie : w36.toNat ≤ 2) (hden : 1 ≤ b1.toNat) :
    decodeSpecWirePrefix
      (0#64 :: 2#64 :: w2 :: w3 :: w4 :: w5 :: 0#64 :: 1#64 :: 0#64 :: 1#64 ::
       2#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 2#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 3#64 :: 1#64 :: 7#64 :: 0#64 ::
       w36 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (dotSpec w2.toNat w3.toNat w4.toNat w5.toNat (tieOfWord w36)
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 37
  have hfl : (2#64 :: w2 :: w3 :: w4 :: w5 :: 0#64 :: 1#64 :: 0#64 :: 1#64 ::
       2#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 2#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 3#64 :: 1#64 :: 7#64 :: 0#64 ::
       w36 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 5 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_two decodeArrayBoundWirePrefix (by simp) rfl rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  have hr : decodeWPredWirePrefix (fuel + 5)
      (2#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 1#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 2#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 3#64 :: 1#64 :: 7#64 :: 0#64 ::
       w36 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (.cmp .eq (.arrLen 0) (.arrLen 1),
        1#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
        8#64 :: 2#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 3#64 :: 1#64 :: 7#64 :: 0#64 ::
        w36 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_cmp (fuel + 4) 0#64 .eq _ _ _ _ _ rfl (decExpr_arrLen (fuel + 3) 0#64 _) (decExpr_arrLen (fuel + 3) 1#64 _)
  rw [decCounted_one _ (by simp) hr]; dsimp only
  have he : decodeWPredWirePrefix (fuel + 5)
      (2#64 :: 0#64 :: 4#64 :: 0#64 :: 15#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 2#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 3#64 :: 1#64 :: 7#64 :: 0#64 ::
       w36 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (.cmp .eq (.outWord 0) (.sumRange (.lit 0#64) (.arrLen 0) (.binOp .mul (.arrElem 0 (.bvar 0)) (.arrElem 1 (.bvar 0)))),
        w36 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_cmp (fuel + 4) 0#64 .eq _ _ _ _ _ rfl
      (decExpr_outWord (fuel + 3) 0#64 _)
      (decExpr_sumRange (fuel + 3) _ _ _ _ _ _ _
        (decExpr_lit (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
        (decExpr_binOp (fuel + 2) 2#64 .mul _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
          (decExpr_arrElem (fuel + 1) 1#64 _ _ _ (decExpr_bvar fuel 0#64 _))))
  rw [decCounted_one _ (by simp) he]; dsimp only
  rw [decTie_of_le2 w36 htie]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl

private theorem decodeSpecWirePrefix_first
    (w2 w3 w19 w59 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (hop : w19.toNat ≤ 5) (htie : w59.toNat ≤ 2) (hden : 1 ≤ b1.toNat) :
    let op := cmpOfWord w19
    let nw := cmpWord (cmpNeg op)
    decodeSpecWirePrefix
      (0#64 :: 1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 0#64 :: 1#64 ::
       5#64 :: 4#64 :: 4#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: w19 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: nw :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       4#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: nw :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w59 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (firstSpec w2.toNat w3.toNat op (tieOfWord w59)
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  intro op nw
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 59
  have hfl : (1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 0#64 :: 1#64 ::
       5#64 :: 4#64 :: 4#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: w19 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: nw :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       4#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: nw :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w59 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 6 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_one decodeArrayBoundWirePrefix (by simp) rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  rw [decCounted_zero]; dsimp only
  have he : decodeWPredWirePrefix (fuel + 6)
      (5#64 :: 4#64 :: 4#64 ::
       2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: w19 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: nw :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       4#64 ::
       2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: nw :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       w59 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (.or
        (.and
          (.and (.cmp .lt (.outWord 0) (.arrLen 0)) (.cmp op (.arrElem 0 (.outWord 0)) (.scalar 0)))
          (.forallR (.lit 0#64) (.outWord 0) (.cmp (cmpNeg op) (.arrElem 0 (.bvar 0)) (.scalar 0))))
        (.and (.cmp .eq (.outWord 0) (.arrLen 0))
          (.forallR (.lit 0#64) (.arrLen 0) (.cmp (cmpNeg op) (.arrElem 0 (.bvar 0)) (.scalar 0)))),
        w59 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_or (fuel + 5) _ _ _ _ _
      (decPred_and (fuel + 4) _ _ _ _ _
        (decPred_and (fuel + 3) _ _ _ _ _
          (decPred_cmp (fuel + 2) 2#64 .lt _ _ _ _ _ rfl (decExpr_outWord (fuel + 1) 0#64 _) (decExpr_arrLen (fuel + 1) 0#64 _))
          (decPred_cmp (fuel + 2) w19 op _ _ _ _ _ (decodeCmpOpWire_cmpOfWord hop)
            (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_outWord fuel 0#64 _))
            (decExpr_scalar (fuel + 1) 0#64 _)))
        (decPred_forallR (fuel + 3) _ _ _ _ _ _ _ (decExpr_lit (fuel + 2) 0#64 _) (decExpr_outWord (fuel + 2) 0#64 _)
          (decPred_cmp (fuel + 2) nw (cmpNeg op) _ _ _ _ _ (decodeCmpOpWire_cmpWord (cmpNeg op))
            (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
            (decExpr_scalar (fuel + 1) 0#64 _))))
      (decPred_and (fuel + 4) _ _ _ _ _
        (decPred_cmp (fuel + 3) 0#64 .eq _ _ _ _ _ rfl (decExpr_outWord (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _))
        (decPred_forallR (fuel + 3) _ _ _ _ _ _ _ (decExpr_lit (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
          (decPred_cmp (fuel + 2) nw (cmpNeg op) _ _ _ _ _ (decodeCmpOpWire_cmpWord (cmpNeg op))
            (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
            (decExpr_scalar (fuel + 1) 0#64 _))))
  rw [decCounted_one _ (by simp) he]; dsimp only
  rw [decTie_of_le2 w59 htie]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl

private theorem decodeSpecWirePrefix_bsearch
    (w2 w3 b0 b1 b2 b3 b4 : Word) (tail : List Word)
    (hden : 1 ≤ b1.toNat) :
    decodeSpecWirePrefix
      (0#64 :: 1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 1#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 7#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: 3#64 :: 3#64 :: 0#64 :: 7#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 ::
       3#64 ::
       2#64 :: 3#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       6#64 :: 2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 0#64 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 ::
       6#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       0#64 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) =
      some (bsearchSpec w2.toNat w3.toNat
        { linNum := b0.toNat, linDen := b1.toNat, logMul := b2.toNat, quadMul := b3.toNat, constVal := b4.toNat }, tail) := by
  apply decodeSpecWirePrefix_pure_eq
  let fuel := tail.length + 71
  have hfl : (1#64 :: w2 :: w3 :: 1#64 :: 1#64 :: 0#64 :: 1#64 ::
       8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 7#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: 3#64 :: 3#64 :: 0#64 :: 7#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 ::
       3#64 ::
       2#64 :: 3#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
       6#64 :: 2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 0#64 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 ::
       6#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
       0#64 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail).length + 1 = fuel + 5 := by
    simp only [fuel, List.length_cons]
  rw [hfl]; unfold decodePureSpecDefWirePrefix
  rw [decCounted_one decodeArrayBoundWirePrefix (by simp) rfl]; dsimp only
  rw [show decodeBoolWirePrefix [0#64] = some (false, []) from rfl]; dsimp only
  let afterReq : List Word :=
    3#64 ::
    2#64 :: 3#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 ::
    6#64 :: 2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 0#64 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 ::
    6#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
    0#64 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail
  have hr : decodeWPredWirePrefix (fuel + 5)
      (8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 7#64 :: 0#64 :: 2#64 :: 0#64 ::
       2#64 :: 3#64 :: 3#64 :: 0#64 :: 7#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: afterReq) =
      some (.forallR (.lit 0#64) (.arrLen 0)
        (.forallR (.bvar 0) (.arrLen 0) (.cmp .le (.arrElem 0 (.bvar 1)) (.arrElem 0 (.bvar 0)))), afterReq) :=
    decPred_forallR (fuel + 4) _ _ _ _ _ _ _ (decExpr_lit (fuel + 3) 0#64 _) (decExpr_arrLen (fuel + 3) 0#64 _)
      (decPred_forallR (fuel + 3) _ _ _ _ _ _ _ (decExpr_bvar (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) 3#64 .le _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 1#64 _))
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))))
  rw [decCounted_one _ (by simp [afterReq]) hr]; dsimp only
  dsimp only [afterReq]
  let e2Tail : List Word :=
    6#64 :: 2#64 :: 0#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 8#64 :: 0#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 1#64 :: 3#64 :: 0#64 :: 7#64 :: 0#64 :: 1#64 :: 0#64 ::
    0#64 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail
  let e1Tail : List Word :=
    6#64 :: 2#64 :: 2#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: 2#64 :: 0#64 :: 3#64 :: 0#64 :: 4#64 :: 0#64 :: 1#64 :: 0#64 :: e2Tail
  have he0 : decodeWPredWirePrefix (fuel + 5) (2#64 :: 3#64 :: 4#64 :: 0#64 :: 2#64 :: 0#64 :: e1Tail) =
      some (.cmp .le (.outWord 0) (.arrLen 0), e1Tail) :=
    decPred_cmp (fuel + 4) 3#64 .le _ _ _ _ _ rfl (decExpr_outWord (fuel + 3) 0#64 _) (decExpr_arrLen (fuel + 3) 0#64 _)
  have he1 : decodeWPredWirePrefix (fuel + 5) e1Tail =
      some (.imp (.cmp .lt (.outWord 0) (.arrLen 0)) (.cmp .eq (.arrElem 0 (.outWord 0)) (.scalar 0)), e2Tail) :=
    decPred_imp (fuel + 4) _ _ _ _ _
      (decPred_cmp (fuel + 3) 2#64 .lt _ _ _ _ _ rfl (decExpr_outWord (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _))
      (decPred_cmp (fuel + 3) 0#64 .eq _ _ _ _ _ rfl
        (decExpr_arrElem (fuel + 2) 0#64 _ _ _ (decExpr_outWord (fuel + 1) 0#64 _))
        (decExpr_scalar (fuel + 2) 0#64 _))
  have he2 : decodeWPredWirePrefix (fuel + 5) e2Tail =
      some (.imp (.cmp .eq (.outWord 0) (.arrLen 0))
        (.forallR (.lit 0#64) (.arrLen 0) (.cmp .ne (.arrElem 0 (.bvar 0)) (.scalar 0))),
        0#64 :: b0 :: b1 :: b2 :: b3 :: b4 :: tail) :=
    decPred_imp (fuel + 4) _ _ _ _ _
      (decPred_cmp (fuel + 3) 0#64 .eq _ _ _ _ _ rfl (decExpr_outWord (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _))
      (decPred_forallR (fuel + 3) _ _ _ _ _ _ _ (decExpr_lit (fuel + 2) 0#64 _) (decExpr_arrLen (fuel + 2) 0#64 _)
        (decPred_cmp (fuel + 2) 1#64 .ne _ _ _ _ _ rfl
          (decExpr_arrElem (fuel + 1) 0#64 _ _ _ (decExpr_bvar fuel 0#64 _))
          (decExpr_scalar (fuel + 1) 0#64 _)))
  rw [decCounted_three _ (by simp [e1Tail, e2Tail]) he0 he1 he2]; dsimp only
  rw [show decodeTiePolicyWire 0#64 = some .any from rfl]; dsimp only
  rw [decBudget_prefix b0 b1 b2 b3 b4 tail hden]; rfl
"""

LEAN_ALL_TARGETS_AND_DECODERS = (
    LEAN_CORE_HELPERS
    + LEAN_TARGET_SUM
    + LEAN_TARGET_COUNT
    + LEAN_TARGET_EXTREMUM
    + LEAN_TARGET_CONTAINS
    + LEAN_TARGET_DOT
    + LEAN_TARGET_FIRST
    + LEAN_TARGET_BSEARCH
    + LEAN_WIRE_DECODERS
)
