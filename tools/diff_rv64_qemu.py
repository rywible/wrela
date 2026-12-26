#!/usr/bin/env python3
"""Differential oracle testing Wrela.Isa.Rv64 (rv64_diff_runner) against real qemu-riscv64.

Covers all 89 unified RV64 instructions (62 RV64IM + 5 Zbb + 10 integer RVV 1.0 +
12 A/FENCE/FENCE.TSO/Zkr) with:
  - Full architectural state comparison vs qemu-riscv64 on EVERY test:
    all 32 GPRs (x0..x31 INCLUDING x1!), all 32 vector regs (v0..v31), vl, vtype, vill, and OUT RAM;
  - Exact 64-bit Zkr `seed` parity (zero upper-32 masking) + OPST state checks;
  - Live QEMU-vs-Lean RVV `vsetvli` vta/vma parity across all 4 `e64,m1` encodings
    (`0x018`, `0x058`, `0x098`, `0x0d8`) plus `vill=true` checks on reserved/unsupported vtypei;
  - Live QEMU + Lean `LR.D`/`SC.D` reservation invalidation tests across `MUL`/`DIV`/`REM`/Zbb/RVV/A/FENCE/SEED;
  - Deterministic randomized multi-instruction programs (straight-line, memory, control-flow, mixed extensions);
  - Live QEMU negative-fault trap verification alongside Lean negative-fault checks.
Exits non-zero on ANY register, vector, CSR, output RAM, or execution status mismatch.
"""

from __future__ import annotations

import json
import os
import random
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# Flat-memory ABI constants (must match Wrela.Isa.Rv64 and wrela/GRAMMAR.md)
RAM_BASE = 0x40000000
RAM_END = 0x40010000
IN_BASE = 0x40000000
OUT_BASE = 0x40004000
SCRATCH_BASE = 0x40008000
INIT_SP = 0x4000FFF0
HARNESS_BASE = 0x50000000
CODE_BASE = 0x80000000
HALT_ADDR = 0x80001000
ENTRY_ADDR = 0x80001800

MASK64 = (1 << 64) - 1
INT64_MIN = 0x8000000000000000
INT64_MAX = 0x7FFFFFFFFFFFFFFF
NEG1 = 0xFFFFFFFFFFFFFFFF
INT32_MIN = 0xFFFFFFFF80000000

ALL_62_MNEMONICS = {
    # RV64I R-type (10)
    "ADD", "SUB", "SLL", "SLT", "SLTU", "XOR", "SRL", "SRA", "OR", "AND",
    # RV64I I-type ALU (9)
    "ADDI", "SLTI", "SLTIU", "XORI", "ORI", "ANDI", "SLLI", "SRLI", "SRAI",
    # RV64I W-type (9)
    "ADDW", "SUBW", "SLLW", "SRLW", "SRAW", "ADDIW", "SLLIW", "SRLIW", "SRAIW",
    # RV64I Upper (2)
    "LUI", "AUIPC",
    # RV64I Loads (7)
    "LB", "LH", "LW", "LD", "LBU", "LHU", "LWU",
    # RV64I Stores (4)
    "SB", "SH", "SW", "SD",
    # RV64I Branches (6)
    "BEQ", "BNE", "BLT", "BGE", "BLTU", "BGEU",
    # RV64I Jumps (2)
    "JAL", "JALR",
    # RV64M Mul/Div (13)
    "MUL", "MULH", "MULHSU", "MULHU", "DIV", "DIVU", "REM", "REMU",
    "MULW", "DIVW", "DIVUW", "REMW", "REMUW",
}

ALL_ZBB_MNEMONICS = {"CLZ", "CTZ", "CPOP", "MINU", "MAXU"}

ALL_V_MNEMONICS = {
    "VSETVLI", "VLE64", "VSE64",
    "VADD_VV", "VSUB_VV", "VMUL_VV", "VREDSUM_VS",
    "VMV_X_S", "VMV_V_X", "VMV_V_I",
}

ALL_A_MNEMONICS = {
    "LR_D", "SC_D",
    "AMOSWAP_D", "AMOADD_D", "AMOAND_D", "AMOOR_D", "AMOXOR_D", "AMOMINU_D", "AMOMAXU_D",
    "FENCE", "FENCE_TSO", "SEED",
}

ALL_89_MNEMONICS = ALL_62_MNEMONICS | ALL_ZBB_MNEMONICS | ALL_V_MNEMONICS | ALL_A_MNEMONICS
assert len(ALL_89_MNEMONICS) == 89

VTYPEI_E64_M1_TUMU = 0x018
VTYPEI_E64_M1_TAMU = 0x058
VTYPEI_E64_M1_TUMA = 0x098
VTYPEI_E64_M1_TAMA = 0x0D8
QEMU_CPU_FLAGS = "rv64,zbb=true,v=true,vlen=128,zkr=true"

COVERED_MNEMONICS: set[str] = set()


# ---------------------------------------------------------------------------
# RV64IM bit-exact machine-word encoders
# ---------------------------------------------------------------------------

def _enc_r(funct7: int, rs2: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((funct7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def _enc_i(imm: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def _enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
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


def _enc_b(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x63) -> int:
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


def _enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def _enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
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


def _mark(name: str, word: int, track: bool = True) -> int:
    if track:
        COVERED_MNEMONICS.add(name)
    return word


# RV64I R-type
def ADD(rd: int, rs1: int, rs2: int) -> int: return _mark("ADD", _enc_r(0x00, rs2, rs1, 0x0, rd, 0x33))
def SUB(rd: int, rs1: int, rs2: int) -> int: return _mark("SUB", _enc_r(0x20, rs2, rs1, 0x0, rd, 0x33))
def SLL(rd: int, rs1: int, rs2: int) -> int: return _mark("SLL", _enc_r(0x00, rs2, rs1, 0x1, rd, 0x33))
def SLT(rd: int, rs1: int, rs2: int) -> int: return _mark("SLT", _enc_r(0x00, rs2, rs1, 0x2, rd, 0x33))
def SLTU(rd: int, rs1: int, rs2: int) -> int: return _mark("SLTU", _enc_r(0x00, rs2, rs1, 0x3, rd, 0x33))
def XOR(rd: int, rs1: int, rs2: int) -> int: return _mark("XOR", _enc_r(0x00, rs2, rs1, 0x4, rd, 0x33))
def SRL(rd: int, rs1: int, rs2: int) -> int: return _mark("SRL", _enc_r(0x00, rs2, rs1, 0x5, rd, 0x33))
def SRA(rd: int, rs1: int, rs2: int) -> int: return _mark("SRA", _enc_r(0x20, rs2, rs1, 0x5, rd, 0x33))
def OR(rd: int, rs1: int, rs2: int) -> int: return _mark("OR", _enc_r(0x00, rs2, rs1, 0x6, rd, 0x33))
def AND(rd: int, rs1: int, rs2: int) -> int: return _mark("AND", _enc_r(0x00, rs2, rs1, 0x7, rd, 0x33))

# RV64I I-type ALU
def ADDI(rd: int, rs1: int, imm: int, track: bool = True) -> int: return _mark("ADDI", _enc_i(imm, rs1, 0x0, rd, 0x13), track)
def SLTI(rd: int, rs1: int, imm: int) -> int: return _mark("SLTI", _enc_i(imm, rs1, 0x2, rd, 0x13))
def SLTIU(rd: int, rs1: int, imm: int) -> int: return _mark("SLTIU", _enc_i(imm, rs1, 0x3, rd, 0x13))
def XORI(rd: int, rs1: int, imm: int) -> int: return _mark("XORI", _enc_i(imm, rs1, 0x4, rd, 0x13))
def ORI(rd: int, rs1: int, imm: int) -> int: return _mark("ORI", _enc_i(imm, rs1, 0x6, rd, 0x13))
def ANDI(rd: int, rs1: int, imm: int) -> int: return _mark("ANDI", _enc_i(imm, rs1, 0x7, rd, 0x13))
def SLLI(rd: int, rs1: int, shamt: int) -> int: return _mark("SLLI", _enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13))
def SRLI(rd: int, rs1: int, shamt: int) -> int: return _mark("SRLI", _enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13))
def SRAI(rd: int, rs1: int, shamt: int) -> int: return _mark("SRAI", _enc_i((0x10 << 6) | (shamt & 0x3F), rs1, 0x5, rd, 0x13))

# RV64I W-type
def ADDW(rd: int, rs1: int, rs2: int) -> int: return _mark("ADDW", _enc_r(0x00, rs2, rs1, 0x0, rd, 0x3B))
def SUBW(rd: int, rs1: int, rs2: int) -> int: return _mark("SUBW", _enc_r(0x20, rs2, rs1, 0x0, rd, 0x3B))
def SLLW(rd: int, rs1: int, rs2: int) -> int: return _mark("SLLW", _enc_r(0x00, rs2, rs1, 0x1, rd, 0x3B))
def SRLW(rd: int, rs1: int, rs2: int) -> int: return _mark("SRLW", _enc_r(0x00, rs2, rs1, 0x5, rd, 0x3B))
def SRAW(rd: int, rs1: int, rs2: int) -> int: return _mark("SRAW", _enc_r(0x20, rs2, rs1, 0x5, rd, 0x3B))
def ADDIW(rd: int, rs1: int, imm: int) -> int: return _mark("ADDIW", _enc_i(imm, rs1, 0x0, rd, 0x1B))
def SLLIW(rd: int, rs1: int, shamt: int) -> int: return _mark("SLLIW", _enc_i(shamt & 0x1F, rs1, 0x1, rd, 0x1B))
def SRLIW(rd: int, rs1: int, shamt: int) -> int: return _mark("SRLIW", _enc_i(shamt & 0x1F, rs1, 0x5, rd, 0x1B))
def SRAIW(rd: int, rs1: int, shamt: int) -> int: return _mark("SRAIW", _enc_i((0x20 << 5) | (shamt & 0x1F), rs1, 0x5, rd, 0x1B))

# RV64I Upper
def LUI(rd: int, imm20: int, track: bool = True) -> int: return _mark("LUI", _enc_u(imm20, rd, 0x37), track)
def AUIPC(rd: int, imm20: int) -> int: return _mark("AUIPC", _enc_u(imm20, rd, 0x17))

# RV64I Loads
def LB(rd: int, rs1: int, imm: int) -> int: return _mark("LB", _enc_i(imm, rs1, 0x0, rd, 0x03))
def LH(rd: int, rs1: int, imm: int) -> int: return _mark("LH", _enc_i(imm, rs1, 0x1, rd, 0x03))
def LW(rd: int, rs1: int, imm: int) -> int: return _mark("LW", _enc_i(imm, rs1, 0x2, rd, 0x03))
def LD(rd: int, rs1: int, imm: int, track: bool = True) -> int: return _mark("LD", _enc_i(imm, rs1, 0x3, rd, 0x03), track)
def LBU(rd: int, rs1: int, imm: int) -> int: return _mark("LBU", _enc_i(imm, rs1, 0x4, rd, 0x03))
def LHU(rd: int, rs1: int, imm: int) -> int: return _mark("LHU", _enc_i(imm, rs1, 0x5, rd, 0x03))
def LWU(rd: int, rs1: int, imm: int) -> int: return _mark("LWU", _enc_i(imm, rs1, 0x6, rd, 0x03))

# RV64I Stores (rs1 = base, rs2 = value)
def SB(rs1: int, rs2: int, imm: int) -> int: return _mark("SB", _enc_s(imm, rs2, rs1, 0x0))
def SH(rs1: int, rs2: int, imm: int) -> int: return _mark("SH", _enc_s(imm, rs2, rs1, 0x1))
def SW(rs1: int, rs2: int, imm: int) -> int: return _mark("SW", _enc_s(imm, rs2, rs1, 0x2))
def SD(rs1: int, rs2: int, imm: int, track: bool = True) -> int: return _mark("SD", _enc_s(imm, rs2, rs1, 0x3), track)

# RV64I Branches
def BEQ(rs1: int, rs2: int, imm: int) -> int: return _mark("BEQ", _enc_b(imm, rs2, rs1, 0x0))
def BNE(rs1: int, rs2: int, imm: int) -> int: return _mark("BNE", _enc_b(imm, rs2, rs1, 0x1))
def BLT(rs1: int, rs2: int, imm: int) -> int: return _mark("BLT", _enc_b(imm, rs2, rs1, 0x4))
def BGE(rs1: int, rs2: int, imm: int) -> int: return _mark("BGE", _enc_b(imm, rs2, rs1, 0x5))
def BLTU(rs1: int, rs2: int, imm: int) -> int: return _mark("BLTU", _enc_b(imm, rs2, rs1, 0x6))
def BGEU(rs1: int, rs2: int, imm: int) -> int: return _mark("BGEU", _enc_b(imm, rs2, rs1, 0x7))

# RV64I Jumps
def JAL(rd: int, imm: int, track: bool = True) -> int: return _mark("JAL", _enc_j(imm, rd), track)
def JALR(rd: int, rs1: int, imm: int, track: bool = True) -> int: return _mark("JALR", _enc_i(imm, rs1, 0x0, rd, 0x67), track)

# RV64M Mul / Div
def MUL(rd: int, rs1: int, rs2: int) -> int: return _mark("MUL", _enc_r(0x01, rs2, rs1, 0x0, rd, 0x33))
def MULH(rd: int, rs1: int, rs2: int) -> int: return _mark("MULH", _enc_r(0x01, rs2, rs1, 0x1, rd, 0x33))
def MULHSU(rd: int, rs1: int, rs2: int) -> int: return _mark("MULHSU", _enc_r(0x01, rs2, rs1, 0x2, rd, 0x33))
def MULHU(rd: int, rs1: int, rs2: int) -> int: return _mark("MULHU", _enc_r(0x01, rs2, rs1, 0x3, rd, 0x33))
def DIV(rd: int, rs1: int, rs2: int) -> int: return _mark("DIV", _enc_r(0x01, rs2, rs1, 0x4, rd, 0x33))
def DIVU(rd: int, rs1: int, rs2: int) -> int: return _mark("DIVU", _enc_r(0x01, rs2, rs1, 0x5, rd, 0x33))
def REM(rd: int, rs1: int, rs2: int) -> int: return _mark("REM", _enc_r(0x01, rs2, rs1, 0x6, rd, 0x33))
def REMU(rd: int, rs1: int, rs2: int) -> int: return _mark("REMU", _enc_r(0x01, rs2, rs1, 0x7, rd, 0x33))
def MULW(rd: int, rs1: int, rs2: int) -> int: return _mark("MULW", _enc_r(0x01, rs2, rs1, 0x0, rd, 0x3B))
def DIVW(rd: int, rs1: int, rs2: int) -> int: return _mark("DIVW", _enc_r(0x01, rs2, rs1, 0x4, rd, 0x3B))
def DIVUW(rd: int, rs1: int, rs2: int) -> int: return _mark("DIVUW", _enc_r(0x01, rs2, rs1, 0x5, rd, 0x3B))
def REMW(rd: int, rs1: int, rs2: int) -> int: return _mark("REMW", _enc_r(0x01, rs2, rs1, 0x6, rd, 0x3B))
def REMUW(rd: int, rs1: int, rs2: int) -> int: return _mark("REMUW", _enc_r(0x01, rs2, rs1, 0x7, rd, 0x3B))

# Zbb (5)
def CLZ(rd: int, rs1: int) -> int: return _mark("CLZ", _enc_i(0x600, rs1, 0x1, rd, 0x13))
def CTZ(rd: int, rs1: int) -> int: return _mark("CTZ", _enc_i(0x601, rs1, 0x1, rd, 0x13))
def CPOP(rd: int, rs1: int) -> int: return _mark("CPOP", _enc_i(0x602, rs1, 0x1, rd, 0x13))
def MINU(rd: int, rs1: int, rs2: int) -> int: return _mark("MINU", _enc_r(0x05, rs2, rs1, 0x5, rd, 0x33))
def MAXU(rd: int, rs1: int, rs2: int) -> int: return _mark("MAXU", _enc_r(0x05, rs2, rs1, 0x7, rd, 0x33))

# RVV 1.0 integer subset (10)
def _enc_opv(funct6: int, vm: int, vs2: int, vs1: int, funct3: int, vd: int) -> int:
    return (
        ((funct6 & 0x3F) << 26)
        | ((vm & 0x1) << 25)
        | ((vs2 & 0x1F) << 20)
        | ((vs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((vd & 0x1F) << 7)
        | 0x57
    )


def _enc_vmem(vm: int, rs1: int, vreg: int, opcode: int) -> int:
    return (
        ((vm & 0x1) << 25)
        | ((rs1 & 0x1F) << 15)
        | (0x7 << 12)
        | ((vreg & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def VSETVLI(rd: int, rs1: int, vtypei: int = VTYPEI_E64_M1_TUMU, track: bool = True) -> int:
    w = ((vtypei & 0x7FF) << 20) | ((rs1 & 0x1F) << 15) | (0x7 << 12) | ((rd & 0x1F) << 7) | 0x57
    return _mark("VSETVLI", w, track)


def VLE64(vd: int, rs1: int, vm: int = 1, track: bool = True) -> int: return _mark("VLE64", _enc_vmem(vm, rs1, vd, 0x07), track)
def VSE64(vs3: int, rs1: int, vm: int = 1, track: bool = True) -> int: return _mark("VSE64", _enc_vmem(vm, rs1, vs3, 0x27), track)
def VADD_VV(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _mark("VADD_VV", _enc_opv(0x00, vm, vs2, vs1, 0x0, vd))
def VSUB_VV(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _mark("VSUB_VV", _enc_opv(0x02, vm, vs2, vs1, 0x0, vd))
def VMUL_VV(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _mark("VMUL_VV", _enc_opv(0x25, vm, vs2, vs1, 0x2, vd))
def VREDSUM_VS(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _mark("VREDSUM_VS", _enc_opv(0x00, vm, vs2, vs1, 0x2, vd))
def VMV_X_S(rd: int, vs2: int) -> int: return _mark("VMV_X_S", _enc_opv(0x10, 1, vs2, 0, 0x2, rd))
def VMV_V_X(vd: int, rs1: int) -> int: return _mark("VMV_V_X", _enc_opv(0x17, 1, 0, rs1, 0x4, vd))
def VMV_V_I(vd: int, simm5: int) -> int: return _mark("VMV_V_I", _enc_opv(0x17, 1, 0, simm5 & 0x1F, 0x3, vd))

# RV64A + FENCE + FENCE.TSO + Zkr (12)
def _enc_amo(funct5: int, aq: int, rl: int, rs2: int, rs1: int, rd: int) -> int:
    f7 = ((funct5 & 0x1F) << 2) | ((aq & 0x1) << 1) | (rl & 0x1)
    return _enc_r(f7, rs2, rs1, 0x3, rd, 0x2F)


def LR_D(rd: int, rs1: int, aq: int = 0, rl: int = 0) -> int: return _mark("LR_D", _enc_amo(0x02, aq, rl, 0, rs1, rd))
def SC_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("SC_D", _enc_amo(0x03, aq, rl, rs2, rs1, rd))
def AMOSWAP_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOSWAP_D", _enc_amo(0x01, aq, rl, rs2, rs1, rd))
def AMOADD_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOADD_D", _enc_amo(0x00, aq, rl, rs2, rs1, rd))
def AMOAND_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOAND_D", _enc_amo(0x0C, aq, rl, rs2, rs1, rd))
def AMOOR_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOOR_D", _enc_amo(0x08, aq, rl, rs2, rs1, rd))
def AMOXOR_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOXOR_D", _enc_amo(0x04, aq, rl, rs2, rs1, rd))
def AMOMINU_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOMINU_D", _enc_amo(0x18, aq, rl, rs2, rs1, rd))
def AMOMAXU_D(rd: int, rs1: int, rs2: int, aq: int = 0, rl: int = 0) -> int: return _mark("AMOMAXU_D", _enc_amo(0x1C, aq, rl, rs2, rs1, rd))
def FENCE(pred: int = 0xF, succ: int = 0xF) -> int: return _mark("FENCE", ((pred & 0xF) << 24) | ((succ & 0xF) << 20) | 0x0F)
def FENCE_TSO() -> int: return _mark("FENCE_TSO", 0x8330000F)
def SEED(rd: int) -> int: return _mark("SEED", _enc_i(0x015, 0, 0x1, rd, 0x73))

# Harness-only helper instructions (never tracked as part of Wrela's 89-instruction ISA)
def _FMV_D_X(fd: int, rs1: int) -> int: return _enc_r(0x79, 0, rs1, 0x0, fd, 0x53)
def _FMV_X_D(rd: int, fs1: int) -> int: return _enc_r(0x71, 0, fs1, 0x0, rd, 0x53)
def _CSRR(rd: int, csr: int) -> int: return _enc_i(csr, 0, 0x2, rd, 0x73)

ECALL = 0x00000073
RET = _enc_i(0, 1, 0x0, 0, 0x67)  # jalr x0, x1, 0


# ---------------------------------------------------------------------------
# Testcase representation
# ---------------------------------------------------------------------------

@dataclass
class TestCase:
    name: str
    words: List[int]
    init_regs: Dict[int, int] = field(default_factory=dict)
    in_words: List[int] = field(default_factory=list)
    ram_writes: List[Tuple[int, int]] = field(default_factory=list)
    entropy_words: List[int] = field(default_factory=list)
    seed_opst: List[str] = field(default_factory=list)
    out_count: int = 8
    max_steps: int = 10000
    append_ret: bool = True
    expected_cost: Optional[Tuple[int, int, int, int]] = None
    # For Zkr `SEED` tests: list of destination registers holding QEMU `seed` outputs
    # in execution order. QEMU's full 64-bit value (including bit 32 when QEMU sign-extends
    # bit 31) is fed directly into Lean's `entropy_words` and compared bit-for-bit across
    # ALL 64 bits (zero upper-32 masking!).
    seed_regs: List[int] = field(default_factory=list)


@dataclass
class NegativeFaultTest:
    name: str
    words: List[int]
    init_regs: Dict[int, int] = field(default_factory=dict)
    in_words: List[int] = field(default_factory=list)
    expected_steps: int = 0
    expected_pc: Optional[int] = None
    expected_regs: Dict[int, int] = field(default_factory=dict)
    # True when qemu-riscv64 is architecturally required to trap (SIGILL/SIGSEGV/SIGBUS)
    # on the fault instruction itself (never reaching a trailing RET -> HALT_ADDR).
    qemu_must_trap: bool = False


@dataclass
class QemuResult:
    regs: List[int]              # x0..x31 (all 32 GPRs INCLUDING x1!)
    vl: int
    vtype: int                   # low 11 bits of vtype CSR
    vill: bool                   # bit 63 of vtype CSR
    vregs: List[List[int]]       # 32 x [lane0, lane1]
    out: List[int]               # OUT_BASE[0..out_count)


ALL_52_RD_MNEMONICS = ALL_62_MNEMONICS - {
    "SB", "SH", "SW", "SD",
    "BEQ", "BNE", "BLT", "BGE", "BLTU", "BGEU",
}
ALL_69_RD_MNEMONICS = ALL_52_RD_MNEMONICS | ALL_ZBB_MNEMONICS | {
    "VSETVLI", "VMV_X_S",
    "LR_D", "SC_D",
    "AMOSWAP_D", "AMOADD_D", "AMOAND_D", "AMOOR_D", "AMOXOR_D", "AMOMINU_D", "AMOMAXU_D",
    "SEED",
}
assert len(ALL_69_RD_MNEMONICS) == 69


# ---------------------------------------------------------------------------
# Static ELF64 generator + qemu-riscv64 executor
# ---------------------------------------------------------------------------

def build_elf64(tc: TestCase) -> bytes:
    """Build a static RV64IM ELF64 executable matching the exact Wrela flat-memory ABI."""
    words = list(tc.words)
    if tc.append_ret:
        words.append(RET)
    assert len(words) <= 1020, f"program too large: {len(words)} words"

    # Segment 0: Wrela RAM [0x40000000, 0x40010000)
    ram = bytearray(0x10000)
    for idx, val in enumerate(tc.in_words):
        off = idx * 8
        struct.pack_into("<Q", ram, off, val & MASK64)
    for addr, val in tc.ram_writes:
        assert RAM_BASE <= addr and addr + 8 <= RAM_END
        struct.pack_into("<Q", ram, addr - RAM_BASE, val & MASK64)

    # Segment 1: Harness data page [0x50000000, 0x50001000)
    harness = bytearray(0x1000)
    regs_arr = [0] * 32
    regs_arr[1] = HALT_ADDR
    regs_arr[2] = INIT_SP
    for r, v in tc.init_regs.items():
        if 1 <= r <= 31:
            regs_arr[r] = v & MASK64
    for i in range(32):
        struct.pack_into("<Q", harness, i * 8, regs_arr[i])

    # Segment 2: Code + Trampolines [0x80000000, 0x80002000)
    code = bytearray(0x2000)
    for idx, w in enumerate(words):
        struct.pack_into("<I", code, idx * 4, w & 0xFFFFFFFF)

    # Halt & dump trampoline at HALT_ADDR = 0x80001000 (offset 0x1000 in code seg)
    # Preserves ALL 32 GPRs (saving x1 into f0 via FMV.D.X before using x1 as base pointer!),
    # reads `vl` (0xc20) and `vtype` (0xc21), dumps all 32 vector registers v0..v31 (512B),
    # and writes the contiguous 784B state block + OUT_BASE[0..out_count) to stdout.
    # Layout inside HARNESS_BASE (0x50000000):
    #   +0x000..0x0ff: initial GPR image (loaded by entry shim)
    #   +0x100..0x1ff: dumped GPRs x0..x31 (256 bytes)
    #   +0x200..0x20f: dumped vl (u64), vtype_raw (u64) (16 bytes)
    #   +0x210..0x40f: dumped v0..v31 (32 * 16 = 512 bytes)
    tramp: List[int] = [
        _FMV_D_X(0, 1),                            # f0 := original x1 (zero GPR/vreg/RAM clobber!)
        LUI(1, HARNESS_BASE >> 12, track=False),   # x1 := 0x50000000
        SD(1, 0, 0x100, track=False),              # out_regs[0] = 0
    ]
    for r in range(2, 32):
        tramp.append(SD(1, r, 0x100 + 8 * r, track=False))
    tramp.extend([
        _FMV_X_D(5, 0),                            # x5 := saved original x1
        SD(1, 5, 0x108, track=False),              # out_regs[1] = original x1!
        _CSRR(5, 0xC20),                           # x5 := vl
        SD(1, 5, 0x200, track=False),
        _CSRR(5, 0xC21),                           # x5 := vtype (bit 63 = vill)
        SD(1, 5, 0x208, track=False),
        # Configure e64,m1 with vl=2 to dump all 32 vector registers v0..v31 verbatim
        VSETVLI(5, 0, VTYPEI_E64_M1_TUMU, track=False),
        ADDI(6, 1, 0x210, track=False),
    ])
    for v in range(32):
        tramp.append(VSE64(v, 6, 1, track=False))
        tramp.append(ADDI(6, 6, 16, track=False))
    # write(1, 0x50000100, 784) -> regs(256) + vl/vtype(16) + v0..v31(512)
    tramp.extend([
        ADDI(10, 0, 1, track=False),
        ADDI(11, 1, 0x100, track=False),
        ADDI(12, 0, 784, track=False),
        ADDI(17, 0, 64, track=False),
        ECALL,
    ])
    # write(1, OUT_BASE, out_count * 8)
    out_bytes = tc.out_count * 8
    if out_bytes > 0:
        assert out_bytes <= 2040, "out_count too large for single addi"
        tramp.extend([
            ADDI(10, 0, 1, track=False),
            LUI(11, OUT_BASE >> 12, track=False),
            ADDI(12, 0, out_bytes, track=False),
            ADDI(17, 0, 64, track=False),
            ECALL,
        ])
    # exit_group(0)
    tramp.extend([
        ADDI(10, 0, 0, track=False),
        ADDI(17, 0, 94, track=False),
        ECALL,
    ])
    assert len(tramp) * 4 <= 0x800, f"halt trampoline too large: {len(tramp) * 4} bytes"
    for idx, w in enumerate(tramp):
        struct.pack_into("<I", code, 0x1000 + idx * 4, w & 0xFFFFFFFF)

    # Entry shim at ENTRY_ADDR = 0x80001800 (offset 0x1800 in code seg)
    # Initializes RVV state to `vill = true, vl = 0, vtype = 0` (matching Lean `MachineState`
    # defaults!), loads ALL initial registers x1..x31 from HARNESS_BASE, then jumps to CODE_BASE.
    entry: List[int] = [
        VSETVLI(0, 0, 0x118, track=False),
        LUI(31, HARNESS_BASE >> 12, track=False),
    ]
    for r in range(1, 31):
        entry.append(LD(r, 31, 8 * r, track=False))
    entry.append(LD(31, 31, 8 * 31, track=False))
    cur_pc = ENTRY_ADDR + len(entry) * 4
    entry.append(JAL(0, CODE_BASE - cur_pc, track=False))
    for idx, w in enumerate(entry):
        struct.pack_into("<I", code, 0x1800 + idx * 4, w & 0xFFFFFFFF)

    # ELF64 header + 3 PT_LOAD program headers
    e_ident = b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident,
        2,           # ET_EXEC
        243,         # EM_RISCV
        1,           # EV_CURRENT
        ENTRY_ADDR,  # e_entry
        64,          # e_phoff
        0,           # e_shoff
        0,           # e_flags
        64,          # e_ehsize
        56,          # e_phentsize
        3,           # e_phnum
        0,           # e_shentsize
        0,           # e_shnum
        0,           # e_shstrndx
    )

    def phdr(p_flags: int, p_offset: int, p_vaddr: int, p_size: int) -> bytes:
        return struct.pack(
            "<IIQQQQQQ",
            1,         # PT_LOAD
            p_flags,
            p_offset,
            p_vaddr,
            p_vaddr,
            p_size,
            p_size,
            0x1000,
        )

    phdrs = (
        phdr(6, 0x1000, RAM_BASE, len(ram))
        + phdr(6, 0x11000, HARNESS_BASE, len(harness))
        + phdr(5, 0x12000, CODE_BASE, len(code))
    )
    header_page = ehdr + phdrs
    header_page += b"\x00" * (0x1000 - len(header_page))
    return header_page + bytes(ram) + bytes(harness) + bytes(code)


def run_qemu(tc: TestCase, tmpdir: Path) -> QemuResult:
    elf_bytes = build_elf64(tc)
    elf_path = tmpdir / "prog.elf"
    elf_path.write_bytes(elf_bytes)
    os.chmod(elf_path, 0o755)
    proc = subprocess.run(
        ["qemu-riscv64", "-cpu", QEMU_CPU_FLAGS, str(elf_path)],
        capture_output=True,
        timeout=10,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"qemu-riscv64 failed on '{tc.name}' (rc={proc.returncode}): {proc.stderr.decode(errors='replace')}"
        )
    expected_len = 784 + tc.out_count * 8
    if len(proc.stdout) != expected_len:
        raise RuntimeError(
            f"qemu-riscv64 short/long dump on '{tc.name}': got {len(proc.stdout)} bytes, expected {expected_len}"
        )
    regs = list(struct.unpack("<32Q", proc.stdout[0:256]))
    vl, vtype_raw = struct.unpack("<2Q", proc.stdout[256:272])
    vregs_flat = struct.unpack("<64Q", proc.stdout[272:784])
    vregs = [[vregs_flat[2 * v], vregs_flat[2 * v + 1]] for v in range(32)]
    out = list(struct.unpack(f"<{tc.out_count}Q", proc.stdout[784:])) if tc.out_count else []
    vill = bool((vtype_raw >> 63) & 1)
    vtype = vtype_raw & 0x7FF
    return QemuResult(regs=regs, vl=vl, vtype=vtype, vill=vill, vregs=vregs, out=out)


def run_lean(tc: TestCase, runner_bin: Path) -> dict:
    words = list(tc.words)
    if tc.append_ret:
        words.append(RET)
    lines = [
        "words " + " ".join(f"0x{w & 0xFFFFFFFF:08x}" for w in words),
        f"reg 1 0x{HALT_ADDR:016x}",
        f"reg 2 0x{INIT_SP:016x}",
    ]
    for r, v in sorted(tc.init_regs.items()):
        lines.append(f"reg {r} 0x{v & MASK64:016x}")
    if tc.in_words:
        lines.append("in_words " + " ".join(f"0x{v & MASK64:016x}" for v in tc.in_words))
    for addr, val in tc.ram_writes:
        lines.append(f"ram 0x{addr & MASK64:016x} 0x{val & MASK64:016x}")
    if tc.entropy_words:
        lines.append("entropy_words " + " ".join(f"0x{v & MASK64:016x}" for v in tc.entropy_words))
    if tc.seed_opst:
        lines.append("seed_opst " + " ".join(tc.seed_opst))
    lines.append(f"out_count {tc.out_count}")
    lines.append(f"max_steps {tc.max_steps}")
    payload = "\n".join(lines) + "\n"

    proc = subprocess.run(
        [str(runner_bin)],
        input=payload,
        text=True,
        capture_output=True,
        timeout=10,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"rv64_diff_runner failed on '{tc.name}' (rc={proc.returncode}): {proc.stderr}"
        )
    return json.loads(proc.stdout)


def compare_testcase(tc: TestCase, runner_bin: Path, tmpdir: Path) -> List[str]:
    errors: List[str] = []
    qres = run_qemu(tc, tmpdir)

    # For Zkr `SEED` tests, inspect QEMU's observed 64-bit seed outputs (validating OPST=ES16
    # in bits [31:30], zero reserved bits [29:16], and valid upper 32 bits in {0, 0xffffffff})
    # and feed QEMU's FULL 64-bit value directly into Lean's `entropy_words` so Lean and QEMU
    # match bit-for-bit across ALL 64 bits with ZERO upper-32 masking!
    lean_tc = tc
    if tc.seed_regs:
        tape: List[int] = []
        for r in tc.seed_regs:
            qval = qres.regs[r]
            if (qval & 0xFFFF0000) != 0x80000000:
                errors.append(
                    f"SEED QEMU x{r}=0x{qval:016x} did not report OPST=ES16 with zero reserved bits [29:16]"
                )
            if (qval >> 32) not in (0x00000000, 0xFFFFFFFF):
                errors.append(
                    f"SEED QEMU x{r}=0x{qval:016x} had invalid upper 32 bits (expected 0x0 or 0xffffffff)"
                )
            tape.append(qval)
        lean_tc = TestCase(
            name=tc.name,
            words=tc.words,
            init_regs=tc.init_regs,
            in_words=tc.in_words,
            ram_writes=tc.ram_writes,
            entropy_words=tape,
            out_count=tc.out_count,
            max_steps=tc.max_steps,
            append_ret=tc.append_ret,
            expected_cost=tc.expected_cost,
            seed_regs=tc.seed_regs,
        )

    lean_res = run_lean(lean_tc, runner_bin)
    if lean_res["status"] != "halted":
        errors.append(
            f"Lean status={lean_res['status']} pc={lean_res['pc']} steps={lean_res['steps']} (expected halted)"
        )
        return errors
    expected_pc = f"0x{HALT_ADDR:016x}"
    if lean_res["pc"] != expected_pc:
        errors.append(
            f"Lean pc={lean_res['pc']} != HALT_ADDR ({expected_pc})"
        )
    cost = lean_res["cost"]
    axis_sum = cost["alu"] + cost["mem"] + cost["branch"] + cost["mulDiv"]
    if axis_sum != cost["total"]:
        errors.append(
            f"Lean cost axis sum={axis_sum} != cost.total={cost['total']}"
        )
    if cost["total"] != lean_res["steps"]:
        errors.append(
            f"Lean cost.total={cost['total']} != steps={lean_res['steps']}"
        )
    if tc.expected_cost is not None:
        actual_cost = (cost["alu"], cost["mem"], cost["branch"], cost["mulDiv"])
        if actual_cost != tc.expected_cost:
            errors.append(
                f"Lean per-axis CostVec={actual_cost} != expected={tc.expected_cost}"
            )
    lean_regs = [int(h, 16) for h in lean_res["regs"]]
    lean_out = [int(h, 16) for h in lean_res["out"]]
    lean_vregs = [[int(h, 16) for h in pair] for pair in lean_res["vregs"]]

    # Compare ALL 32 GPRs (x0..x31 INCLUDING x1!) bit-for-bit across all 64 bits
    for r in range(32):
        if lean_regs[r] != qres.regs[r]:
            errors.append(
                f"x{r} mismatch: lean=0x{lean_regs[r]:016x} qemu=0x{qres.regs[r]:016x}"
            )
    # Compare RVV CSRs: vl, vtype, vill
    if lean_res["vl"] != qres.vl:
        errors.append(f"vl mismatch: lean={lean_res['vl']} qemu={qres.vl}")
    if lean_res["vill"] != qres.vill:
        errors.append(f"vill mismatch: lean={lean_res['vill']} qemu={qres.vill}")
    if lean_res["vtype"] != qres.vtype:
        errors.append(f"vtype mismatch: lean=0x{lean_res['vtype']:03x} qemu=0x{qres.vtype:03x}")
    # Compare ALL 32 vector registers v0..v31 (both 64-bit lanes)
    for v in range(32):
        if lean_vregs[v] != qres.vregs[v]:
            errors.append(
                f"v{v} mismatch: lean={[f'0x{x:016x}' for x in lean_vregs[v]]} "
                f"qemu={[f'0x{x:016x}' for x in qres.vregs[v]]}"
            )
    for i in range(tc.out_count):
        if lean_out[i] != qres.out[i]:
            errors.append(
                f"out[{i}] mismatch: lean=0x{lean_out[i]:016x} qemu=0x{qres.out[i]:016x}"
            )
    return errors


def check_negative_fault(tc: NegativeFaultTest, runner_bin: Path, tmpdir: Optional[Path] = None) -> List[str]:
    errors: List[str] = []
    probe = TestCase(
        name=tc.name,
        words=tc.words,
        init_regs=tc.init_regs,
        in_words=tc.in_words,
        out_count=0,
        max_steps=100,
        append_ret=False,
    )
    lean_res = run_lean(probe, runner_bin)
    if lean_res["status"] != "fault":
        errors.append(
            f"expected status='fault', got status={lean_res['status']!r} pc={lean_res['pc']} steps={lean_res['steps']}"
        )
    expected_halt_pc = f"0x{HALT_ADDR:016x}"
    if lean_res["pc"] == expected_halt_pc:
        errors.append(f"fault test unexpectedly reached HALT_ADDR ({expected_halt_pc})")
    if lean_res["steps"] != tc.expected_steps:
        errors.append(
            f"expected fault after {tc.expected_steps} steps, got steps={lean_res['steps']}"
        )
    if lean_res["cost"]["total"] != tc.expected_steps:
        errors.append(
            f"expected cost.total={tc.expected_steps}, got {lean_res['cost']['total']}"
        )
    if tc.expected_pc is not None:
        expected_pc_hex = f"0x{tc.expected_pc:016x}"
        if lean_res["pc"] != expected_pc_hex:
            errors.append(
                f"expected pc={expected_pc_hex}, got pc={lean_res['pc']}"
            )
    if tc.expected_regs:
        lean_regs = [int(h, 16) for h in lean_res["regs"]]
        for r, expected_val in sorted(tc.expected_regs.items()):
            want = expected_val & MASK64
            if lean_regs[r] != want:
                errors.append(
                    f"expected x{r}=0x{want:016x}, got x{r}=0x{lean_regs[r]:016x}"
                )
    if tc.qemu_must_trap and tmpdir is not None:
        # Append RET so if QEMU failed to trap on the fault instruction it would cleanly
        # reach HALT_ADDR and exit 0 (catching any silent non-trap!).
        qemu_probe = TestCase(
            name=tc.name,
            words=tc.words,
            init_regs=tc.init_regs,
            in_words=tc.in_words,
            out_count=0,
            append_ret=True,
        )
        elf_bytes = build_elf64(qemu_probe)
        elf_path = tmpdir / "fault_probe.elf"
        elf_path.write_bytes(elf_bytes)
        os.chmod(elf_path, 0o755)
        proc = subprocess.run(
            ["qemu-riscv64", "-cpu", QEMU_CPU_FLAGS, str(elf_path)],
            capture_output=True,
            timeout=10,
            check=False,
        )
        if proc.returncode == 0:
            errors.append(
                f"QEMU unexpectedly exited 0 instead of trapping on architecturally illegal fault '{tc.name}'!"
            )
    return errors


# ---------------------------------------------------------------------------
# Directed edge-case test suite (all 62 RV64IM instructions)
# ---------------------------------------------------------------------------

def build_directed_tests() -> List[TestCase]:
    tests: List[TestCase] = []

    # 1. RV64I R-type ALU edge cases
    r_pairs = [
        ("zero_one", 0, 1),
        ("neg1_neg1", NEG1, NEG1),
        ("min_max", INT64_MIN, INT64_MAX),
        ("max_min", INT64_MAX, INT64_MIN),
        ("mixed_shift64", 0xFEDCBA9876543210, 64),
        ("mixed_shift65", 0xFEDCBA9876543210, 65),
        ("mixed_shift63", 0x8000000000000001, 63),
        ("pos_shift31", 0x7123456789ABCDEF, 31),
        ("neg_shift_mask", 0x80000000000000F0, 0xFFFFFFFFFFFFFFFF),
    ]
    for label, a, b in r_pairs:
        tests.append(TestCase(
            name=f"directed_rtype_{label}",
            init_regs={5: a, 6: b},
            words=[
                ADD(10, 5, 6),
                SUB(11, 5, 6),
                SLL(12, 5, 6),
                SLT(13, 5, 6),
                SLTU(14, 5, 6),
                XOR(15, 5, 6),
                SRL(16, 5, 6),
                SRA(17, 5, 6),
                OR(18, 5, 6),
                AND(19, 5, 6),
            ],
            out_count=0,
            expected_cost=(10, 0, 1, 0),
        ))

    # 2. RV64I I-type ALU edge cases (signed/unsigned immediates & 6-bit shifts)
    for label, a in [
        ("zero", 0),
        ("neg1", NEG1),
        ("int64_min", INT64_MIN),
        ("int64_max", INT64_MAX),
        ("pattern", 0x87654321FEDCBA98),
    ]:
        tests.append(TestCase(
            name=f"directed_itype_imm_{label}",
            init_regs={5: a},
            words=[
                ADDI(10, 5, 2047),
                ADDI(11, 5, -2048),
                ADDI(12, 5, -1),
                SLTI(13, 5, 0),
                SLTI(14, 5, -1),
                SLTI(15, 5, 2047),
                SLTIU(16, 5, 1),     # seqz idiom
                SLTIU(17, 5, -1),    # unsigned < 0xffffffffffffffff
                SLTIU(18, 5, -2048),
                XORI(19, 5, -1),     # bitwise not
                XORI(20, 5, 0x555),
                ORI(21, 5, -2048),
                ORI(22, 5, 0x2AA),
                ANDI(23, 5, -16),
                ANDI(24, 5, 0x7FF),
            ],
            out_count=0,
            expected_cost=(15, 0, 1, 0),
        ))

    for shamt in [0, 1, 7, 31, 32, 62, 63]:
        tests.append(TestCase(
            name=f"directed_itype_shift6_{shamt}",
            init_regs={5: 0x8123456789ABCDEF, 6: 0x7123456789ABCDEF},
            words=[
                SLLI(10, 5, shamt),
                SRLI(11, 5, shamt),
                SRAI(12, 5, shamt),
                SLLI(13, 6, shamt),
                SRLI(14, 6, shamt),
                SRAI(15, 6, shamt),
            ],
            out_count=0,
            expected_cost=(6, 0, 1, 0),
        ))

    # 3. RV64I W-type (32-bit sign-extension, 5-bit shift mask, upper-32 garbage)
    w_cases = [
        ("wrap_neg", 0xDEADBEEF7FFFFFFF, 0xCAFEBABE00000001),
        ("wrap_pos", 0x1234567880000000, 0xABCDEF0180000000),
        ("shift32_wrap0", 0x0000000080000000, 32),  # 5-bit mask -> shift by 0, sign-extend bit 31!
        ("shift33_wrap1", 0xDEADBEEF80000001, 33),  # 5-bit mask -> shift by 1
        ("shift63_wrap31", 0x1111111180000001, 63), # 5-bit mask -> shift by 31
        ("pos32_garbage_hi", 0xFFFFFFFF76543210, 0xFFFFFFFF00000005),
    ]
    for label, a, b in w_cases:
        tests.append(TestCase(
            name=f"directed_wtype_{label}",
            init_regs={5: a, 6: b},
            words=[
                ADDW(10, 5, 6),
                SUBW(11, 5, 6),
                SLLW(12, 5, 6),
                SRLW(13, 5, 6),
                SRAW(14, 5, 6),
                ADDIW(15, 5, 1),
                ADDIW(16, 5, -1),
                ADDIW(17, 5, -2048),
            ],
            out_count=0,
            expected_cost=(8, 0, 1, 0),
        ))

    for shamt in [0, 1, 15, 31]:
        tests.append(TestCase(
            name=f"directed_wtype_shift5_{shamt}",
            init_regs={5: 0x0000000080000001, 6: 0xFFFFFFFF7FFFFFFE},
            words=[
                SLLIW(10, 5, shamt),
                SRLIW(11, 5, shamt),
                SRAIW(12, 5, shamt),
                SLLIW(13, 6, shamt),
                SRLIW(14, 6, shamt),
                SRAIW(15, 6, shamt),
            ],
            out_count=0,
            expected_cost=(6, 0, 1, 0),
        ))

    # 4. RV64I Upper immediates (LUI bit-31 sign extension, AUIPC PC-relative)
    tests.append(TestCase(
        name="directed_lui_auipc",
        words=[
            LUI(10, 0x00000),
            LUI(11, 0x12345),
            LUI(12, 0x7FFFF),
            LUI(13, 0x80000),  # must sign-extend to 0xffffffff80000000!
            LUI(14, 0xFFFFF),  # must sign-extend to 0xfffffffffffff000!
            AUIPC(15, 0x00000),
            AUIPC(16, 0x00001),
            AUIPC(17, 0x7FFFF),
            AUIPC(18, 0x80000),
            AUIPC(19, 0xFFFFF),
        ],
        out_count=0,
        expected_cost=(10, 0, 1, 0),
    ))

    # 5. RV64I Loads & Stores (little-endian layout, sign vs zero extension, partial overwrites)
    tests.append(TestCase(
        name="directed_loads_all_widths",
        in_words=[0x89ABCDEF01234567, 0x7F8000FF80017FFF],
        init_regs={5: IN_BASE, 6: IN_BASE + 8},
        words=[
            # Read bytes from 0x89abcdef01234567 (LE bytes: 67, 45, 23, 01, ef, cd, ab, 89)
            LB(10, 5, 0),    # +0x67
            LBU(11, 5, 0),   # +0x67
            LB(12, 5, 4),    # -0x11 (0xffffffffffffffef)
            LBU(13, 5, 4),   # +0xef
            LB(14, 5, 7),    # 0xffffffffffffff89
            LBU(15, 5, 7),   # 0x89
            # Halfwords (LE: 4567, 0123, cdef, 89ab)
            LH(16, 5, 0),    # +0x4567
            LHU(17, 5, 0),   # +0x4567
            LH(18, 5, 4),    # 0xffffffffffffcdef
            LHU(19, 5, 4),   # +0xcdef
            LH(20, 5, 6),    # 0xffffffffffff89ab
            LHU(21, 5, 6),   # +0x89ab
            # Words (LE: 01234567, 89abcdef)
            LW(22, 5, 0),    # +0x01234567
            LWU(23, 5, 0),   # +0x01234567
            LW(24, 5, 4),    # 0xffffffff89abcdef
            LWU(25, 5, 4),   # 0x0000000089abcdef
            # Doubleword + negative offset load from x6
            LD(26, 5, 0),
            LD(27, 6, -8),
            LB(28, 6, -1),   # byte 7 of first dword = 0x89 (sign-extended)
            LHU(29, 6, 0),   # 0x7fff
            LH(30, 6, 2),    # 0xffffffffffff8001
            LW(31, 6, 4),    # +0x7f8000ff
        ],
        out_count=0,
        expected_cost=(0, 22, 1, 0),
    ))

    tests.append(TestCase(
        name="directed_stores_little_endian",
        init_regs={
            5: OUT_BASE,
            6: 0x0123456789ABCDEF,
            7: 0x1122334455667788,
            8: 0xAABBCCDDEEFF9900,
            9: OUT_BASE + 24,
        },
        words=[
            SD(5, 6, 0),       # out[0] = 0x0123456789abcdef
            SD(5, 7, 8),       # out[1] = 0x1122334455667788
            SB(5, 8, 9),       # overwrite byte 1 of out[1] with 0x00
            SB(5, 6, 15),      # overwrite byte 7 of out[1] with 0xef
            SH(5, 6, 10),      # overwrite bytes 2..3 of out[1] with 0xcdef
            SW(5, 8, 12),      # overwrite bytes 4..7 of out[1] with 0xeeff9900
            SD(9, 8, -8),      # negative offset -> out[2] = 0xaabbccddeeff9900
            SW(9, 6, 0),       # out[3] low word = 0x89abcdef
            SH(9, 7, 4),       # out[3] bytes 4..5 = 0x7788
            SB(9, 8, 7),       # out[3] byte 7 = 0x00
            # Read back via LD/LWU/LHU/LBU to also verify reg values
            LD(10, 5, 0),
            LD(11, 5, 8),
            LD(12, 5, 16),
            LD(13, 5, 24),
        ],
        out_count=4,
        expected_cost=(0, 14, 1, 0),
    ))

    # 5b. S-type & all 7 loads with large negative (-2048, -1025) and large positive (+2047) offsets
    # Bases stay cleanly inside RAM [0x40000000, 0x40010000):
    #   x5 = OUT_BASE + 2048        -> -2048 hits OUT_BASE (8B aligned), -1025 hits OUT_BASE+1023
    #   x6 = OUT_BASE + 2048 - 2047 -> +2047 hits OUT_BASE + 2048 (8B aligned!)
    #   x7 = OUT_BASE + 2048 + 1025 -> -1025 hits OUT_BASE + 2048 (8B aligned!)
    #   x8 = OUT_BASE + 2048 + 8    -> -2048 hits OUT_BASE + 8 (out[1], 8B aligned)
    tests.append(TestCase(
        name="directed_stype_and_loads_large_offsets",
        init_regs={
            5: OUT_BASE + 2048,
            6: OUT_BASE + 2048 - 2047,
            7: OUT_BASE + 2048 + 1025,
            8: OUT_BASE + 2048 + 8,
            9: OUT_BASE,
            28: 0x89ABCDEF01234567,
            29: 0xF1E2D3C4B5A69788,
            30: 0x77665544332291EE,
        },
        words=[
            # All 4 stores + all 7 loads at offset -2048 (base x5 -> OUT_BASE)
            SD(5, 28, -2048),
            SW(5, 29, -2048),
            SH(5, 30, -2048),
            SB(5, 29, -2048),
            LD(10, 5, -2048),
            LW(11, 5, -2048),
            LWU(12, 5, -2048),
            LH(13, 5, -2048),
            LHU(14, 5, -2048),
            LB(15, 5, -2048),
            LBU(16, 5, -2048),
            # All 4 stores + all 7 loads at offset +2047 (base x6 -> OUT_BASE + 2048)
            SD(6, 29, 2047),
            SW(6, 30, 2047),
            SH(6, 28, 2047),
            SB(6, 30, 2047),
            LD(17, 6, 2047),
            LW(18, 6, 2047),
            LWU(19, 6, 2047),
            LH(20, 6, 2047),
            LHU(21, 6, 2047),
            LB(22, 6, 2047),
            LBU(23, 6, 2047),
            # Byte store/loads at offset -1025 directly off OUT_BASE + 2048
            SB(5, 30, -1025),
            LB(24, 5, -1025),
            LBU(25, 5, -1025),
            # All 4 stores + all 7 loads at offset -1025 (base x7 -> OUT_BASE + 2048)
            SD(7, 28, -1025),
            SW(7, 29, -1025),
            SH(7, 30, -1025),
            SB(7, 28, -1025),
            LD(26, 7, -1025),
            LW(27, 7, -1025),
            LWU(31, 7, -1025),
            SD(8, 26, -2048),  # out[1] = LD(-1025)
            LH(26, 7, -1025),
            SD(9, 26, 16),     # out[2] = LH(-1025)
            LHU(26, 7, -1025),
            SD(9, 26, 24),     # out[3] = LHU(-1025)
            LB(26, 7, -1025),
            SD(9, 26, 32),     # out[4] = LB(-1025)
            LBU(26, 7, -1025),
            SD(9, 26, 40),     # out[5] = LBU(-1025)
        ],
        out_count=6,
        expected_cost=(0, 41, 1, 0),
    ))

    # 5c. S-type & all 7 loads with alternating-bit +680 (0x2a8) and -1368 (0xaa8) offsets
    tests.append(TestCase(
        name="directed_stype_and_loads_alternating_offsets",
        init_regs={
            5: OUT_BASE,
            6: OUT_BASE + 1368,
            7: OUT_BASE + 1368 + 8,
            28: 0x89ABCDEF01234567,
            29: 0xF1E2D3C4B5A69788,
            30: 0x77665544332291EE,
        },
        words=[
            # All 4 stores + all 7 loads at offset +680 (base x5 -> OUT_BASE + 680)
            SD(5, 28, 680),
            SW(5, 29, 680),
            SH(5, 30, 680),
            SB(5, 29, 680),
            LD(10, 5, 680),
            LW(11, 5, 680),
            LWU(12, 5, 680),
            LH(13, 5, 680),
            LHU(14, 5, 680),
            LB(15, 5, 680),
            LBU(16, 5, 680),
            # All 4 stores + all 7 loads at offset -1368 (base x6 -> OUT_BASE)
            SD(6, 29, -1368),
            SW(6, 30, -1368),
            SH(6, 28, -1368),
            SB(6, 30, -1368),
            LD(17, 6, -1368),
            LW(18, 6, -1368),
            LWU(19, 6, -1368),
            LH(20, 6, -1368),
            LHU(21, 6, -1368),
            LB(22, 6, -1368),
            LBU(23, 6, -1368),
            # Save LD(+680) result to out[1] via -1368
            SD(7, 10, -1368),
        ],
        out_count=2,
        expected_cost=(0, 23, 1, 0),
    ))

    # 6. RV64I Branches (all 6 branches, taken AND not-taken, signed/unsigned edges + backward loop)
    branch_edges = [
        ("eq_zero", 0, 0),
        ("zero_neg1", 0, NEG1),
        ("neg1_zero", NEG1, 0),
        ("min_max", INT64_MIN, INT64_MAX),
        ("max_min", INT64_MAX, INT64_MIN),
        ("min_min", INT64_MIN, INT64_MIN),
        ("one_two", 1, 2),
        ("two_one", 2, 1),
    ]
    for label, a, b in branch_edges:
        # For each branch, if taken skip +8 (jump over addi 0), else execute addi 0 and jump +8 over addi 1
        # Simpler: set reg=1, branch +8 if taken to skip setting reg=0!
        words: List[int] = []
        branch_ops = [
            (10, BEQ),
            (11, BNE),
            (12, BLT),
            (13, BGE),
            (14, BLTU),
            (15, BGEU),
        ]
        for rd, br in branch_ops:
            words.extend([
                ADDI(rd, 0, 1),
                br(5, 6, 8),       # if taken, skip next instruction
                ADDI(rd, 0, 0),    # executed only if NOT taken
            ])
        tests.append(TestCase(
            name=f"directed_branches_{label}",
            init_regs={5: a, 6: b},
            words=words,
            out_count=0,
        ))

    # Backward branch loop + large forward branch offset (exercises B-type bit scrambling)
    tests.append(TestCase(
        name="directed_branch_backward_loop",
        init_regs={5: 10, 6: 0, 7: 0},
        words=[
            # loop at idx 0: x6 += x5; x5 -= 1; bne x5, x0, -8
            ADD(6, 6, 5),      # 0x00
            ADDI(5, 5, -1),    # 0x04
            BNE(5, 0, -8),     # 0x08 -> back to 0x00 (negative offset!)
            # forward skip across 12 instructions (+52 bytes)
            BEQ(0, 0, 52),     # 0x0c -> jumps to idx 16 (0x40)
            *[ADDI(7, 7, 1) for _ in range(12)],
            ADDI(10, 6, 100),  # idx 16 (0x40): should be 55 + 100 = 155, x7 stays 0
        ],
        out_count=0,
        expected_cost=(21, 0, 12, 0),
    ))

    # 6b. B-type upper-bit scrambling (+2048, -1028, +1364, -2052, +1024, +220)
    # Exercises all four (imm[12], imm[11]) pairs and independent imm[10:7] patterns.
    b_upper_words = [ADDI(28, 28, 1) for _ in range(600)]
    b_upper_words[0] = BEQ(5, 6, 2048)       # +512 -> 512 (imm[12]=0, imm[11]=1)
    b_upper_words[512] = ADDI(10, 10, 1)
    b_upper_words[513] = BNE(5, 7, -1028)    # -257 -> 256 (imm[12]=1, imm[11]=1, imm[10:7]=0111)
    b_upper_words[256] = ADDI(10, 10, 2)
    b_upper_words[257] = BLT(8, 5, 1364)     # +341 -> 598 (imm[12]=0, imm[11]=0, imm[10:7]=1010)
    b_upper_words[598] = ADDI(10, 10, 4)
    b_upper_words[599] = BGE(5, 8, -2052)    # -513 -> 86  (imm[12]=1, imm[11]=0, imm[10:7]=1111)
    b_upper_words[86] = ADDI(10, 10, 8)
    b_upper_words[87] = BLTU(5, 8, 1024)     # +256 -> 343 (imm[12]=0, imm[11]=0, imm[10:7]=1000)
    b_upper_words[343] = ADDI(10, 10, 16)
    b_upper_words[344] = BGEU(8, 5, 220)     # +55  -> 399 (imm[10:7]=0001)
    b_upper_words[399] = ADDI(10, 10, 32)
    b_upper_words[400] = RET
    tests.append(TestCase(
        name="directed_btype_upper_bits_large_offsets",
        init_regs={5: 10, 6: 10, 7: 20, 8: NEG1},
        words=b_upper_words,
        out_count=0,
        append_ret=False,
        expected_cost=(6, 0, 7, 0),
    ))

    # 6c. Negative taken backward offsets for ALL 6 branches (BEQ, BNE, BLT, BGE, BLTU, BGEU)
    neg_br_words: List[int] = []
    neg_br_specs = [
        (10, BEQ, 5, 6),    # 42 == 42
        (11, BNE, 5, 7),    # 42 != 0
        (12, BLT, 8, 7),    # -1 < 0 (signed)
        (13, BGE, 7, 8),    # 0 >= -1 (signed)
        (14, BLTU, 7, 8),   # 0 < 2^64-1 (unsigned)
        (15, BGEU, 8, 7),   # 2^64-1 >= 0 (unsigned)
    ]
    for rd, br, r1, r2 in neg_br_specs:
        neg_br_words.extend([
            JAL(0, 16),        # +0: jump forward to branch at +4
            ADDI(rd, 0, 1),    # +1: backward branch target
            JAL(0, 16),        # +2: exit gadget to +6
            ADDI(28, 28, 1),   # +3: poison
            br(r1, r2, -12),   # +4: TAKEN backward branch to +1
            ADDI(28, 28, 10),  # +5: fallthrough poison
        ])
    tests.append(TestCase(
        name="directed_btype_negative_taken_all6",
        init_regs={5: 42, 6: 42, 7: 0, 8: NEG1},
        words=neg_br_words,
        out_count=0,
        expected_cost=(6, 0, 19, 0),
    ))

    # 6d. B-type +512 (imm[9]=1, imm[12]=0) and -516 (imm[9]=0, imm[12]=1), untying imm[9]==imm[12]
    b_imm9_words = [ADDI(28, 28, 1) for _ in range(140)]
    b_imm9_words[0] = BEQ(5, 6, 512)        # +128 -> idx 128 (imm[9]=1, imm[12]=0)
    b_imm9_words[1] = ADDI(10, 10, 4)
    b_imm9_words[2] = RET
    b_imm9_words[128] = ADDI(10, 10, 1)
    b_imm9_words[129] = ADDI(10, 10, 2)
    b_imm9_words[130] = BNE(5, 7, -516)     # -129 -> idx 1   (imm[9]=0, imm[12]=1)
    tests.append(TestCase(
        name="directed_btype_imm9_ne_imm12",
        init_regs={5: 10, 6: 10, 7: 20},
        words=b_imm9_words,
        out_count=0,
        append_ret=False,
        expected_cost=(3, 0, 3, 0),
    ))

    # 6e. IALIGN=32 positive test: NOT-taken branches with +2 (2 mod 4) offset must NOT fault
    tests.append(TestCase(
        name="directed_not_taken_branches_misaligned_target",
        init_regs={5: 1, 6: 2},
        words=[
            BEQ(5, 6, 2),
            BNE(5, 5, 2),
            BLT(6, 5, 2),
            BGE(5, 6, 2),
            BLTU(6, 5, 2),
            BGEU(5, 6, 2),
            ADDI(10, 0, 0x123),
        ],
        out_count=0,
        expected_cost=(1, 0, 7, 0),
    ))

    # 7. RV64I Jumps: JAL (forward, backward, rd=x0, rd=x1), JALR (odd target LSB clear, rd==rs1)
    tests.append(TestCase(
        name="directed_jal_forward_backward",
        words=[
            JAL(10, 16),          # 0x00: x10 = CODE_BASE+4, jump to 0x10 (idx 4)
            ADDI(11, 0, 99),      # 0x04: skipped
            ADDI(12, 12, 7),      # 0x08 (idx 2): target of backward JAL
            JAL(0, 16),           # 0x0c (idx 3): rd=x0, jump forward to 0x1c (idx 7)
            ADDI(12, 0, 5),       # 0x10 (idx 4): landed from forward JAL
            JAL(13, -12),         # 0x14 (idx 5): x13 = CODE_BASE+0x18, jump backward to 0x08 (idx 2)
            ADDI(14, 0, 88),      # 0x18 (idx 6): skipped
            ADDI(15, 12, 1),      # 0x1c (idx 7): x15 = 13
        ],
        out_count=0,
        expected_cost=(3, 0, 4, 0),
    ))

    # 7b. J-type upper-bit scrambling: non-uniform imm[11:6] and imm[20] != imm[11]
    j_upper_words = [ADDI(28, 28, 1) for _ in range(760)]
    j_upper_words[0] = JAL(10, 2388)         # +597 -> 597 (imm[20]=0, imm[11]=1, imm[11:6]=100101)
    j_upper_words[597] = ADDI(20, 20, 1)
    j_upper_words[598] = JAL(11, -2052)      # -513 -> 85  (imm[20]=1, imm[11]=0, imm[11:6]=011111)
    j_upper_words[85] = ADDI(20, 20, 2)
    j_upper_words[86] = JAL(12, 2604)        # +651 -> 737 (imm[20]=0, imm[11]=1, imm[11:6]=101000)
    j_upper_words[737] = ADDI(20, 20, 4)
    j_upper_words[738] = JAL(13, -2732)      # -683 -> 55  (imm[20]=1, imm[11]=0, imm[11:6]=010101)
    j_upper_words[55] = ADDI(20, 20, 8)
    j_upper_words[56] = JAL(14, 1364)        # +341 -> 397 (imm[20]=0, imm[11]=0, imm[11:6]=010101)
    j_upper_words[397] = ADDI(20, 20, 16)
    j_upper_words[398] = JAL(15, -1364)      # -341 -> 57  (imm[20]=1, imm[11]=1, imm[11:6]=101010)
    j_upper_words[57] = ADDI(20, 20, 32)
    j_upper_words[58] = RET
    tests.append(TestCase(
        name="directed_jtype_upper_bits_large_offsets",
        words=j_upper_words,
        out_count=0,
        append_ret=False,
        expected_cost=(6, 0, 7, 0),
    ))

    # 7b2. Directed JAL(10, 4096) jumping directly from CODE_BASE to HALT_ADDR (imm[12]=1, imm[20]=0)
    tests.append(TestCase(
        name="directed_jal_4096_to_halt",
        words=[JAL(10, 4096)],
        out_count=0,
        append_ret=False,
        expected_cost=(0, 0, 1, 0),
    ))

    # 7b3. Directed JAL with imm[6] != imm[8] (+64: imm[6]=1, imm[8]=0; +256: imm[6]=0, imm[8]=1)
    j_bit68_words = [ADDI(28, 28, 1) for _ in range(90)]
    j_bit68_words[0] = JAL(10, 64)          # +16 -> idx 16 (imm[6]=1, imm[8]=0)
    j_bit68_words[16] = ADDI(20, 20, 1)
    j_bit68_words[17] = JAL(11, 256)        # +64 -> idx 81 (imm[6]=0, imm[8]=1)
    j_bit68_words[81] = ADDI(20, 20, 2)
    j_bit68_words[82] = RET
    tests.append(TestCase(
        name="directed_jal_imm6_ne_imm8",
        words=j_bit68_words,
        out_count=0,
        append_ret=False,
        expected_cost=(2, 0, 3, 0),
    ))

    # 7c. JALR with negative immediates (-16, -2048, odd -1) and large positive (+2047 LSB clear)
    tests.append(TestCase(
        name="directed_jalr_imm_edges",
        init_regs={
            5: CODE_BASE + 4 * 3 + 16,      # -16 -> idx 3
            6: CODE_BASE + 4 * 7 + 2048,    # -2048 -> idx 7
            7: CODE_BASE + 4 * 11 + 2,      # -1 -> odd +45 & ~1 = +44 (idx 11)
            8: CODE_BASE + 4 * 15 - 2046,   # +2047 -> odd +61 & ~1 = +60 (idx 15)
        },
        words=[
            JALR(10, 5, -16),     # idx 0 -> idx 3
            ADDI(28, 28, 1),      # idx 1: poison
            ADDI(28, 28, 2),      # idx 2: poison
            ADDI(20, 20, 1),      # idx 3
            JALR(11, 6, -2048),   # idx 4 -> idx 7
            ADDI(28, 28, 4),      # idx 5: poison
            ADDI(28, 28, 8),      # idx 6: poison
            ADDI(20, 20, 2),      # idx 7
            JALR(12, 7, -1),      # idx 8 -> idx 11 (odd -1 LSB cleared!)
            ADDI(28, 28, 16),     # idx 9: poison
            ADDI(28, 28, 32),     # idx 10: poison
            ADDI(20, 20, 4),      # idx 11
            JALR(13, 8, 2047),    # idx 12 -> idx 15 (odd +2047 LSB cleared!)
            ADDI(28, 28, 64),     # idx 13: poison
            ADDI(28, 28, 128),    # idx 14: poison
            ADDI(20, 20, 8),      # idx 15
        ],
        out_count=0,
        expected_cost=(4, 0, 5, 0),
    ))

    # 7d. JALR with alternating-bit +682 (0x2aa) and -1365 (0xaab, odd LSB cleared) immediates
    tests.append(TestCase(
        name="directed_jalr_alternating_imm",
        init_regs={
            5: CODE_BASE + 4 * 3 - 682,     # +682 -> idx 3
            6: CODE_BASE + 4 * 7 + 1366,    # -1365 -> (CODE_BASE+29)&~1 = CODE_BASE+28 (idx 7)
        },
        words=[
            JALR(10, 5, 682),     # idx 0 -> idx 3
            ADDI(28, 28, 1),      # idx 1: poison
            ADDI(28, 28, 2),      # idx 2: poison
            ADDI(20, 20, 1),      # idx 3
            JALR(11, 6, -1365),   # idx 4 -> idx 7 (odd -1365 LSB cleared!)
            ADDI(28, 28, 4),      # idx 5: poison
            ADDI(28, 28, 8),      # idx 6: poison
            ADDI(20, 20, 2),      # idx 7
        ],
        out_count=0,
        expected_cost=(2, 0, 3, 0),
    ))

    tests.append(TestCase(
        name="directed_jal_x1_and_jalr_odd_lsb_and_rd_eq_rs1",
        init_regs={
            5: CODE_BASE + 16 + 1,  # ODD address -> LSB must be cleared to CODE_BASE + 16!
            6: CODE_BASE + 28,      # target for rd==rs1 test
            7: HALT_ADDR,           # backup halt address in x7 since we overwrite x1!
        },
        words=[
            JAL(1, 8),             # 0x00: writes link CODE_BASE+4 into x1, jumps to 0x08
            ADDI(20, 0, 999),      # 0x04: skipped
            ADD(10, 1, 0),         # 0x08: copy x1 -> x10 so we verify x1 got CODE_BASE+4!
            JALR(11, 5, 0),        # 0x0c: x5 is ODD (CODE_BASE+17), must land at CODE_BASE+16 (idx 4), x11=CODE_BASE+16
            ADDI(12, 0, 42),       # 0x10 (idx 4): landed from odd JALR!
            JALR(6, 6, 1),         # 0x14 (idx 5): rd==rs1 AND odd imm (+1)! Target = (CODE_BASE+29)&~1 = CODE_BASE+28 (idx 7), x6 = CODE_BASE+24!
            ADDI(21, 0, 888),      # 0x18 (idx 6): skipped
            ADDI(13, 0, 77),       # 0x1c (idx 7): landed from rd==rs1 JALR!
            JALR(0, 7, 0),         # 0x20 (idx 8): return to HALT_ADDR via x7
        ],
        append_ret=False,
        out_count=0,
        expected_cost=(3, 0, 4, 0),
    ))

    # 8. Special register coverage: x2 (sp) as rd/rs1/rs2, x1 (ra) via ALU/JALR & rs2,
    #    and x0 immutability across ALL 52 rd-writing RV64IM instructions.
    tests.append(TestCase(
        name="directed_x2_as_rd_rs1_rs2",
        init_regs={
            5: 0x1122334455667788,
            6: OUT_BASE,
        },
        words=[
            SD(2, 5, -16),     # x2 as rs1 (writes to INIT_SP - 16 = 0x4000ffe0)
            LD(10, 2, -16),    # x2 as rs1 (reads back)
            ADD(11, 2, 5),     # x2 as rs1
            SUB(12, 5, 2),     # x2 as rs2
            SD(6, 2, 0),       # x2 as rs2 -> out[0]
            ADDI(2, 2, -32),   # x2 as rd and rs1
            XOR(13, 5, 2),     # updated x2 as rs2
            ADD(2, 2, 5),      # x2 as rd and rs1
            MUL(2, 5, 2),      # x2 as rd and rs2
            SD(6, 2, 8),       # final x2 as rs2 -> out[1]
        ],
        out_count=2,
        expected_cost=(5, 4, 1, 1),
    ))

    tests.append(TestCase(
        name="directed_x1_alu_jalr_and_rs2",
        init_regs={
            5: 0x123456789ABCDEF0,
            6: 0x0FEDCBA987654321,
            7: HALT_ADDR,
            8: OUT_BASE,
            9: CODE_BASE + 4 * 8,
        },
        words=[
            ADD(15, 0, 1),       # idx 0: read initial x1 (HALT_ADDR) as rs2 -> x15
            ADD(1, 5, 6),        # idx 1: write x1 via ALU ADD
            ADDI(1, 1, -17),     # idx 2: write x1 via ALU ADDI
            SUB(11, 6, 1),       # idx 3: read ALU-written x1 as rs2
            SD(8, 1, 0),         # idx 4: read ALU-written x1 as rs2 -> out[0]
            JALR(1, 9, 0),       # idx 5: write x1 = CODE_BASE+24 via JALR, jump to idx 8
            ADDI(28, 28, 1),     # idx 6: poison
            ADDI(28, 28, 2),     # idx 7: poison
            XOR(12, 5, 1),       # idx 8: read JALR-written x1 as rs2
            ADD(10, 0, 1),       # idx 9: copy JALR-written x1 (as rs2) to x10
            SD(8, 1, 8),         # idx 10: store JALR-written x1 (as rs2) to out[1]
            MUL(1, 5, 6),        # idx 11: write x1 via MUL
            OR(14, 0, 1),        # idx 12: copy MUL-written x1 (as rs2) to x14
            JALR(0, 7, 0),       # idx 13: return to HALT_ADDR via x7
        ],
        append_ret=False,
        out_count=2,
        expected_cost=(7, 2, 2, 1),
    ))

    # x0 immutability across ALL 52 rd-writing RV64IM instructions (every one produces a non-zero
    # value before writing to x0, followed immediately by OR(20, 20, 0) to catch any transient write).
    x0_rd_entries: List[Tuple[str, List[int]]] = [
        # R-type ALU (10)
        ("ADD", [ADD(0, 5, 6)]),
        ("SUB", [SUB(0, 5, 6)]),
        ("SLL", [SLL(0, 5, 6)]),
        ("SLT", [SLT(0, 5, 6)]),
        ("SLTU", [SLTU(0, 6, 5)]),
        ("XOR", [XOR(0, 5, 6)]),
        ("SRL", [SRL(0, 5, 6)]),
        ("SRA", [SRA(0, 5, 6)]),
        ("OR", [OR(0, 5, 6)]),
        ("AND", [AND(0, 5, 6)]),
        # I-type ALU (9)
        ("ADDI", [ADDI(0, 5, 1)]),
        ("SLTI", [SLTI(0, 5, 0)]),
        ("SLTIU", [SLTIU(0, 6, 10)]),
        ("XORI", [XORI(0, 5, 1)]),
        ("ORI", [ORI(0, 5, 1)]),
        ("ANDI", [ANDI(0, 5, 0xFF)]),
        ("SLLI", [SLLI(0, 5, 1)]),
        ("SRLI", [SRLI(0, 5, 1)]),
        ("SRAI", [SRAI(0, 5, 1)]),
        # W-type (9)
        ("ADDW", [ADDW(0, 5, 6)]),
        ("SUBW", [SUBW(0, 5, 6)]),
        ("SLLW", [SLLW(0, 5, 6)]),
        ("SRLW", [SRLW(0, 5, 6)]),
        ("SRAW", [SRAW(0, 5, 6)]),
        ("ADDIW", [ADDIW(0, 5, 1)]),
        ("SLLIW", [SLLIW(0, 5, 1)]),
        ("SRLIW", [SRLIW(0, 5, 1)]),
        ("SRAIW", [SRAIW(0, 5, 1)]),
        # Upper (2)
        ("LUI", [LUI(0, 0x12345)]),
        ("AUIPC", [AUIPC(0, 0x12345)]),
        # Loads (7)
        ("LB", [LB(0, 7, 0)]),
        ("LH", [LH(0, 7, 0)]),
        ("LW", [LW(0, 7, 0)]),
        ("LD", [LD(0, 7, 0)]),
        ("LBU", [LBU(0, 7, 0)]),
        ("LHU", [LHU(0, 7, 0)]),
        ("LWU", [LWU(0, 7, 0)]),
        # Jumps (2)
        ("JAL", [JAL(0, 4)]),
        ("JALR", [AUIPC(8, 0), ADDI(8, 8, 12), JALR(0, 8, 0)]),
        # RV64M Mul/Div (13)
        ("MUL", [MUL(0, 5, 6)]),
        ("MULH", [MULH(0, 5, 6)]),
        ("MULHSU", [MULHSU(0, 5, 6)]),
        ("MULHU", [MULHU(0, 5, 6)]),
        ("DIV", [DIV(0, 5, 6)]),
        ("DIVU", [DIVU(0, 5, 6)]),
        ("REM", [REM(0, 5, 6)]),
        ("REMU", [REMU(0, 5, 6)]),
        ("MULW", [MULW(0, 5, 6)]),
        ("DIVW", [DIVW(0, 5, 6)]),
        ("DIVUW", [DIVUW(0, 5, 6)]),
        ("REMW", [REMW(0, 5, 6)]),
        ("REMUW", [REMUW(0, 5, 6)]),
        # Zbb (5)
        ("CLZ", [CLZ(0, 5)]),
        ("CTZ", [CTZ(0, 5)]),
        ("CPOP", [CPOP(0, 5)]),
        ("MINU", [MINU(0, 5, 6)]),
        ("MAXU", [MAXU(0, 5, 6)]),
        # RVV 1.0 scalar-rd-writing (2)
        ("VSETVLI", [VSETVLI(0, 6, VTYPEI_E64_M1_TUMU)]),
        ("VMV_X_S", [VMV_V_I(3, 7), VMV_X_S(0, 3)]),
        # RV64A + Zkr scalar-rd-writing (10)
        ("LR_D", [LR_D(0, 9)]),
        ("SC_D", [SC_D(0, 9, 5)]),
        ("AMOSWAP_D", [AMOSWAP_D(0, 9, 5)]),
        ("AMOADD_D", [AMOADD_D(0, 9, 6)]),
        ("AMOAND_D", [AMOAND_D(0, 9, 5)]),
        ("AMOOR_D", [AMOOR_D(0, 9, 6)]),
        ("AMOXOR_D", [AMOXOR_D(0, 9, 5)]),
        ("AMOMINU_D", [AMOMINU_D(0, 9, 6)]),
        ("AMOMAXU_D", [AMOMAXU_D(0, 9, 5)]),
        ("SEED", [SEED(0)]),
    ]
    x0_covered = {name for name, _ in x0_rd_entries}
    assert x0_covered == ALL_69_RD_MNEMONICS, (
        f"x0 immutability test missed rd-writing instructions: {sorted(ALL_69_RD_MNEMONICS - x0_covered)}"
    )
    x0_words: List[int] = []
    for _, seq in x0_rd_entries:
        x0_words.extend(seq)
        x0_words.append(OR(20, 20, 0))
    tests.append(TestCase(
        name="directed_x0_immutability_all_69_rd",
        in_words=[0x89ABCDEF01234567],
        init_regs={5: 0x8123456789ABCDEF, 6: 5, 7: IN_BASE, 9: SCRATCH_BASE},
        ram_writes=[(SCRATCH_BASE, 0x1122334455667788)],
        words=x0_words,
        out_count=0,
        expected_cost=(110, 16, 3, 13),
    ))

    # 8b. Mixed straight-line 4-axis CostVec verification test
    tests.append(TestCase(
        name="directed_mixed_4axis_cost",
        in_words=[0x0000000000000015, 0x0000000000000004],
        init_regs={5: IN_BASE, 6: OUT_BASE},
        words=[
            LD(10, 5, 0),       # mem 1
            LD(11, 5, 8),       # mem 2
            MUL(12, 10, 11),    # mulDiv 1
            DIVU(13, 12, 11),   # mulDiv 2
            REMU(14, 10, 11),   # mulDiv 3
            ADD(15, 13, 14),    # alu 1
            ADDI(16, 15, 7),    # alu 2
            JAL(17, 4),         # branch 1 (straight-line +4)
            SD(6, 16, 0),       # mem 3
        ],
        out_count=1,
        expected_cost=(2, 3, 2, 3),  # +1 branch for RET
    ))

    # 9. RV64M Multiply (MUL, MULH, MULHSU, MULHU, MULW) across all sign/overflow corners
    mul_pairs = [
        ("zero_neg1", 0, NEG1),
        ("pos_pos", 0x123456789ABCDEF0, 0x0FEDCBA987654321),
        ("pos_neg", 0x0000000000000007, NEG1),
        ("neg_pos", NEG1, 0x0000000000000007),
        ("neg_neg", NEG1, NEG1),
        ("min_min", INT64_MIN, INT64_MIN),
        ("min_neg1", INT64_MIN, NEG1),
        ("max_max", INT64_MAX, INT64_MAX),
        ("max_min", INT64_MAX, INT64_MIN),
        ("hi_garbage_w", 0xDEADBEEF80000001, 0xCAFEBABE00000003),
    ]
    for label, a, b in mul_pairs:
        tests.append(TestCase(
            name=f"directed_rv64m_mul_{label}",
            init_regs={5: a, 6: b},
            words=[
                MUL(10, 5, 6),
                MULH(11, 5, 6),
                MULHSU(12, 5, 6),
                MULHU(13, 5, 6),
                MULW(14, 5, 6),
            ],
            out_count=0,
            expected_cost=(0, 0, 1, 5),
        ))

    # 10. RV64M Divide / Remainder (DIV, DIVU, REM, REMU, DIVW, DIVUW, REMW, REMUW)
    # Including ALL RISC-V spec corner cases!
    div_pairs = [
        ("div_by_zero_pos", 12345, 0),
        ("div_by_zero_neg", NEG1, 0),
        ("div_by_zero_min", INT64_MIN, 0),
        ("div_by_zero_zero", 0, 0),
        ("div_by_zero_hi_garbage", 0xDEADBEEF80000005, 0xCAFEBABE00000000),  # 32-bit divisor is 0, upper 32 of dividend != sign!
        ("div_by_zero_hi_garbage_pos32", 0xFFFFFFFF0000002A, 0x1234567800000000),  # REMW/REMUW must sext32(0x2a)=+0x2a!
        ("int64_min_div_neg1", INT64_MIN, NEG1),
        ("int32_min_div_neg1", INT32_MIN, NEG1),
        ("int32_min_div_neg1_garbage", 0x1234567880000000, 0x00000000FFFFFFFF),
        ("divuw_bit31_sext", 0x0000000080000000, 1),   # DIVUW -> 0xffffffff80000000!
        ("remuw_bit31_sext", 0x0000000080000005, 0x0000000080000006),  # REMUW -> 0xffffffff80000005!
        ("trunc_neg7_pos2", (-7) & MASK64, 2),
        ("trunc_pos7_neg2", 7, (-2) & MASK64),
        ("trunc_neg7_neg2", (-7) & MASK64, (-2) & MASK64),
        ("trunc_pos7_pos2", 7, 2),
        ("unsigned_huge", NEG1, 3),
        ("min_div_2", INT64_MIN, 2),
        ("min_div_neg2", INT64_MIN, (-2) & MASK64),
        ("small_div_big", 5, 10),
    ]
    for label, a, b in div_pairs:
        tests.append(TestCase(
            name=f"directed_rv64m_div_{label}",
            init_regs={5: a, 6: b},
            words=[
                DIV(10, 5, 6),
                DIVU(11, 5, 6),
                REM(12, 5, 6),
                REMU(13, 5, 6),
                DIVW(14, 5, 6),
                DIVUW(15, 5, 6),
                REMW(16, 5, 6),
                REMUW(17, 5, 6),
            ],
            out_count=0,
            expected_cost=(0, 0, 1, 8),
        ))

    # 11. RV64 Zbb (CLZ, CTZ, CPOP, MINU, MAXU) across all bit-manipulation corners
    zbb_unary = [
        ("zero", 0),
        ("one", 1),
        ("msb_only", INT64_MIN),
        ("all_ones", NEG1),
        ("msb_and_lsb", 0x8000000000000001),
        ("bit32", 0x0000000100000000),
        ("bit31", 0x0000000080000000),
        ("alt_bits", 0x5555555555555555),
        ("low_nibble_hi", 0x00000000000000F0),
        ("high_nibble", 0x0F00000000000000),
    ]
    for label, a in zbb_unary:
        tests.append(TestCase(
            name=f"directed_zbb_unary_{label}",
            init_regs={5: a, 6: a ^ NEG1},
            words=[
                CLZ(10, 5),
                CTZ(11, 5),
                CPOP(12, 5),
                CLZ(13, 6),
                CTZ(14, 6),
                CPOP(15, 6),
            ],
            out_count=0,
            expected_cost=(6, 0, 1, 0),
        ))

    zbb_minmax_pairs = [
        ("zero_one", 0, 1),
        ("int64_min_max", INT64_MIN, INT64_MAX),
        ("neg1_zero", NEG1, 0),
        ("equal", 0x123456789ABCDEF0, 0x123456789ABCDEF0),
        ("mixed", 0x7FFFFFFFFFFFFFFE, 0x8000000000000001),
    ]
    for label, a, b in zbb_minmax_pairs:
        tests.append(TestCase(
            name=f"directed_zbb_minmax_{label}",
            init_regs={5: a, 6: b},
            words=[
                MINU(10, 5, 6),
                MAXU(11, 5, 6),
                MINU(12, 6, 5),
                MAXU(13, 6, 5),
            ],
            out_count=0,
            expected_cost=(4, 0, 1, 0),
        ))

    # 12. RVV 1.0 integer subset (10 instructions: VSETVLI, VLE64, VSE64, VADD_VV, VSUB_VV,
    #     VMUL_VV, VREDSUM_VS, VMV_X_S, VMV_V_X, VMV_V_I) across vl in {0,1,2}, tu/mu, masked/unmasked,
    #     plus `vsetvli` `vill = true` on invalid `vtypei` and recovery vs QEMU!
    vt = VTYPEI_E64_M1_TUMU
    tests.append(TestCase(
        name="directed_rvv_vsetvli_modes_tumu",
        init_regs={5: 0, 6: 1, 7: 2, 8: 3, 9: 512, 28: NEG1},
        words=[
            VSETVLI(10, 5, vt),   # AVL=0 -> vl=0
            VSETVLI(11, 6, vt),   # AVL=1 -> vl=1
            VSETVLI(12, 7, vt),   # AVL=2 -> vl=2
            VSETVLI(13, 8, vt),   # AVL=3 -> vl=2
            VSETVLI(14, 9, vt),   # AVL=512 -> vl=2
            VSETVLI(15, 28, vt),  # AVL=UINT64_MAX -> vl=2
            VSETVLI(16, 6, vt),   # vl=1
            VSETVLI(0, 0, vt),    # keep vl=1 (rd=x0, rs1=x0)
            VSETVLI(17, 0, vt),   # VLMAX=2 (rd!=x0, rs1=x0)
        ],
        out_count=0,
        expected_cost=(9, 0, 1, 0),
    ))

    tests.append(TestCase(
        name="directed_rvv_vsetvli_vill_and_recovery",
        init_regs={
            5: 2,
            11: 0xDEADBEEF12345678,
            12: 0xCAFEBABE87654321,
            13: 0x0123456789ABCDEF,
        },
        words=[
            VSETVLI(10, 5, vt),                # valid e64,m1,tu,mu -> x10=2, vill=false
            VSETVLI(11, 5, 0x118, track=False), # reserved bit 8 set -> x11:=0, vl:=0, vill:=true (no trap!)
            VSETVLI(12, 5, 0x020, track=False), # unsupported SEW=128 -> x12:=0, vl:=0, vill:=true (no trap!)
            VSETVLI(13, 5, 0x01C, track=False), # reserved LMUL=4 -> x13:=0, vl:=0, vill:=true (no trap!)
            VSETVLI(14, 5, vt),                # recover to valid e64,m1,tu,mu -> x14=2, vill=false
            VMV_V_I(1, 7),                     # verify vector unit operational again
            VMV_X_S(15, 1),                    # x15 = 7
        ],
        out_count=0,
        expected_cost=(7, 0, 1, 0),
    ))

    tests.append(TestCase(
        name="directed_rvv_vsetvli_all4_vta_vma_modes",
        in_words=[
            0x0123456789ABCDEF, 0xFEDCBA9876543210,
            0x0000000000000011, 0x0000000000000022,
        ],
        init_regs={
            5: IN_BASE, 6: IN_BASE + 16, 7: OUT_BASE,
            8: 2, 9: 1, 28: 0x1, 29: 0xAAAA5555AAAA5555,
        },
        words=[
            # Verify all 4 legal RVV 1.0 e64,m1 vta/vma encodings match QEMU bit-for-bit
            # (vl, vtype, vill=false, and v0..v31 undisturbed semantics!)
            VSETVLI(10, 8, VTYPEI_E64_M1_TUMU),  # 0x018 (tu,mu) -> vl=2
            VMV_V_X(0, 28),                       # v0 = mask 0b01
            VLE64(1, 5, 1),                       # v1 = a[0..2)
            VLE64(2, 6, 1),                       # v2 = b[0..2)
            VSETVLI(11, 9, VTYPEI_E64_M1_TAMU),  # 0x058 (ta,mu) -> vl=1
            VMV_V_X(3, 29),                       # v3[0] = sentinel, v3[1] stays 0
            VADD_VV(3, 1, 2, 1),                  # tail lane 1 undisturbed
            VSETVLI(12, 8, VTYPEI_E64_M1_TUMA),  # 0x098 (tu,ma) -> vl=2
            VMV_V_X(4, 29),                       # v4 = (sentinel, sentinel)
            VSUB_VV(4, 1, 2, 0),                  # masked lane 1 undisturbed
            VSETVLI(13, 9, VTYPEI_E64_M1_TAMA),  # 0x0d8 (ta,ma) -> vl=1
            VMV_V_X(5, 29),                       # v5[0] = sentinel, v5[1] stays 0
            VMUL_VV(5, 1, 2, 0),                  # masked & tail undisturbed
            VSETVLI(14, 8, VTYPEI_E64_M1_TAMA),  # 0x0d8 (ta,ma) -> vl=2 (final vtype = 0x0d8!)
            VSE64(3, 7, 1),                       # out[0..1] = v3
            ADDI(15, 7, 16),
            VSE64(4, 15, 1),                      # out[2..3] = v4
            ADDI(16, 7, 32),
            VSE64(5, 16, 1),                      # out[4..5] = v5
        ],
        out_count=6,
        expected_cost=(13, 5, 1, 1),
    ))

    tests.append(TestCase(
        name="directed_rvv_arith_and_mem_tumu",
        in_words=[
            0xFFFFFFFFFFFFFFFF, 0x8000000000000001,
            0x0000000000000005, 0x0000000000000003,
        ],
        init_regs={5: IN_BASE, 6: IN_BASE + 16, 7: OUT_BASE, 8: 2, 9: 1, 28: 0xDEADBEEF12345678},
        words=[
            VSETVLI(10, 8, vt),          # vl=2
            VLE64(1, 5, 1),              # v1 = a[0..2)
            VLE64(2, 6, 1),              # v2 = b[0..2)
            VADD_VV(3, 1, 2, 1),         # v3 = v1 + v2
            VSUB_VV(4, 1, 2, 1),         # v4 = v1 - v2
            VMUL_VV(5, 1, 2, 1),         # v5 = v1 * v2
            VSE64(3, 7, 1),              # out[0..1] = v3
            ADDI(7, 7, 16),
            VSE64(4, 7, 1),              # out[2..3] = v4
            ADDI(7, 7, 16),
            VSE64(5, 7, 1),              # out[4..5] = v5
            # Tail-undisturbed vl=1 test + vmv.v.x / vmv.v.i / vmv.x.s
            VMV_V_X(6, 28),              # v6 = (0xdeadbeef12345678, 0xdeadbeef12345678)
            VSETVLI(11, 9, vt),          # vl=1
            VMV_V_I(6, -1),              # v6[0] = -1, v6[1] undisturbed!
            VADD_VV(6, 6, 2, 1),         # v6[0] = -1 + 5 = 4, v6[1] undisturbed!
            VMV_X_S(12, 6),              # x12 = 4
            VSETVLI(13, 8, vt),          # vl=2
            ADDI(7, 7, 16),
            VSE64(6, 7, 1),              # out[6..7] = (4, 0xdeadbeef12345678)
            # vmv.x.s with vl=0
            VSETVLI(14, 0, vt),          # vl=2
            ADDI(29, 0, 0),
            VSETVLI(15, 29, vt),         # vl=0
            VMV_X_S(16, 5),              # x16 = v5[0] even when vl=0!
            VMV_V_I(6, -16),             # vl=0 -> no-op
            VMV_V_X(6, 28),              # vl=0 -> no-op
            VLE64(6, 5, 1),              # vl=0 -> no-op
            VSE64(6, 7, 1),              # vl=0 -> no-op
        ],
        out_count=8,
        expected_cost=(18, 8, 1, 1),
    ))

    # Masked RVV 1.0 tests across all 4 two-lane masks (v0 in {0,1,2,3}) and vredsum.vs (vl in {1,2})
    for mask_bits in [0, 1, 2, 3]:
        for vl_req in [1, 2]:
            tests.append(TestCase(
                name=f"directed_rvv_masked_m{mask_bits}_vl{vl_req}",
                in_words=[
                    0x1111111111111111, 0x2222222222222222,
                    0x0000000000000007, 0x000000000000000B,
                ],
                init_regs={
                    5: IN_BASE, 6: IN_BASE + 16, 7: OUT_BASE,
                    8: 2, 9: vl_req, 28: mask_bits, 29: 0xAAAA5555AAAA5555, 30: 0x0000000000000100,
                },
                ram_writes=[(OUT_BASE + 48, 0xCCCCCCCCCCCCCCCC), (OUT_BASE + 56, 0xDDDDDDDDDDDDDDDD)],
                words=[
                    VSETVLI(10, 8, VTYPEI_E64_M1_TUMU),  # vl=2 for setup
                    VMV_V_X(0, 28),                       # v0 = mask_bits
                    VMV_V_X(1, 29),                       # v1 = sentinel
                    VMV_V_X(2, 29),                       # v2 = sentinel
                    VMV_V_X(3, 29),                       # v3 = sentinel
                    VMV_V_X(4, 29),                       # v4 = sentinel
                    VMV_V_X(5, 29),                       # v5 = sentinel
                    VMV_V_X(6, 30),                       # v6 = (0x100, 0x100) init for vredsum
                    VLE64(7, 6, 1),                       # v7 = b[0..2) unmasked
                    VSETVLI(11, 9, VTYPEI_E64_M1_TUMU),  # vl = vl_req in {1, 2}
                    VLE64(1, 5, 0),                       # masked vle64 into v1
                    VADD_VV(2, 1, 7, 0),                  # masked vadd_vv into v2
                    VSUB_VV(3, 1, 7, 0),                  # masked vsub_vv into v3
                    VMUL_VV(4, 1, 7, 0),                  # masked vmul_vv into v4
                    VREDSUM_VS(5, 7, 6, 0),               # masked vredsum_vs into v5
                    ADDI(12, 7, 48),
                    VSE64(1, 12, 0),                      # masked vse64 into out[6..7]
                    VSETVLI(13, 8, VTYPEI_E64_M1_TUMU),  # vl=2 to dump all results
                    VSE64(2, 7, 1),                       # out[0..1] = v2
                    ADDI(14, 7, 16),
                    VSE64(3, 14, 1),                      # out[2..3] = v3
                    ADDI(15, 7, 32),
                    VSE64(4, 15, 1),                      # out[4..5] = v4
                    VMV_X_S(16, 5),                       # x16 = v5[0]
                    VREDSUM_VS(0, 7, 6, 0),               # masked vredsum with vd == v0 (legal!)
                    VMV_X_S(17, 0),                       # x17 = v0[0]
                ],
                out_count=8,
                expected_cost=(19, 6, 1, 1),
            ))

    # 13. RV64A + FENCE / FENCE.TSO + Zkr (LR_D, SC_D, 7 AMO*.D, FENCE, FENCE.TSO, SEED)
    # Constrained LR.D + ALU + SC.D success, address mismatch, no-LR failure, SD invalidation,
    # double SC, FENCE pred/succ flags, and FENCE.TSO (fm=0b1000, pred=rw, succ=rw).
    tests.append(TestCase(
        name="directed_rv64a_lr_sc_fence",
        init_regs={
            5: OUT_BASE,
            6: OUT_BASE + 8,
            7: 0x1111222233334444,
            8: 0x5555666677778888,
            9: 0x9999AAAABBBBCCCC,
        },
        ram_writes=[(OUT_BASE, 0x0123456789ABCDEF), (OUT_BASE + 8, 0xFEDCBA9876543210)],
        words=[
            # 1) SC without prior LR -> fails (x10 = 1), RAM unchanged
            SC_D(10, 5, 7, aq=0, rl=0),
            # 2) Constrained LR + base ALU + SC on same addr -> succeeds (x12 = 0), RAM[0] := x7
            LR_D(11, 5, aq=1, rl=0),
            ADDI(18, 11, 1),
            SC_D(12, 5, 7, aq=0, rl=1),
            # 3) Second SC after consumed reservation -> fails (x13 = 1)
            SC_D(13, 5, 8, aq=1, rl=1),
            # 4) LR on addr0 + SC on addr1 (mismatch) -> fails (x15 = 1), RAM[1] unchanged
            LR_D(14, 5, aq=0, rl=1),
            SC_D(15, 6, 8, aq=1, rl=0),
            # 5) LR on addr1 + SD on addr1 + SC on addr1 -> fails (x17 = 1), RAM[1] stays x9
            LR_D(16, 6, aq=1, rl=1),
            SD(6, 9, 0),
            SC_D(17, 6, 8, aq=0, rl=0),
            # 6) Different FENCE pred/succ flags + FENCE.TSO (0x8330000f)
            FENCE(0xF, 0xF),
            FENCE(0x3, 0x3),
            FENCE(0x1, 0x2),
            FENCE(0x0, 0x0),
            FENCE_TSO(),
        ],
        out_count=2,
        expected_cost=(1, 14, 1, 0),
    ))

    # All 7 64-bit AMOs across edge operands and aq/rl combinations + verifying LR invalidation
    amo_cases = [
        ("edge_minmax", 0x8000000000000000, 0x7FFFFFFFFFFFFFFF),
        ("edge_neg1", NEG1, 0x0000000000000005),
        ("edge_zero", 0, 0x0123456789ABCDEF),
    ]
    for label, init_v, op_v in amo_cases:
        tests.append(TestCase(
            name=f"directed_rv64a_amo_all7_{label}",
            init_regs={5: OUT_BASE, 6: op_v, 7: 0x0F0F0F0F0F0F0F0F},
            ram_writes=[(OUT_BASE + 8 * k, init_v) for k in range(8)],
            words=[
                AMOSWAP_D(10, 5, 6, aq=0, rl=0),
                ADDI(5, 5, 8),
                AMOADD_D(11, 5, 6, aq=1, rl=0),
                ADDI(5, 5, 8),
                AMOAND_D(12, 5, 6, aq=0, rl=1),
                ADDI(5, 5, 8),
                AMOOR_D(13, 5, 6, aq=1, rl=1),
                ADDI(5, 5, 8),
                AMOXOR_D(14, 5, 6, aq=1, rl=0),
                ADDI(5, 5, 8),
                AMOMINU_D(15, 5, 6, aq=0, rl=1),
                ADDI(5, 5, 8),
                AMOMAXU_D(16, 5, 6, aq=1, rl=1),
                # Verify AMO invalidates an active LR reservation
                ADDI(5, 5, 8),
                LR_D(17, 5, aq=1, rl=0),
                AMOADD_D(18, 5, 7, aq=0, rl=1),
                SC_D(19, 5, 6, aq=0, rl=0),
            ],
            out_count=8,
            expected_cost=(7, 10, 1, 0),
        ))

    # Zkr SEED differential test (validates OPST=ES16 on QEMU, rd=x0 side-effect suppression,
    # and bit-exact low 32 bits vs Lean)
    tests.append(TestCase(
        name="directed_zkr_seed",
        words=[
            SEED(0),   # x0 discard: MUST NOT increment entropyIdx (Zicsr §9.1)!
            SEED(10),
            SEED(0),   # x0 discard between real reads: MUST NOT shift tape index!
            SEED(11),
            SEED(12),
        ],
        out_count=0,
        expected_cost=(5, 0, 1, 0),
        seed_regs=[10, 11, 12],
    ))

    return tests


def run_qemu_lr_sc_invalidation_tests(runner_bin: Path, tmpdir: Path) -> Tuple[int, List[str]]:
    """Differential RISC-V A §8.3 `LR.D`/`SC.D` reservation invalidation tests across
       RV64M (`MUL`/`DIV`/`REM`), Zbb, RVV 1.0, loads, branches, `FENCE`, `FENCE.TSO`,
       `SEED`, `SD`, and `AMOADD.D` against BOTH Lean (`rv64_diff_runner`) AND live `qemu-riscv64`."""
    errors: List[str] = []
    total = 0

    # Each entry: (label, setup_words, between_words, must_invalidate_in_qemu, is_constrained_success)
    cases: List[Tuple[str, List[int], List[int], bool, bool]] = [
        ("constrained_addi_success", [], [ADDI(23, 20, 1)], False, True),
        ("constrained_xor_success", [], [XOR(23, 20, 6)], False, True),
        ("rv64m_mul", [], [MUL(21, 20, 6)], False, False),
        ("rv64m_mulh", [], [MULH(21, 20, 6)], False, False),
        ("rv64m_divu", [], [DIVU(21, 20, 6)], False, False),
        ("rv64m_remu", [], [REMU(21, 20, 6)], False, False),
        ("zbb_clz", [], [CLZ(21, 20)], False, False),
        ("zbb_ctz", [], [CTZ(21, 20)], False, False),
        ("zbb_cpop", [], [CPOP(21, 20)], False, False),
        ("zbb_minu", [], [MINU(21, 20, 6)], False, False),
        ("zbb_maxu", [], [MAXU(21, 20, 6)], False, False),
        ("rvv_vsetvli", [], [VSETVLI(21, 8, VTYPEI_E64_M1_TUMU)], False, False),
        ("rvv_vadd_vv", [VSETVLI(22, 8, VTYPEI_E64_M1_TUMU), VMV_V_I(1, 3), VMV_V_I(2, 5)],
         [VADD_VV(3, 1, 2, 1)], False, False),
        ("rvv_vmul_vv", [VSETVLI(22, 8, VTYPEI_E64_M1_TUMU), VMV_V_I(1, 3), VMV_V_I(2, 5)],
         [VMUL_VV(3, 1, 2, 1)], False, False),
        ("rvv_vle64", [VSETVLI(22, 8, VTYPEI_E64_M1_TUMU)],
         [VLE64(1, 9, 1)], False, False),
        ("rvv_vse64", [VSETVLI(22, 8, VTYPEI_E64_M1_TUMU), VMV_V_I(1, 9)],
         [VSE64(1, 9, 1)], False, False),
        ("mem_ld", [], [LD(21, 9, 0)], False, False),
        ("branch_beq_not_taken", [], [BEQ(5, 9, 4)], False, False),
        ("fence", [], [FENCE(0xF, 0xF)], False, False),
        ("fence_tso", [], [FENCE_TSO()], False, False),
        ("mem_sd_overwrite", [], [SD(5, 7, 0)], True, False),
        ("amo_amoadd_overwrite", [], [AMOADD_D(21, 5, 6)], True, False),
    ]

    for label, setup, between, qemu_must_fail, is_constrained in cases:
        total += 1
        # Part A: direct Lean reservation-state check right after `between` (before SC.D)
        if not is_constrained:
            mid_tc = TestCase(
                name=f"lr_sc_mid_{label}",
                init_regs={5: OUT_BASE, 6: 3, 7: 0xABCDEF0123456789, 8: 2, 9: SCRATCH_BASE},
                ram_writes=[(OUT_BASE, 0x1111111111111111), (SCRATCH_BASE, 0x2222222222222222)],
                words=setup + [LR_D(20, 5)] + between,
                out_count=1,
                append_ret=False,
                max_steps=len(setup) + 1 + len(between),
            )
            mid_res = run_lean(mid_tc, runner_bin)
            if mid_res["lrReservation"] is not None:
                errors.append(
                    f"lr_sc_mid_{label}: Lean failed to clear lrReservation after {label}: got {mid_res['lrReservation']}"
                )

        # Part B: full LR.D + between + SC.D + RET against BOTH Lean and live QEMU
        tc = TestCase(
            name=f"lr_sc_inval_{label}",
            init_regs={5: OUT_BASE, 6: 3, 7: 0xABCDEF0123456789, 8: 2, 9: SCRATCH_BASE},
            ram_writes=[(OUT_BASE, 0x1111111111111111), (SCRATCH_BASE, 0x2222222222222222)],
            words=setup + [LR_D(20, 5)] + between + [SC_D(10, 5, 7)],
            out_count=1,
        )
        qres = run_qemu(tc, tmpdir)
        lres = run_lean(tc, runner_bin)
        if lres["status"] != "halted":
            errors.append(f"{tc.name}: Lean did not halt (status={lres['status']})")
            continue
        lregs = [int(h, 16) for h in lres["regs"]]
        lout = [int(h, 16) for h in lres["out"]]
        lvregs = [[int(h, 16) for h in pair] for pair in lres["vregs"]]

        # Check Lean conservative invalidation vs constrained success
        if is_constrained:
            if lregs[10] != 0 or qres.regs[10] != 0:
                errors.append(f"{tc.name}: constrained LR+ALU+SC failed: lean x10={lregs[10]} qemu x10={qres.regs[10]}")
            if lout[0] != 0xABCDEF0123456789 or qres.out[0] != 0xABCDEF0123456789:
                errors.append(f"{tc.name}: constrained SC RAM mismatch: lean=0x{lout[0]:016x} qemu=0x{qres.out[0]:016x}")
        else:
            if lregs[10] != 1:
                errors.append(f"{tc.name}: Lean SC unexpectedly succeeded after {label} (x10={lregs[10]})")
            if qemu_must_fail and qres.regs[10] != 1:
                errors.append(f"{tc.name}: QEMU SC unexpectedly succeeded after {label} (x10={qres.regs[10]})")
            if qres.regs[10] not in (0, 1):
                errors.append(f"{tc.name}: QEMU SC returned invalid status {qres.regs[10]}")

        # Verify ALL non-SC GPRs (x0..x31 except x10), vl, vtype, vill, and v0..v31 match QEMU bit-for-bit!
        for r in range(32):
            if r == 10:
                continue
            if lregs[r] != qres.regs[r]:
                errors.append(f"{tc.name}: x{r} mismatch lean=0x{lregs[r]:016x} qemu=0x{qres.regs[r]:016x}")
        if lres["vl"] != qres.vl or lres["vtype"] != qres.vtype or lres["vill"] != qres.vill:
            errors.append(
                f"{tc.name}: RVV CSR mismatch lean=({lres['vl']},0x{lres['vtype']:03x},{lres['vill']}) "
                f"qemu=({qres.vl},0x{qres.vtype:03x},{qres.vill})"
            )
        for v in range(32):
            if lvregs[v] != qres.vregs[v]:
                errors.append(f"{tc.name}: v{v} mismatch lean={lvregs[v]} qemu={qres.vregs[v]}")

    return total, errors


def run_lean_only_extension_checks(runner_bin: Path) -> Tuple[int, List[str]]:
    """Checks Lean-side ISA semantics for:
       1) RVV 1.0 §14.1 `vredsum.vs` with `vl == 0` (QEMU 8.2.2 erratum);
       2) RVV 1.0 §6.1 & §3.4.3 `vsetvli` setting `vill = true, vl = 0, vtype = 0, rd = 0`
          on unsupported/reserved `vtypei` (`e32,m1`, `e64,m2`, reserved bit 8, `SEW=128`)
          and `vsetvli x0, x0` when unconfigured;
       3) Zkr `seed` CSR `OPST` states (`bist`, `wait`, `es16`, `dead`), `rd = x0` suppression,
          and bit-32 zero-extension vs QEMU 8.2.2 sign-extension representation;
       4) RV64A §8.3 conservative `lrReservation` invalidation on `MUL`, `DIVU`, `REMU`, Zbb,
          RVV, loads, branches, `FENCE`, `FENCE.TSO`, and `SEED`."""
    errors: List[str] = []
    total = 0

    # Check 1: RVV 1.0 §14.1 vredsum.vs with vl == 0
    total += 1
    tc = TestCase(
        name="lean_rvv_vredsum_vl0_undisturbed",
        init_regs={5: 2, 6: 0, 7: 0x1122334455667788, 8: 0x99AABBCCDDEEFF00, 9: 0x0000000000000005},
        words=[
            VSETVLI(10, 5, VTYPEI_E64_M1_TUMU),  # vl=2
            VMV_V_X(4, 7),                        # v4 = (0x1122334455667788, 0x1122334455667788)
            VMV_V_X(2, 8),                        # v2 = (0x99aabbccddeeff00, ...)
            VMV_V_X(1, 9),                        # v1 = (5, 5)
            VSETVLI(11, 6, VTYPEI_E64_M1_TUMU),  # vl=0
            VREDSUM_VS(4, 2, 1, 1),               # vl=0 -> v4 MUST remain undisturbed!
            VMV_X_S(12, 4),                       # x12 = v4[0] = 0x1122334455667788
        ],
        out_count=0,
        expected_cost=(7, 0, 1, 0),
    )
    res = run_lean(tc, runner_bin)
    if res["status"] != "halted":
        errors.append(f"{tc.name}: expected halted, got {res['status']}")
    else:
        cost = res["cost"]
        if (cost["alu"], cost["mem"], cost["branch"], cost["mulDiv"]) != tc.expected_cost:
            errors.append(f"{tc.name}: unexpected cost {cost}")
        x12 = int(res["regs"][12], 16)
        v4 = [int(h, 16) for h in res["vregs"][4]]
        if x12 != 0x1122334455667788 or v4 != [0x1122334455667788, 0x1122334455667788]:
            errors.append(f"{tc.name}: v4 was modified under vl=0! x12=0x{x12:016x} v4={[hex(v) for v in v4]}")

    # Check 2: RVV 1.0 vsetvli sets vill=true, vl=0, vtype=0, rd=0 without trapping
    total += 1
    tc_vill = TestCase(
        name="lean_rvv_vsetvli_vill_states",
        init_regs={5: 2, 10: 0xAAAA, 11: 0xBBBB, 12: 0xCCCC, 13: 0xDDDD},
        words=[
            VSETVLI(10, 5, 0x019, track=False),               # e64,m2 unsupported -> vill=true, x10=0
            VSETVLI(11, 5, 0x010, track=False),               # e32,m1 unsupported -> vill=true, x11=0
            VSETVLI(12, 5, 0x118, track=False),               # reserved bit 8 -> vill=true, x12=0
            VSETVLI(13, 5, 0x020, track=False),               # SEW=128 unsupported -> vill=true, x13=0
            VSETVLI(0, 0, VTYPEI_E64_M1_TUMU, track=False),   # x0,x0 while vill=true -> stays vill=true
        ],
        out_count=0,
        expected_cost=(5, 0, 1, 0),
    )
    res_v = run_lean(tc_vill, runner_bin)
    if res_v["status"] != "halted":
        errors.append(f"{tc_vill.name}: expected halted, got {res_v['status']}")
    else:
        if not res_v["vill"] or res_v["vl"] != 0 or res_v["vtype"] != 0:
            errors.append(f"{tc_vill.name}: expected vill=true,vl=0,vtype=0, got {res_v['vill']},{res_v['vl']},{res_v['vtype']}")
        for r in (10, 11, 12, 13):
            if int(res_v["regs"][r], 16) != 0:
                errors.append(f"{tc_vill.name}: expected x{r}=0, got {res_v['regs'][r]}")

    # Check 3: Zkr seed OPST (bist/wait/es16/dead) + rd=x0 suppression + bit-32 64-bit extension modes
    total += 1
    tc_seed = TestCase(
        name="lean_zkr_seed_opst_and_x0_suppression",
        entropy_words=[0x1111, 0x2222, 0x3333, 0x4444, 0xFFFFFFFF80005555],
        seed_opst=["bist", "wait", "es16", "dead", "es16"],
        words=[
            SEED(0),   # suppressed: entropyIdx stays 0
            SEED(10),  # idx 0 -> bist -> 0x0000000000000000
            SEED(0),   # suppressed: entropyIdx stays 1
            SEED(11),  # idx 1 -> wait -> 0x0000000040000000
            SEED(12),  # idx 2 -> es16 (bit32=0 spec zero-ext) -> 0x0000000080003333
            SEED(13),  # idx 3 -> dead (bit32=0 spec zero-ext) -> 0x00000000c0000000
            SEED(14),  # idx 4 -> es16 (bit32=1 QEMU 8.2.2 sign-ext) -> 0xffffffff80005555
            SEED(0),   # suppressed: entropyIdx stays 5
        ],
        out_count=0,
        expected_cost=(8, 0, 1, 0),
    )
    res_s = run_lean(tc_seed, runner_bin)
    if res_s["status"] != "halted":
        errors.append(f"{tc_seed.name}: expected halted, got {res_s['status']}")
    else:
        expected_seed = {
            10: 0x0000000000000000,
            11: 0x0000000040000000,
            12: 0x0000000080003333,
            13: 0x00000000C0000000,
            14: 0xFFFFFFFF80005555,
        }
        for r, want in expected_seed.items():
            got = int(res_s["regs"][r], 16)
            if got != want:
                errors.append(f"{tc_seed.name}: x{r}=0x{got:016x} != expected 0x{want:016x}")
        if res_s["entropyIdx"] != 5:
            errors.append(f"{tc_seed.name}: entropyIdx={res_s['entropyIdx']} != 5 (x0 suppression failed!)")

    # Check 4: RV64A §8.3 conservative lrReservation invalidation on MUL, DIVU, REMU, Zbb, RVV,
    # LD, BEQ, FENCE, FENCE.TSO, and SEED
    total += 1
    tc_lr = TestCase(
        name="lean_rv64a_conservative_lr_invalidation",
        init_regs={5: OUT_BASE, 6: OUT_BASE + 8, 7: 0xABCDEF0123456789, 8: 2},
        ram_writes=[(OUT_BASE, 0x1111111111111111), (OUT_BASE + 8, 0x2222222222222222)],
        words=[
            # 1) LD -> must invalidate (x10 = 1)
            LR_D(20, 5), LD(21, 6, 0), SC_D(10, 5, 7),
            # 2) BEQ (not taken) -> must invalidate (x11 = 1)
            LR_D(20, 5), BEQ(5, 6, 4), SC_D(11, 5, 7),
            # 3) FENCE -> must invalidate (x12 = 1)
            LR_D(20, 5), FENCE(0xF, 0xF), SC_D(12, 5, 7),
            # 4) FENCE.TSO -> must invalidate (x13 = 1)
            LR_D(20, 5), FENCE_TSO(), SC_D(13, 5, 7),
            # 5) SEED x0 -> must invalidate (x14 = 1)
            LR_D(20, 5), SEED(0), SC_D(14, 5, 7),
            # 6) SEED x22 -> must invalidate (x15 = 1)
            LR_D(20, 5), SEED(22), SC_D(15, 5, 7),
            # 7) MUL -> must invalidate (x16 = 1)
            LR_D(20, 5), MUL(22, 20, 8), SC_D(16, 5, 7),
            # 8) DIVU -> must invalidate (x17 = 1)
            LR_D(20, 5), DIVU(22, 20, 8), SC_D(17, 5, 7),
            # 9) CLZ (Zbb) -> must invalidate (x18 = 1)
            LR_D(20, 5), CLZ(22, 20), SC_D(18, 5, 7),
            # 10) VSETVLI (RVV) -> must invalidate (x19 = 1)
            LR_D(20, 5), VSETVLI(22, 8, VTYPEI_E64_M1_TUMU), SC_D(19, 5, 7),
            # 11) VADD.VV (RVV) -> must invalidate (x24 = 1)
            LR_D(20, 5), VADD_VV(1, 2, 3, 1), SC_D(24, 5, 7),
            # 12) Constrained ALU (ADDI) between LR and SC -> MUST SUCCEED (x25 = 0)
            LR_D(20, 5), ADDI(23, 20, 1), SC_D(25, 5, 7),
        ],
        out_count=1,
    )
    res_lr = run_lean(tc_lr, runner_bin)
    if res_lr["status"] != "halted":
        errors.append(f"{tc_lr.name}: expected halted, got {res_lr['status']}")
    else:
        for r in (10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24):
            got = int(res_lr["regs"][r], 16)
            if got != 1:
                errors.append(f"{tc_lr.name}: expected conservative SC fail x{r}=1, got {got}")
        if int(res_lr["regs"][25], 16) != 0:
            errors.append(f"{tc_lr.name}: constrained LR+ADDI+SC unexpectedly failed (x25={res_lr['regs'][25]})")
        if int(res_lr["out"][0], 16) != 0xABCDEF0123456789:
            errors.append(f"{tc_lr.name}: constrained SC did not write OUT_BASE (got {res_lr['out'][0]})")

    return total, errors


# ---------------------------------------------------------------------------
# Negative fault test suite (Lean ISA must trap, never halt)
# ---------------------------------------------------------------------------

def build_negative_fault_tests() -> List[NegativeFaultTest]:
    return [
        # Illegal encodings (architecturally illegal -> MUST trap in BOTH Lean AND live QEMU!)
        NegativeFaultTest(
            name="fault_illegal_sraiw_imm5_set",
            words=[_enc_i((0x20 << 5) | 0x20 | 1, 5, 0x5, 10, 0x1B)],
            init_regs={5: 0x12345678},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_slliw_imm5_set",
            words=[_enc_i(0x20 | 1, 5, 0x1, 10, 0x1B)],
            init_regs={5: 0x12345678},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_srliw_imm5_set",
            words=[_enc_i(0x20 | 1, 5, 0x5, 10, 0x1B)],
            init_regs={5: 0x12345678},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_jalr_funct3_1",
            words=[_enc_i(0, 1, 0x1, 0, 0x67)],
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_jalr_funct3_7",
            words=[_enc_i(0, 1, 0x7, 0, 0x67)],
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_load_funct3_7",
            words=[_enc_i(0, 5, 0x7, 10, 0x03)],
            init_regs={5: IN_BASE},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_branch_funct3_2",
            words=[_enc_b(8, 5, 6, 0x2)],
            init_regs={5: 1, 6: 1},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_branch_funct3_3",
            words=[_enc_b(8, 5, 6, 0x3)],
            init_regs={5: 1, 6: 2},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_store_funct3_4",
            words=[_enc_s(0, 6, 5, 0x4)],
            init_regs={5: OUT_BASE, 6: 0x42},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_ecall_opcode",
            words=[ECALL],
        ),
        NegativeFaultTest(
            name="fault_illegal_fence_nonzero_fm",
            words=[0x1FF0000F],
            expected_pc=CODE_BASE,
        ),
        NegativeFaultTest(
            name="fault_illegal_fence_tso_wrong_pred_succ",
            words=[0x8FF0000F],
            expected_pc=CODE_BASE,
        ),
        NegativeFaultTest(
            name="fault_illegal_fence_nonzero_rd",
            words=[0x0FF0008F],
            expected_pc=CODE_BASE,
        ),
        NegativeFaultTest(
            name="fault_illegal_fence_nonzero_rs1",
            words=[0x0FF0800F],
            expected_pc=CODE_BASE,
        ),
        # Zbb illegal encodings
        NegativeFaultTest(
            name="fault_illegal_zbb_op13_imm_603",
            words=[_enc_i(0x603, 5, 0x1, 10, 0x13)],
            init_regs={5: 0x1234},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_zbb_op33_f7_05_f3_0",
            words=[_enc_r(0x05, 6, 5, 0x0, 10, 0x33)],  # reserved op=0x33,f7=0x05,f3=0x0 -> SIGILL in both Lean & QEMU!
            init_regs={5: 1, 6: 2},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_zbb_op33_f7_05_f3_4",
            words=[_enc_r(0x05, 6, 5, 0x4, 10, 0x33)],  # signed MIN (valid in full Zbb, intentionally excluded from Wrela subset)
            init_regs={5: 1, 6: 2},
            expected_pc=CODE_BASE,
        ),
        # RVV 1.0 fault cases (unconfigured vill=true, invalid vtypei sets vill=true then vector op faults,
        # vd==v0 masked overlap, misaligned/OOB)
        NegativeFaultTest(
            name="fault_rvv_unconfigured_vadd",
            words=[VADD_VV(1, 2, 3, 1)],
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_rvv_invalid_vtypei_sew32_then_vadd",
            words=[VSETVLI(5, 6, 0x010, track=False), VADD_VV(1, 2, 3, 1)],  # e32,m1 outside Wrela e64,m1 subset -> Lean vill=true
            init_regs={5: 0xDEAD, 6: 2},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            expected_regs={5: 0},
        ),
        NegativeFaultTest(
            name="fault_rvv_invalid_vtypei_lmul2_then_vadd",
            words=[VSETVLI(5, 6, 0x019, track=False), VADD_VV(1, 2, 3, 1)],  # e64,m2 outside Wrela e64,m1 subset -> Lean vill=true
            init_regs={5: 0xBEEF, 6: 2},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            expected_regs={5: 0},
        ),
        NegativeFaultTest(
            name="fault_rvv_reserved_bit8_sets_vill_then_vadd",
            words=[VSETVLI(5, 6, 0x118, track=False), VADD_VV(1, 2, 3, 1)],  # reserved vtype bit 8 -> BOTH Lean & QEMU set vill=true, vadd traps!
            init_regs={5: 0xCAFE, 6: 2},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            expected_regs={5: 0},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_rvv_sew128_sets_vill_then_vadd",
            words=[VSETVLI(5, 6, 0x020, track=False), VADD_VV(1, 2, 3, 1)],  # unsupported SEW=128 -> BOTH Lean & QEMU set vill=true, vadd traps!
            init_regs={5: 0x1234, 6: 2},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            expected_regs={5: 0},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_rvv_vsetvli_x0_x0_unconfigured_then_vadd",
            words=[VSETVLI(0, 0, VTYPEI_E64_M1_TUMU, track=False), VADD_VV(1, 2, 3, 1)],  # RVV 1.0 §6.1: Wrela conservatively preserves vill=true; QEMU 8.2.2 clears vill when vl=0
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
        ),
        NegativeFaultTest(
            name="fault_rvv_masked_vadd_vd_v0_overlap",
            words=[VSETVLI(5, 6, VTYPEI_E64_M1_TUMU, track=False), VADD_VV(0, 1, 2, 0)],
            init_regs={6: 2},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_rvv_masked_vle64_vd_v0_overlap",
            words=[VSETVLI(5, 6, VTYPEI_E64_M1_TUMU, track=False), VLE64(0, 7, 0)],
            init_regs={6: 2, 7: IN_BASE},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_rvv_misaligned_vle64",
            words=[VSETVLI(5, 6, VTYPEI_E64_M1_TUMU, track=False), VLE64(1, 7, 1)],
            init_regs={6: 2, 7: IN_BASE + 4},
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
        ),
        NegativeFaultTest(
            name="fault_rvv_oor_vse64_lane1",
            words=[VSETVLI(5, 6, VTYPEI_E64_M1_TUMU, track=False), VSE64(1, 7, 1)],
            init_regs={6: 2, 7: RAM_END - 8},  # lane 0 in RAM, lane 1 at RAM_END (unmapped OOB -> SIGSEGV!)
            expected_steps=1,
            expected_pc=CODE_BASE + 4,
            qemu_must_trap=True,
        ),
        # RV64A / Zkr fault cases
        NegativeFaultTest(
            name="fault_rv64a_lr_d_nonzero_rs2",
            words=[_enc_amo(0x02, 0, 0, 1, 5, 10)],
            init_regs={5: OUT_BASE},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_rv64a_misaligned_lr_d",
            words=[LR_D(10, 5)],
            init_regs={5: OUT_BASE + 4},
            expected_pc=CODE_BASE,
        ),
        NegativeFaultTest(
            name="fault_rv64a_misaligned_amoadd_d",
            words=[AMOADD_D(10, 5, 6)],
            init_regs={5: OUT_BASE + 4, 6: 1},
            expected_pc=CODE_BASE,
        ),
        NegativeFaultTest(
            name="fault_rv64a_oor_amoadd_d",
            words=[AMOADD_D(10, 5, 6)],
            init_regs={5: RAM_END, 6: 1},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_zkr_seed_nonzero_rs1",
            words=[_enc_i(0x015, 1, 0x1, 10, 0x73)],
            expected_pc=CODE_BASE,
        ),
        NegativeFaultTest(
            name="fault_zkr_illegal_csr_016",
            words=[_enc_i(0x016, 0, 0x1, 10, 0x73)],
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op13_slli_funct6_01",
            words=[_enc_i((0x01 << 6) | 1, 5, 0x1, 10, 0x13)],
            init_regs={5: 0x12345678},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op13_slli_funct6_10",
            words=[_enc_i((0x10 << 6) | 1, 5, 0x1, 10, 0x13)],
            init_regs={5: 0x12345678},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op13_srli_funct6_01",
            words=[_enc_i((0x01 << 6) | 1, 5, 0x5, 10, 0x13)],
            init_regs={5: 0x12345678},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op13_srai_funct6_20",
            words=[_enc_i((0x20 << 6) | 1, 5, 0x5, 10, 0x13)],
            init_regs={5: 0x12345678},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op3b_rv64m_funct3_1",
            words=[_enc_r(0x01, 6, 5, 0x1, 10, 0x3B)],
            init_regs={5: 7, 6: 3},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op3b_rv64m_funct3_2",
            words=[_enc_r(0x01, 6, 5, 0x2, 10, 0x3B)],
            init_regs={5: 7, 6: 3},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_illegal_op3b_rv64m_funct3_3",
            words=[_enc_r(0x01, 6, 5, 0x3, 10, 0x3B)],
            init_regs={5: 7, 6: 3},
            expected_pc=CODE_BASE,
            qemu_must_trap=True,
        ),
        # IALIGN=32 misaligned taken branches and jumps (must fault at steps=0, pc=CODE_BASE, x10=0)
        NegativeFaultTest(
            name="fault_ialign32_beq_taken_plus2",
            words=[BEQ(0, 0, 2)],
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_bne_taken_plus2",
            words=[BNE(5, 6, 2)],
            init_regs={5: 1, 6: 2},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_blt_taken_plus2",
            words=[BLT(5, 6, 2)],
            init_regs={5: 1, 6: 2},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_bge_taken_plus2",
            words=[BGE(6, 5, 2)],
            init_regs={5: 1, 6: 2},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_bltu_taken_plus2",
            words=[BLTU(5, 6, 2)],
            init_regs={5: 1, 6: 2},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_bgeu_taken_plus2",
            words=[BGEU(6, 5, 2)],
            init_regs={5: 1, 6: 2},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_jal_plus2",
            words=[JAL(10, 2)],
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_jalr_plus2",
            words=[JALR(10, 5, 2)],
            init_regs={5: CODE_BASE},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        NegativeFaultTest(
            name="fault_ialign32_jalr_plus3",
            words=[JALR(10, 5, 3)],
            init_regs={5: CODE_BASE},
            expected_steps=0,
            expected_pc=CODE_BASE,
            expected_regs={10: 0},
        ),
        # Misaligned data accesses
        NegativeFaultTest(
            name="fault_misaligned_ld_plus4",
            words=[LD(10, 5, 4)],
            init_regs={5: OUT_BASE},
        ),
        NegativeFaultTest(
            name="fault_misaligned_lw_plus2",
            words=[LW(10, 5, 2)],
            init_regs={5: OUT_BASE},
        ),
        NegativeFaultTest(
            name="fault_misaligned_lwu_plus2",
            words=[LWU(10, 5, 2)],
            init_regs={5: OUT_BASE},
        ),
        NegativeFaultTest(
            name="fault_misaligned_lh_plus1",
            words=[LH(10, 5, 1)],
            init_regs={5: OUT_BASE},
        ),
        NegativeFaultTest(
            name="fault_misaligned_lhu_plus1",
            words=[LHU(10, 5, 1)],
            init_regs={5: OUT_BASE},
        ),
        NegativeFaultTest(
            name="fault_misaligned_sd_plus4",
            words=[SD(5, 6, 4)],
            init_regs={5: OUT_BASE, 6: 0xAA},
        ),
        NegativeFaultTest(
            name="fault_misaligned_sw_plus2",
            words=[SW(5, 6, 2)],
            init_regs={5: OUT_BASE, 6: 0xAA},
        ),
        NegativeFaultTest(
            name="fault_misaligned_sh_plus1",
            words=[SH(5, 6, 1)],
            init_regs={5: OUT_BASE, 6: 0xAA},
        ),
        # Out-of-RAM accesses (unmapped in QEMU -> SIGSEGV!)
        NegativeFaultTest(
            name="fault_oor_below_ram_ld",
            words=[LD(10, 5, 0)],
            init_regs={5: 0x3FFFF000},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_oor_below_ram_sd",
            words=[SD(5, 6, 0)],
            init_regs={5: 0x3FFFF000, 6: 0x1234},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_oor_below_ram_lb",
            words=[LB(10, 5, -1)],
            init_regs={5: RAM_BASE},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_oor_above_ram_ld",
            words=[LD(10, 5, 0)],
            init_regs={5: 0x40010000},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_oor_above_ram_sd",
            words=[SD(5, 6, 0)],
            init_regs={5: 0x40010000, 6: 0x1234},
            qemu_must_trap=True,
        ),
        NegativeFaultTest(
            name="fault_oor_above_ram_lb",
            words=[LB(10, 5, 0)],
            init_regs={5: 0x40010000},
            qemu_must_trap=True,
        ),
    ]


# ---------------------------------------------------------------------------
# Deterministic randomized multi-instruction program generator
# ---------------------------------------------------------------------------

def _rand_val(rng: random.Random) -> int:
    edges = [
        0, 1, 2, 3, 7, 31, 32, 63, 64, 127, 128, 255,
        0x7FFFFFFF, 0x80000000, 0xFFFFFFFF,
        INT32_MIN, INT64_MAX, INT64_MIN, NEG1, (-2) & MASK64, (-7) & MASK64,
    ]
    if rng.random() < 0.35:
        return rng.choice(edges)
    return rng.getrandbits(64)


def _rand_alu_or_m_instr(rng: random.Random, regs: Sequence[int]) -> int:
    rd = rng.choice(regs)
    rs1 = rng.choice(regs)
    rs2 = rng.choice(regs)
    imm12 = rng.randint(-2048, 2047)
    sh6 = rng.randint(0, 63)
    sh5 = rng.randint(0, 31)
    imm20 = rng.randint(0, 0xFFFFF)
    choices = [
        lambda: ADD(rd, rs1, rs2),
        lambda: SUB(rd, rs1, rs2),
        lambda: SLL(rd, rs1, rs2),
        lambda: SLT(rd, rs1, rs2),
        lambda: SLTU(rd, rs1, rs2),
        lambda: XOR(rd, rs1, rs2),
        lambda: SRL(rd, rs1, rs2),
        lambda: SRA(rd, rs1, rs2),
        lambda: OR(rd, rs1, rs2),
        lambda: AND(rd, rs1, rs2),
        lambda: ADDI(rd, rs1, imm12),
        lambda: SLTI(rd, rs1, imm12),
        lambda: SLTIU(rd, rs1, imm12),
        lambda: XORI(rd, rs1, imm12),
        lambda: ORI(rd, rs1, imm12),
        lambda: ANDI(rd, rs1, imm12),
        lambda: SLLI(rd, rs1, sh6),
        lambda: SRLI(rd, rs1, sh6),
        lambda: SRAI(rd, rs1, sh6),
        lambda: ADDW(rd, rs1, rs2),
        lambda: SUBW(rd, rs1, rs2),
        lambda: SLLW(rd, rs1, rs2),
        lambda: SRLW(rd, rs1, rs2),
        lambda: SRAW(rd, rs1, rs2),
        lambda: ADDIW(rd, rs1, imm12),
        lambda: SLLIW(rd, rs1, sh5),
        lambda: SRLIW(rd, rs1, sh5),
        lambda: SRAIW(rd, rs1, sh5),
        lambda: LUI(rd, imm20),
        lambda: AUIPC(rd, imm20),
        lambda: MUL(rd, rs1, rs2),
        lambda: MULH(rd, rs1, rs2),
        lambda: MULHSU(rd, rs1, rs2),
        lambda: MULHU(rd, rs1, rs2),
        lambda: DIV(rd, rs1, rs2),
        lambda: DIVU(rd, rs1, rs2),
        lambda: REM(rd, rs1, rs2),
        lambda: REMU(rd, rs1, rs2),
        lambda: MULW(rd, rs1, rs2),
        lambda: DIVW(rd, rs1, rs2),
        lambda: DIVUW(rd, rs1, rs2),
        lambda: REMW(rd, rs1, rs2),
        lambda: REMUW(rd, rs1, rs2),
    ]
    return rng.choice(choices)()


def build_random_tests(count: int = 60, seed: int = 0x5752454C41) -> List[TestCase]:
    rng = random.Random(seed)
    tests: List[TestCase] = []

    for i in range(count):
        kind = i % 4
        init_regs: Dict[int, int] = {r: _rand_val(rng) for r in range(3, 32)}
        in_words = [_rand_val(rng) for _ in range(16)]
        words: List[int] = []

        if kind == 3:
            # Mixed RV64IM + Zbb + RVV 1.0 (all 4 vta/vma modes) + RV64A + FENCE/FENCE.TSO randomized program
            init_regs[3] = IN_BASE
            init_regs[4] = OUT_BASE
            init_regs[5] = SCRATCH_BASE
            init_regs[6] = rng.choice([1, 2])
            work_regs = list(range(7, 32))
            vregs = [1, 2, 3, 4, 5, 6, 7]
            vtype_mode = rng.choice([
                VTYPEI_E64_M1_TUMU, VTYPEI_E64_M1_TAMU,
                VTYPEI_E64_M1_TUMA, VTYPEI_E64_M1_TAMA,
            ])
            words.append(VSETVLI(rng.choice(work_regs), 6, vtype_mode))
            words.append(VMV_V_X(0, rng.choice(work_regs)))
            for v in vregs:
                words.append(VMV_V_X(v, rng.choice(work_regs)))
            for _ in range(rng.randint(25, 45)):
                p = rng.random()
                if p < 0.25:
                    words.append(_rand_alu_or_m_instr(rng, work_regs))
                elif p < 0.45:
                    rd, r1, r2 = rng.choice(work_regs), rng.choice(work_regs), rng.choice(work_regs)
                    words.append(rng.choice([
                        lambda: CLZ(rd, r1),
                        lambda: CTZ(rd, r1),
                        lambda: CPOP(rd, r1),
                        lambda: MINU(rd, r1, r2),
                        lambda: MAXU(rd, r1, r2),
                    ])())
                elif p < 0.75:
                    vd, vs2, vs1 = rng.choice(vregs), rng.choice(vregs), rng.choice(vregs)
                    vm = rng.choice([0, 1])
                    base = rng.choice([3, 4, 5])
                    words.append(rng.choice([
                        lambda: VLE64(vd, base, vm),
                        lambda: VSE64(vd, rng.choice([4, 5]), vm),
                        lambda: VADD_VV(vd, vs2, vs1, vm),
                        lambda: VSUB_VV(vd, vs2, vs1, vm),
                        lambda: VMUL_VV(vd, vs2, vs1, vm),
                        lambda: VREDSUM_VS(vd, vs2, vs1, vm),
                        lambda: VMV_X_S(rng.choice(work_regs), vs2),
                        lambda: VMV_V_X(vd, rng.choice(work_regs)),
                        lambda: VMV_V_I(vd, rng.randint(-16, 15)),
                    ])())
                else:
                    rd, rs2 = rng.choice(work_regs), rng.choice(work_regs)
                    base = rng.choice([4, 5])
                    aq, rl = rng.choice([0, 1]), rng.choice([0, 1])
                    choice_op = rng.randrange(10)
                    if choice_op == 0:
                        words.append(FENCE(rng.randint(0, 15), rng.randint(0, 15)))
                    elif choice_op == 1:
                        words.append(FENCE_TSO())
                    elif choice_op == 2:
                        # Constrained LR.D + ADDI + SC.D pair (deterministic success on both Lean & QEMU!)
                        words.append(LR_D(rd, base, aq, rl))
                        words.append(ADDI(rd, rd, rng.randint(-16, 15)))
                        words.append(SC_D(rd, base, rs2, aq, rl))
                    else:
                        words.append(rng.choice([
                            lambda: AMOSWAP_D(rd, base, rs2, aq, rl),
                            lambda: AMOADD_D(rd, base, rs2, aq, rl),
                            lambda: AMOAND_D(rd, base, rs2, aq, rl),
                            lambda: AMOOR_D(rd, base, rs2, aq, rl),
                            lambda: AMOXOR_D(rd, base, rs2, aq, rl),
                            lambda: AMOMINU_D(rd, base, rs2, aq, rl),
                            lambda: AMOMAXU_D(rd, base, rs2, aq, rl),
                        ])())
            # Flush a couple of vector registers to OUT_BASE so vector state is compared against QEMU
            words.append(VSETVLI(7, 0, VTYPEI_E64_M1_TUMU))
            words.append(VSE64(1, 4, 1))
            words.append(ADDI(8, 4, 16))
            words.append(VSE64(2, 8, 1))
            tests.append(TestCase(
                name=f"random_ext_{i:02d}",
                words=words,
                init_regs=init_regs,
                in_words=in_words,
                out_count=8,
            ))
            continue

        if kind == 0:
            # Straight-line random RV64IM ALU + Mul/Div + Upper across x3..x31
            work_regs = list(range(3, 32))
            for _ in range(rng.randint(25, 60)):
                words.append(_rand_alu_or_m_instr(rng, work_regs))
            tests.append(TestCase(
                name=f"random_straight_{i:02d}",
                words=words,
                init_regs=init_regs,
                in_words=in_words,
                out_count=4,
            ))

        elif kind == 1:
            # Memory-intensive random program: keep x3=IN_BASE, x4=OUT_BASE, x5=SCRATCH_BASE
            init_regs[3] = IN_BASE
            init_regs[4] = OUT_BASE
            init_regs[5] = SCRATCH_BASE
            work_regs = list(range(6, 32))
            for _ in range(rng.randint(30, 60)):
                p = rng.random()
                if p < 0.45:
                    words.append(_rand_alu_or_m_instr(rng, work_regs))
                elif p < 0.75:
                    # Aligned load from IN_BASE, OUT_BASE, or SCRATCH_BASE
                    base = rng.choice([3, 4, 5])
                    rd = rng.choice(work_regs)
                    op = rng.choice(["LB", "LBU", "LH", "LHU", "LW", "LWU", "LD"])
                    if op in ("LB", "LBU"):
                        off = rng.randint(0, 63)
                        words.append(LB(rd, base, off) if op == "LB" else LBU(rd, base, off))
                    elif op in ("LH", "LHU"):
                        off = rng.randrange(0, 64, 2)
                        words.append(LH(rd, base, off) if op == "LH" else LHU(rd, base, off))
                    elif op in ("LW", "LWU"):
                        off = rng.randrange(0, 64, 4)
                        words.append(LW(rd, base, off) if op == "LW" else LWU(rd, base, off))
                    else:
                        off = rng.randrange(0, 64, 8)
                        words.append(LD(rd, base, off))
                else:
                    # Aligned store to OUT_BASE or SCRATCH_BASE
                    base = rng.choice([4, 5])
                    rs2 = rng.choice(work_regs)
                    op = rng.choice(["SB", "SH", "SW", "SD"])
                    if op == "SB":
                        words.append(SB(base, rs2, rng.randint(0, 63)))
                    elif op == "SH":
                        words.append(SH(base, rs2, rng.randrange(0, 64, 2)))
                    elif op == "SW":
                        words.append(SW(base, rs2, rng.randrange(0, 64, 4)))
                    else:
                        words.append(SD(base, rs2, rng.randrange(0, 64, 8)))
            tests.append(TestCase(
                name=f"random_mem_{i:02d}",
                words=words,
                init_regs=init_regs,
                in_words=in_words,
                out_count=8,
            ))

        else:
            # Control-flow random program: bounded loop + forward conditional branches + JAL/JALR subroutine + RAM
            init_regs[3] = IN_BASE
            init_regs[4] = OUT_BASE
            init_regs[5] = rng.randint(4, 12)  # loop counter
            work_regs = list(range(6, 30))     # x30 = link for internal JAL, x31 = temp
            branch_fns = [BEQ, BNE, BLT, BGE, BLTU, BGEU]

            # Loop body at idx 0
            loop_body: List[int] = []
            for _ in range(rng.randint(5, 10)):
                if rng.random() < 0.25:
                    # Forward conditional branch skipping 2 ALU instructions
                    br = rng.choice(branch_fns)
                    r1, r2 = rng.choice(work_regs), rng.choice(work_regs)
                    loop_body.append(br(r1, r2, 12))
                    loop_body.append(_rand_alu_or_m_instr(rng, work_regs))
                    loop_body.append(_rand_alu_or_m_instr(rng, work_regs))
                else:
                    loop_body.append(_rand_alu_or_m_instr(rng, work_regs))
            # Store rolling accumulator to OUT_BASE + 8 * ((counter - 1) & 7)
            loop_body.extend([
                ADDI(5, 5, -1),
                ANDI(31, 5, 7),
                SLLI(31, 31, 3),
                ADD(31, 4, 31),
                SD(31, rng.choice(work_regs), 0),
            ])
            back_off = -4 * len(loop_body)
            loop_body.append(BNE(5, 0, back_off))
            words.extend(loop_body)

            # Call a small subroutine via JAL x30, return via JALR x0, x30, 0
            # Emit: jal x30, +8; jal x0, sub_end; <subroutine body>; jalr x0, x30, 0
            sub_body = [_rand_alu_or_m_instr(rng, work_regs) for _ in range(rng.randint(4, 8))]
            sub_body.append(SD(4, rng.choice(work_regs), 56))  # write out[7]
            sub_body.append(JALR(0, 30, 0))
            words.append(JAL(30, 8))                          # call sub_body
            words.append(JAL(0, 4 * (len(sub_body) + 1)))     # skip sub_body to RET
            words.extend(sub_body)

            tests.append(TestCase(
                name=f"random_ctrl_{i:02d}",
                words=words,
                init_regs=init_regs,
                in_words=in_words,
                out_count=8,
            ))

    return tests


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    runner_bin = repo_root / ".lake" / "build" / "bin" / "rv64_diff_runner"
    if not runner_bin.is_file():
        print(f"ERROR: missing runner binary at {runner_bin} (run `lake build rv64_diff_runner`)", file=sys.stderr)
        return 2

    t0 = time.monotonic()
    directed = build_directed_tests()
    randomized = build_random_tests(count=60, seed=0x5752454C41)

    missing_mnemonics = sorted(ALL_89_MNEMONICS - COVERED_MNEMONICS)
    if missing_mnemonics:
        print(f"ERROR: directed/random suite missed instructions: {missing_mnemonics}", file=sys.stderr)
        return 2

    negative_faults = build_negative_fault_tests()
    qemu_fault_total = sum(1 for ftc in negative_faults if ftc.qemu_must_trap)

    directed_passed = 0
    randomized_passed = 0
    cost_checked = 0
    cost_passed = 0
    fault_passed = 0
    qemu_fault_passed = 0
    lean_only_passed = 0
    lr_sc_passed = 0
    lr_sc_total = 0
    mismatches = 0

    with tempfile.TemporaryDirectory(prefix="wrela_diff_rv64_") as td:
        tmpdir = Path(td)
        for tc in directed:
            if tc.expected_cost is not None:
                cost_checked += 1
            errs = compare_testcase(tc, runner_bin, tmpdir)
            if errs:
                mismatches += 1
                print(f"FAIL [directed] {tc.name}:", file=sys.stderr)
                for e in errs:
                    print(f"  {e}", file=sys.stderr)
            else:
                directed_passed += 1
                if tc.expected_cost is not None:
                    cost_passed += 1

        for tc in randomized:
            errs = compare_testcase(tc, runner_bin, tmpdir)
            if errs:
                mismatches += 1
                print(f"FAIL [random]   {tc.name}:", file=sys.stderr)
                for e in errs:
                    print(f"  {e}", file=sys.stderr)
            else:
                randomized_passed += 1

        lr_sc_total, lr_sc_errs = run_qemu_lr_sc_invalidation_tests(runner_bin, tmpdir)
        if lr_sc_errs:
            mismatches += len(lr_sc_errs)
            for e in lr_sc_errs:
                print(f"FAIL [lr-sc]    {e}", file=sys.stderr)
        else:
            lr_sc_passed = lr_sc_total

        for ftc in negative_faults:
            errs = check_negative_fault(ftc, runner_bin, tmpdir)
            if errs:
                mismatches += 1
                print(f"FAIL [fault]    {ftc.name}:", file=sys.stderr)
                for e in errs:
                    print(f"  {e}", file=sys.stderr)
            else:
                fault_passed += 1
                if ftc.qemu_must_trap:
                    qemu_fault_passed += 1

    lean_only_total, lean_only_errs = run_lean_only_extension_checks(runner_bin)
    if lean_only_errs:
        mismatches += len(lean_only_errs)
        for e in lean_only_errs:
            print(f"FAIL [lean-ext] {e}", file=sys.stderr)
    else:
        lean_only_passed = lean_only_total

    elapsed = time.monotonic() - t0
    print(
        f"RV64IM+Zbb+RVV+A+Zkr differential oracle (Lean Wrela.Isa.Rv64 vs qemu-riscv64 -cpu {QEMU_CPU_FLAGS}):\n"
        f"  Instructions covered:  {len(COVERED_MNEMONICS)}/{len(ALL_89_MNEMONICS)} (62 RV64IM + 5 Zbb + 10 RVV + 12 A/FENCE/FENCE.TSO/Zkr)\n"
        f"  Full state compared:   x0..x31 (incl. x1), v0..v31 (both lanes), vl, vtype, vill, OUT RAM, full 64-bit SEED\n"
        f"  x0 rd-immutability:    {len(ALL_69_RD_MNEMONICS)}/{len(ALL_69_RD_MNEMONICS)} rd-writing instrs\n"
        f"  Directed tests:        {directed_passed}/{len(directed)} passed\n"
        f"  Per-axis CostVec:      {cost_passed}/{cost_checked} passed\n"
        f"  LR/SC inval vs QEMU:   {lr_sc_passed}/{lr_sc_total} passed\n"
        f"  Lean ext checks:       {lean_only_passed}/{lean_only_total} passed\n"
        f"  Randomized tests:      {randomized_passed}/{len(randomized)} passed\n"
        f"  Negative fault tests:  {fault_passed}/{len(negative_faults)} passed (live QEMU traps: {qemu_fault_passed}/{qemu_fault_total})\n"
        f"  Mismatches:            {mismatches}\n"
        f"  Elapsed:               {elapsed:.2f}s"
    )
    return 0 if mismatches == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
