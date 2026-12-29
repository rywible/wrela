#!/usr/bin/env python3
"""RV64IM assembler, binary emitter, static ELF64 builder, and live qemu-riscv64
runner for the Wrela domain/target proof realization suite (`cas_seed/domain_target_proofs/`).

All 32-bit instruction encodings match `WrelaCore.Isa.Rv64.encode` bit-for-bit, and
the static ELF64 layout matches `crates/wrela-gate/src/elf.rs` verbatim.
"""

from __future__ import annotations

import os
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

# ---------------------------------------------------------------------------
# Wrela Flat-Memory RV64IM ABI Constants (matching crates/wrela-gate/src/elf.rs)
# ---------------------------------------------------------------------------

ELF_HDR_VADDR = 0x3FFF_F000
ELF_HDR_SIZE = 0x0000_1000
RAM_BASE = 0x4000_0000
RAM_SIZE = 0x0001_0000
IN_BASE = 0x4000_0000
OUT_BASE = 0x4000_4000
EFFECT_BASE = 0x4000_6000
SCRATCH_BASE = 0x4000_8000
INIT_SP = 0x4000_FFF0
CODE_BASE = 0x8000_0000
START_ADDR = 0x8000_0FF0
HALT_ADDR = 0x8000_1000
BOOTSTRAP_ADDR = 0x8000_10F0
CODE_SEG_SIZE = 0x0000_2000

INIT_TABLE_FILE_OFF = 0x0800
INIT_RA_OFF = -0x800
INIT_SP_OFF = -0x7F8
INIT_A0_OFF = -0x7F0
INIT_A1_OFF = -0x7E8
INIT_A2_OFF = -0x7E0
INIT_A3_OFF = -0x7D8
INIT_A4_OFF = -0x7D0
INIT_A5_OFF = -0x7C8
INIT_A6_OFF = -0x7C0
INIT_A7_OFF = -0x7B8
INIT_OUT_BYTES_OFF = -0x7B0
INIT_EFF_BYTES_OFF = -0x7A8

RET_SAVE_A0_OFF = 0x0
RET_SAVE_A1_OFF = 0x8
RET_SAVE_A2_OFF = 0x10

MASK64 = (1 << 64) - 1

# ---------------------------------------------------------------------------
# Bit-Exact RV64IM Encoders (matching WrelaCore.Isa.Rv64.encode)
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
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"B-type imm out of range: {imm}"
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


def enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"J-type imm out of range: {imm}"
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


# Standard RV64IM mnemonics
def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLTU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x3, rd, 0x33)
def XOR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)
def MUL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13)
def SRAI(rd: int, rs1: int, shamt: int) -> int: return enc_i((0x10 << 6) | (shamt & 0x3F), rs1, 0x5, rd, 0x13)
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
# All 7 Verified v4 RV64IM Binaries
# ---------------------------------------------------------------------------


def build_graph_shortest_path_words() -> List[int]:
    """Branchless 4-node 6-edge weighted routing graph shortest-path (0 ~> 3).

    IN_BASE[0..5] = [w01, w02, w21, w13, w23, w03] (each < 2^60).
    Returns x10 = min(w03, min(min(w01, w02 + w21) + w13, w02 + w23)).
    """
    return [
        LD(5, 10, 0),       # 0:  x5  = w01
        LD(6, 10, 8),       # 1:  x6  = w02
        LD(7, 10, 16),      # 2:  x7  = w21
        LD(28, 10, 24),     # 3:  x28 = w13
        LD(29, 10, 32),     # 4:  x29 = w23
        LD(30, 10, 40),     # 5:  x30 = w03
        ADD(7, 6, 7),       # 6:  x7  = w02 + w21
        SLTU(31, 5, 7),     # 7:  x31 = (w01 < w02 + w21)
        SUB(31, 0, 31),     # 8:  x31 = mask
        XOR(5, 5, 7),       # 9:  x5  = w01 ^ (w02 + w21)
        AND(5, 5, 31),      # 10: x5 &= mask
        XOR(5, 7, 5),       # 11: x5  = d1 = min(w01, w02 + w21)
        ADD(5, 5, 28),      # 12: x5  = d1 + w13
        ADD(6, 6, 29),      # 13: x6  = w02 + w23
        SLTU(31, 5, 6),     # 14: x31 = (d1 + w13 < w02 + w23)
        SUB(31, 0, 31),     # 15: x31 = mask
        XOR(5, 5, 6),       # 16
        AND(5, 5, 31),      # 17
        XOR(5, 6, 5),       # 18: x5  = c12 = min(d1 + w13, w02 + w23)
        SLTU(31, 5, 30),    # 19: x31 = (c12 < w03)
        SUB(31, 0, 31),     # 20
        XOR(5, 5, 30),      # 21
        AND(5, 5, 31),      # 22
        XOR(10, 30, 5),     # 23: x10 = d3 = min(c12, w03)
        JALR(0, 1, 0),      # 24: return
    ]


def build_rle_encode_words() -> List[int]:
    """Forward canonical bounded-255 RLE encoder: IN_BASE[0..n-1] -> OUT_BASE[0..2*runs-1].

    Splits runs longer than 255 bytes (`1 <= run_len <= 255`) matching
    `specs/algorithms/rle_codec.wrela::canonical_runs`. Each output run is 2 words: [count, value].
    Returns x10 = num_runs. Total steps <= 11*n + 4 <= 24*n + 64.
    """
    return [
        BNE(11, 0, 12),     # 0:  if n != 0 goto 3
        ADDI(10, 0, 0),     # 1:  x10 = 0
        JALR(0, 1, 0),      # 2:  return 0
        SLLI(11, 11, 3),    # 3:  x11 = 8 * n
        ADD(11, 10, 11),    # 4:  in_end = IN_BASE + 8 * n
        LD(5, 10, 0),       # 5:  cur_val = arr[0]
        ADDI(6, 0, 1),      # 6:  cur_cnt = 1
        ADDI(7, 10, 8),     # 7:  in_ptr = IN_BASE + 8
        ADDI(28, 16, 0),    # 8:  out_ptr = OUT_BASE
        ADDI(30, 0, 0),     # 9:  num_runs = 0
        ADDI(31, 0, 255),   # 10: max_run = 255 (U8 run_len cap)
        BGEU(7, 11, 56),    # 11: if in_ptr >= in_end goto 25 (flush)
        LD(29, 7, 0),       # 12: v = mem[in_ptr]
        BNE(29, 5, 16),     # 13: if v != cur_val goto 17 (emit_run)
        BEQ(6, 31, 12),     # 14: if cur_cnt == 255 goto 17 (emit_run; split >255 runs!)
        ADDI(6, 6, 1),      # 15: cur_cnt += 1
        JAL(0, 28),         # 16: goto 23 (loop_next)
        SD(28, 6, 0),       # 17: mem[out_ptr] = cur_cnt
        SD(28, 5, 8),       # 18: mem[out_ptr + 8] = cur_val
        ADDI(28, 28, 16),   # 19: out_ptr += 16
        ADDI(30, 30, 1),    # 20: num_runs += 1
        ADDI(5, 29, 0),     # 21: cur_val = v
        ADDI(6, 0, 1),      # 22: cur_cnt = 1
        ADDI(7, 7, 8),      # 23: in_ptr += 8
        BLTU(7, 11, -48),   # 24: if in_ptr < in_end goto 12
        SD(28, 6, 0),       # 25: flush cur_cnt
        SD(28, 5, 8),       # 26: flush cur_val
        ADDI(10, 30, 1),    # 27: x10 = num_runs + 1
        JALR(0, 1, 0),      # 28: return
    ]


def build_rle_decode_words() -> List[int]:
    """Inverse RLE decoder: IN_BASE[0..2*runs-1] -> OUT_BASE[0..total-1].

    x11 = 2 * num_runs. Returns x10 = total_bytes expanded.
    """
    return [
        SLLI(11, 11, 3),    # 0:  x11 = 8 * (2 * runs)
        ADD(11, 10, 11),    # 1:  in_end = IN_BASE + 16 * runs
        ADDI(7, 10, 0),     # 2:  in_ptr = IN_BASE
        ADDI(28, 16, 0),    # 3:  out_ptr = OUT_BASE
        ADDI(30, 0, 0),     # 4:  total = 0
        BGEU(7, 11, 44),    # 5:  if in_ptr >= in_end goto 16 (done)
        LD(5, 7, 0),        # 6:  cnt = mem[in_ptr]
        LD(6, 7, 8),        # 7:  val = mem[in_ptr + 8]
        ADDI(7, 7, 16),     # 8:  in_ptr += 16
        BEQ(5, 0, 24),      # 9:  if cnt == 0 goto 15
        SD(28, 6, 0),       # 10: mem[out_ptr] = val
        ADDI(28, 28, 8),    # 11: out_ptr += 8
        ADDI(30, 30, 1),    # 12: total += 1
        ADDI(5, 5, -1),     # 13: cnt -= 1
        BNE(5, 0, -16),     # 14: if cnt != 0 goto 10
        BLTU(7, 11, -36),   # 15: if in_ptr < in_end goto 6
        ADDI(10, 30, 0),    # 16: x10 = total
        JALR(0, 1, 0),      # 17: return
    ]


def build_fixed_sqrt_words() -> List[int]:
    """Float-free exact Fixed<65536> binary square root.

    IN_BASE[0] = x (0 <= x <= 65536000000 < 2^36).
    Computes r = floor(sqrt(x * 65536)) in 26 bit-by-bit iterations.
    Returns x10 = r.
    """
    return [
        LD(5, 10, 0),       # 0:  x5 = x
        SLLI(5, 5, 16),     # 1:  x5 = n = x << 16
        ADDI(6, 0, 0),      # 2:  x6 = r = 0
        ADDI(7, 0, 1),      # 3:  x7 = 1
        SLLI(7, 7, 25),     # 4:  x7 = bit = 1 << 25
        ADD(28, 6, 7),      # 5:  x28 = cand = r + bit
        MUL(29, 28, 28),    # 6:  x29 = sq = cand * cand
        BLTU(5, 29, 8),     # 7:  if n < sq goto 9
        ADDI(6, 28, 0),     # 8:  r = cand
        SRLI(7, 7, 1),      # 9:  bit >>= 1
        BNE(7, 0, -20),     # 10: if bit != 0 goto 5
        ADDI(10, 6, 0),     # 11: x10 = r
        JALR(0, 1, 0),      # 12: return
    ]


def build_self_stab_counter_words() -> List[int]:
    """Self-stabilizing 4-word machine (`recover within 2 steps`) with XOR-fold parity
    and exact `EFFECT_BASE` effect emission matching `specs/machines/self_stab_counter.wrela`.

    Machine ABI:
      IN_BASE[0..3] = [count, mirror, parity, clean]
      x12 = cmd (0=scrub, 1=increment, 2=reset; else reject)
      OUT_BASE[0..3] = postState
      EFFECT_BASE[0] = [tag, arg0, arg1, arg2]:
        tag 0 = fault_detected(old_count, old_mirror)  when scrub repairs !valid_now
        tag 1 = fault_repaired(count)                  when scrub promotes valid_now & clean != 1
      x10 = status (0=ok, 1=reject), x11 = reply, x12 = eff_count (0 or 1).
    Every execution path finishes in <= 60 steps (budget steps <= 96, budget effects <= 1).
    """
    words: List[int] = []
    labels: Dict[str, int] = {}
    fixups: List[Tuple[int, str, int, int, str]] = []

    def lbl(name: str) -> None:
        labels[name] = len(words)

    def emit(w: int) -> None:
        words.append(w)

    def br(kind: str, r1: int, r2: int, target: str) -> None:
        fixups.append((len(words), kind, r1, r2, target))
        words.append(0)

    def jal(rd: int, target: str) -> None:
        fixups.append((len(words), "JAL", rd, 0, target))
        words.append(0)

    # Load 4-word state: x5=count, x6=mirror, x7=parity, x28=clean
    emit(LD(5, 10, 0))          # 0
    emit(LD(6, 10, 8))          # 1
    emit(LD(7, 10, 16))         # 2
    emit(LD(28, 10, 24))        # 3
    br("BNE", 12, 0, "cmd_not_0")  # 4

    # cmd == 0: scrub()
    emit(ADDI(29, 5, 0))        # 5
    jal(3, "calc_parity")       # 6: x29 = bitParity64(count)
    emit(ADDI(30, 0, 1000))     # 7: MAX_COUNT = 1000
    br("BLTU", 30, 5, "repair_clamp")  # 8: count > 1000
    br("BNE", 5, 6, "repair_keep")     # 9: count != mirror
    br("BNE", 7, 29, "repair_keep")    # 10: parity != bitParity64(count)
    # valid_now == true: check clean == 1
    emit(ADDI(31, 0, 1))        # 11
    br("BNE", 28, 31, "emit_repaired")  # 12: if clean != 1 -> promote & emit fault_repaired
    # valid_now && clean == 1 -> no-op ok(count), 0 effects
    emit(SD(16, 5, 0))          # 13
    emit(SD(16, 5, 8))          # 14
    emit(SD(16, 29, 16))        # 15
    emit(SD(16, 31, 24))        # 16
    emit(ADDI(10, 0, 0))        # 17
    emit(ADDI(11, 5, 0))        # 18
    emit(ADDI(12, 0, 0))        # 19
    emit(JALR(0, 1, 0))         # 20

    lbl("emit_repaired")
    # valid_now && clean != 1 -> set clean = 1, emit fault_repaired(count) (tag=1, arg0=count)
    emit(SD(17, 31, 0))         # tag = 1 (fault_repaired)
    emit(SD(17, 5, 8))          # arg0 = count
    emit(SD(17, 0, 16))         # arg1 = 0
    emit(SD(17, 0, 24))         # arg2 = 0
    emit(SD(16, 5, 0))
    emit(SD(16, 5, 8))
    emit(SD(16, 29, 16))
    emit(SD(16, 31, 24))        # clean = 1
    emit(ADDI(10, 0, 0))
    emit(ADDI(11, 5, 0))
    emit(ADDI(12, 0, 1))        # 1 effect
    emit(JALR(0, 1, 0))

    lbl("repair_clamp")
    emit(ADDI(31, 5, 0))        # save old_count in x31
    emit(ADDI(5, 0, 1000))      # clamped = 1000
    emit(ADDI(29, 0, 0))        # bitParity64(1000) = 0
    jal(0, "emit_detected")

    lbl("repair_keep")
    emit(ADDI(31, 5, 0))        # save old_count in x31
    lbl("emit_detected")
    # !valid_now -> emit fault_detected(old_count, old_mirror) (tag=0, arg0=x31, arg1=x6)
    emit(SD(17, 0, 0))          # tag = 0 (fault_detected)
    emit(SD(17, 31, 8))         # arg0 = old_count
    emit(SD(17, 6, 16))         # arg1 = old_mirror
    emit(SD(17, 0, 24))         # arg2 = 0
    emit(SD(16, 5, 0))
    emit(SD(16, 5, 8))
    emit(SD(16, 29, 16))
    emit(SD(16, 0, 24))         # clean = 0 (step 1 of 2-step recovery)
    emit(ADDI(10, 0, 0))
    emit(ADDI(11, 5, 0))
    emit(ADDI(12, 0, 1))        # 1 effect
    emit(JALR(0, 1, 0))

    # cmd != 0
    lbl("cmd_not_0")
    emit(ADDI(31, 0, 1))
    br("BNE", 12, 31, "check_cmd2")

    # cmd == 1: increment()
    br("BNE", 28, 31, "reject") # require clean == 1
    emit(ADDI(30, 0, 1000))
    br("BGEU", 5, 30, "reject") # require count < 1000
    br("BNE", 5, 6, "reject")   # require count == mirror
    emit(ADDI(29, 5, 0))
    jal(3, "calc_parity")
    br("BNE", 7, 29, "reject")  # require parity == bitParity64(count)
    emit(ADDI(5, 5, 1))         # next_val = count + 1
    emit(ADDI(29, 5, 0))
    jal(3, "calc_parity")       # x29 = bitParity64(next_val)
    emit(ADDI(28, 0, 1))
    emit(SD(16, 5, 0))
    emit(SD(16, 5, 8))
    emit(SD(16, 29, 16))
    emit(SD(16, 28, 24))
    emit(ADDI(10, 0, 0))
    emit(ADDI(11, 5, 0))
    emit(ADDI(12, 0, 0))
    emit(JALR(0, 1, 0))

    lbl("check_cmd2")
    emit(ADDI(31, 0, 2))
    br("BNE", 12, 31, "reject")
    # cmd == 2: reset()
    emit(ADDI(28, 0, 1))
    emit(SD(16, 0, 0))
    emit(SD(16, 0, 8))
    emit(SD(16, 0, 16))
    emit(SD(16, 28, 24))
    emit(ADDI(10, 0, 0))
    emit(ADDI(11, 0, 0))
    emit(ADDI(12, 0, 0))
    emit(JALR(0, 1, 0))

    lbl("reject")
    emit(SD(16, 5, 0))
    emit(SD(16, 6, 8))
    emit(SD(16, 7, 16))
    emit(SD(16, 28, 24))
    emit(ADDI(10, 0, 1))
    emit(ADDI(11, 0, 0))
    emit(ADDI(12, 0, 0))
    emit(JALR(0, 1, 0))

    # Leaf helper: x29 := bitParity64(x29), clobbers x31, returns via x3
    lbl("calc_parity")
    emit(SRLI(31, 29, 32))
    emit(XOR(29, 29, 31))
    emit(SRLI(31, 29, 16))
    emit(XOR(29, 29, 31))
    emit(SRLI(31, 29, 8))
    emit(XOR(29, 29, 31))
    emit(SRLI(31, 29, 4))
    emit(XOR(29, 29, 31))
    emit(SRLI(31, 29, 2))
    emit(XOR(29, 29, 31))
    emit(SRLI(31, 29, 1))
    emit(XOR(29, 29, 31))
    emit(ANDI(29, 29, 1))
    emit(JALR(0, 3, 0))

    for idx, kind, r1, r2, target in fixups:
        delta = (labels[target] - idx) * 4
        if kind == "BNE":
            words[idx] = BNE(r1, r2, delta)
        elif kind == "BLTU":
            words[idx] = BLTU(r1, r2, delta)
        elif kind == "BGEU":
            words[idx] = BGEU(r1, r2, delta)
        elif kind == "JAL":
            words[idx] = JAL(r1, delta)
        else:
            raise AssertionError(kind)
    return words


def build_session_escrow_words() -> List[int]:
    """Three-party multiparty session protocol machine matching `specs/machines/session_escrow.wrela`.

    Machine ABI:
      IN_BASE[0..5] = [phase, buyer_bal, seller_bal, escrow_bal, item_digest, deadline]
        phase: 0=Init, 1=Funded, 2=Shipped, 3=Disputed, 4=Released, 5=Refunded
      x12 = cmd:
        0 = fund(amount=a0, ttl=a1)
        1 = ship(digest=a0)
        2 = confirm_delivery()
        3 = timeout_refund(now=a0)
        4 = open_dispute()
        5 = arbitrate(award_seller=a0)
      EFFECT_BASE[0] = [tag, arg0, arg1, arg2]:
        tag 0 = escrow_locked(amount, ttl)
        tag 1 = shipment_posted(item_digest)
        tag 2 = escrow_settled(recipient_role, amount)  [0=Buyer, 1=Seller]
      OUT_BASE[0..5] = postState
      x10 = status (0=ok, 1=reject), x11 = reply, x12 = eff_count (0 or 1).
    Every path completes in <= 38 steps (budget steps <= 256, budget effects <= 2).
    """
    words: List[int] = []
    labels: Dict[str, int] = {}
    fixups: List[Tuple[int, str, int, int, str]] = []

    def lbl(name: str) -> None:
        labels[name] = len(words)

    def emit(w: int) -> None:
        words.append(w)

    def br(kind: str, r1: int, r2: int, target: str) -> None:
        fixups.append((len(words), kind, r1, r2, target))
        words.append(0)

    def jal(rd: int, target: str) -> None:
        fixups.append((len(words), "JAL", rd, 0, target))
        words.append(0)

    # Load 6-word state: x5=phase, x6=buyer_bal, x7=seller_bal, x28=escrow_bal, x29=item_digest, x30=deadline
    emit(LD(5, 10, 0))
    emit(LD(6, 10, 8))
    emit(LD(7, 10, 16))
    emit(LD(28, 10, 24))
    emit(LD(29, 10, 32))
    emit(LD(30, 10, 40))

    # Dispatch cmd == 0: fund(amount=x13, ttl=x14)
    br("BNE", 12, 0, "cmd_check_1")
    br("BNE", 5, 0, "reject")          # when phase == Init (0)
    br("BEQ", 13, 0, "reject")         # require amount > 0
    br("BLTU", 6, 13, "reject")        # require amount <= buyer_bal
    br("BEQ", 14, 0, "reject")         # require ttl > 0
    emit(ADDI(31, 0, -1))              # 0xffffffffffffffff (u64::MAX)
    br("BEQ", 14, 31, "reject")        # require ttl < u64::MAX
    emit(SUB(6, 6, 13))                # next buyer_bal = buyer_bal - amount
    emit(ADDI(28, 13, 0))              # next escrow_bal = amount
    emit(ADDI(30, 14, 0))              # next deadline = ttl
    emit(ADDI(5, 0, 1))                # next phase = Funded (1)
    emit(SD(17, 0, 0))                 # effect tag = 0 (escrow_locked)
    emit(SD(17, 13, 8))                # arg0 = amount
    emit(SD(17, 14, 16))               # arg1 = ttl
    emit(SD(17, 0, 24))                # arg2 = 0
    emit(ADDI(8, 0, 0))                # reply = 0
    emit(ADDI(9, 0, 1))                # eff_count = 1
    jal(0, "ok_ret")

    # cmd == 1: ship(digest=x13)
    lbl("cmd_check_1")
    emit(ADDI(31, 0, 1))
    br("BNE", 12, 31, "cmd_check_2")
    br("BNE", 5, 31, "reject")         # when phase == Funded (1)
    br("BEQ", 13, 0, "reject")         # require digest != 0
    emit(ADDI(29, 13, 0))              # next item_digest = digest
    emit(ADDI(5, 0, 2))                # next phase = Shipped (2)
    emit(SD(17, 31, 0))                # effect tag = 1 (shipment_posted)
    emit(SD(17, 13, 8))                # arg0 = digest
    emit(SD(17, 0, 16))                # arg1 = 0
    emit(SD(17, 0, 24))                # arg2 = 0
    emit(ADDI(8, 0, 0))                # reply = 0
    emit(ADDI(9, 0, 1))                # eff_count = 1
    jal(0, "ok_ret")

    # cmd == 2: confirm_delivery()
    lbl("cmd_check_2")
    emit(ADDI(31, 0, 2))
    br("BNE", 12, 31, "cmd_check_3")
    br("BNE", 5, 31, "reject")         # when phase == Shipped (2)
    emit(ADDI(8, 28, 0))               # payout = escrow_bal
    emit(ADD(7, 7, 8))                 # next seller_bal = seller_bal + payout
    emit(ADDI(28, 0, 0))               # next escrow_bal = 0
    emit(ADDI(5, 0, 4))                # next phase = Released (4)
    emit(ADDI(9, 0, 1))                # recipient_role = 1 (Seller) & eff_count = 1
    emit(SD(17, 31, 0))                # effect tag = 2 (escrow_settled)
    emit(SD(17, 9, 8))                 # arg0 = 1 (Seller)
    emit(SD(17, 8, 16))                # arg1 = payout
    emit(SD(17, 0, 24))                # arg2 = 0
    jal(0, "ok_ret")

    # cmd == 3: timeout_refund(now=x13)
    lbl("cmd_check_3")
    emit(ADDI(31, 0, 3))
    br("BNE", 12, 31, "cmd_check_4")
    emit(ADDI(31, 0, 1))
    br("BNE", 5, 31, "reject")         # when phase == Funded (1)
    br("BLTU", 13, 30, "reject")       # require now >= deadline
    emit(ADDI(8, 28, 0))               # refund_amt = escrow_bal
    emit(ADD(6, 6, 8))                 # next buyer_bal = buyer_bal + refund_amt
    emit(ADDI(28, 0, 0))               # next escrow_bal = 0
    emit(ADDI(5, 0, 5))                # next phase = Refunded (5)
    emit(ADDI(31, 0, 2))               # tag = 2 (escrow_settled)
    emit(SD(17, 31, 0))                # effect tag = 2
    emit(SD(17, 0, 8))                 # arg0 = 0 (Buyer)
    emit(SD(17, 8, 16))                # arg1 = refund_amt
    emit(SD(17, 0, 24))                # arg2 = 0
    emit(ADDI(9, 0, 1))                # eff_count = 1
    jal(0, "ok_ret")

    # cmd == 4: open_dispute()
    lbl("cmd_check_4")
    emit(ADDI(31, 0, 4))
    br("BNE", 12, 31, "cmd_check_5")
    emit(ADDI(31, 0, 2))
    br("BNE", 5, 31, "reject")         # when phase == Shipped (2)
    emit(ADDI(5, 0, 3))                # next phase = Disputed (3)
    emit(ADDI(8, 0, 0))                # reply = 0
    emit(ADDI(9, 0, 0))                # eff_count = 0
    jal(0, "ok_ret")

    # cmd == 5: arbitrate(award_seller=x13)
    lbl("cmd_check_5")
    emit(ADDI(31, 0, 5))
    br("BNE", 12, 31, "reject")
    emit(ADDI(31, 0, 3))
    br("BNE", 5, 31, "reject")         # when phase == Disputed (3)
    emit(ADDI(8, 28, 0))               # amt = escrow_bal
    emit(ADDI(28, 0, 0))               # next escrow_bal = 0
    emit(ADDI(31, 0, 2))               # tag = 2 (escrow_settled)
    emit(ADDI(9, 0, 1))                # eff_count = 1
    br("BEQ", 13, 0, "arb_buyer")
    # award_seller != 0 -> Released to Seller
    emit(ADD(7, 7, 8))                 # next seller_bal = seller_bal + amt
    emit(ADDI(5, 0, 4))                # next phase = Released (4)
    emit(SD(17, 31, 0))                # tag = 2
    emit(SD(17, 9, 8))                 # arg0 = 1 (Seller)
    emit(SD(17, 8, 16))                # arg1 = amt
    emit(SD(17, 0, 24))                # arg2 = 0
    jal(0, "ok_ret")

    lbl("arb_buyer")
    # award_seller == 0 -> Refunded to Buyer
    emit(ADD(6, 6, 8))                 # next buyer_bal = buyer_bal + amt
    emit(ADDI(5, 0, 5))                # next phase = Refunded (5)
    emit(SD(17, 31, 0))                # tag = 2
    emit(SD(17, 0, 8))                 # arg0 = 0 (Buyer)
    emit(SD(17, 8, 16))                # arg1 = amt
    emit(SD(17, 0, 24))                # arg2 = 0
    # fall through to ok_ret

    lbl("ok_ret")
    emit(SD(16, 5, 0))
    emit(SD(16, 6, 8))
    emit(SD(16, 7, 16))
    emit(SD(16, 28, 24))
    emit(SD(16, 29, 32))
    emit(SD(16, 30, 40))
    emit(ADDI(10, 0, 0))               # status = 0 (ok)
    emit(ADDI(11, 8, 0))               # reply = x8
    emit(ADDI(12, 9, 0))               # eff_count = x9
    emit(JALR(0, 1, 0))

    lbl("reject")
    emit(SD(16, 5, 0))
    emit(SD(16, 6, 8))
    emit(SD(16, 7, 16))
    emit(SD(16, 28, 24))
    emit(SD(16, 29, 32))
    emit(SD(16, 30, 40))
    emit(ADDI(10, 0, 1))               # status = 1 (reject)
    emit(ADDI(11, 0, 0))               # reply = 0
    emit(ADDI(12, 0, 0))               # eff_count = 0
    emit(JALR(0, 1, 0))

    for idx, kind, r1, r2, target in fixups:
        delta = (labels[target] - idx) * 4
        if kind == "BEQ":
            words[idx] = BEQ(r1, r2, delta)
        elif kind == "BNE":
            words[idx] = BNE(r1, r2, delta)
        elif kind == "BLTU":
            words[idx] = BLTU(r1, r2, delta)
        elif kind == "BGEU":
            words[idx] = BGEU(r1, r2, delta)
        elif kind == "JAL":
            words[idx] = JAL(r1, delta)
        else:
            raise AssertionError(kind)
    return words


def build_optics_pbr_cel_words() -> List[int]:
    """Float-free Q16 fixed-point PBR BRDF + Cel quantization + silhouette pixel shader.

    IN_BASE[0..5] = [rho_d, rho_s, cosThetaI, cosThetaH, L_in, absNdotV] in Fixed<65536>.
    OUT_BASE[0..2] = [L_out, cel_lvl, pixel]. Returns x10 = pixel.
    """
    return [
        LD(5, 10, 0),       # 0:  rho_d
        LD(6, 10, 8),       # 1:  rho_s
        LD(7, 10, 16),      # 2:  cosI
        LD(28, 10, 24),     # 3:  cosH
        LD(29, 10, 32),     # 4:  L_in
        LD(30, 10, 40),     # 5:  absNdotV
        MUL(28, 28, 28),    # 6:  cosH^2
        SRLI(28, 28, 16),   # 7:  spec_pow = (cosH^2) >> 16
        MUL(6, 6, 28),      # 8:  rho_s * spec_pow
        SRLI(6, 6, 16),     # 9:  spec_term
        ADD(5, 5, 6),       # 10: rho_d + spec_term
        MUL(5, 5, 7),       # 11: (rho_d + spec_term) * cosI
        SRLI(5, 5, 16),     # 12: brdf
        MUL(5, 5, 29),      # 13: brdf * L_in
        SRLI(5, 5, 16),     # 14: L_out
        SD(16, 5, 0),       # 15: OUT_BASE[0] = L_out
        LUI(31, 4),         # 16: thresh1 = 16384
        BLTU(31, 5, 12),    # 17: if 16384 < L_out goto 20
        LUI(6, 2),          # 18: cel_lvl = 8192
        JAL(0, 40),         # 19: goto 29
        LUI(31, 8),         # 20: thresh2 = 32768
        BLTU(31, 5, 12),    # 21: if 32768 < L_out goto 24
        LUI(6, 6),          # 22: cel_lvl = 24576
        JAL(0, 24),         # 23: goto 29
        LUI(31, 12),        # 24: thresh3 = 49152
        BLTU(31, 5, 12),    # 25: if 49152 < L_out goto 28
        LUI(6, 10),         # 26: cel_lvl = 40960
        JAL(0, 8),          # 27: goto 29
        LUI(6, 16),         # 28: cel_lvl = 65536
        SD(16, 6, 8),       # 29: OUT_BASE[1] = cel_lvl
        LUI(31, 4),         # 30: edge_thresh = 16384
        BLTU(31, 30, 8),    # 31: if 16384 < absNdotV goto 33
        ADDI(6, 0, 0),      # 32: pixel = 0 (silhouette outline)
        SD(16, 6, 16),      # 33: OUT_BASE[2] = pixel
        ADDI(10, 6, 0),     # 34: x10 = pixel
        JALR(0, 1, 0),      # 35: return
    ]


def build_acoustics_wave_words() -> List[int]:
    """Float-free signed I64 1D CFL-stable wave step (N=6 interior nodes, c=1/2).

    IN_BASE[0..7] = u[0..7], IN_BASE[8..15] = v[0..7].
    OUT_BASE[0..7] = w[0..7] with w[0]=w[7]=0 and
      w[i] = 2*u[i] - v[i] + ((u[i-1] + u[i+1] - 2*u[i]) >>>_arith 2).
    Returns x10 = w[4] (pickup node).
    """
    return [
        SD(16, 0, 0),       # 0:  w[0] = 0
        SD(16, 0, 56),      # 1:  w[7] = 0
        ADDI(5, 0, 8),      # 2:  i_off = 8
        ADDI(6, 0, 56),     # 3:  end_off = 56
        ADD(7, 10, 5),      # 4:  ptr_u = IN_BASE + i_off
        LD(28, 7, -8),      # 5:  u[i - 1]
        LD(29, 7, 0),       # 6:  u[i]
        LD(30, 7, 8),       # 7:  u[i + 1]
        LD(31, 7, 64),      # 8:  v[i]
        ADD(7, 29, 29),     # 9:  2 * u[i]
        ADD(28, 28, 30),    # 10: u[i - 1] + u[i + 1]
        SUB(28, 28, 7),     # 11: lap = u[i - 1] + u[i + 1] - 2*u[i]
        SRAI(28, 28, 2),    # 12: lap >>>_arith 2  (c^2 = 1/4, CFL c = 1/2 <= 1)
        SUB(7, 7, 31),      # 13: 2 * u[i] - v[i]
        ADD(7, 7, 28),      # 14: w[i]
        ADD(28, 16, 5),     # 15: ptr_w = OUT_BASE + i_off
        SD(28, 7, 0),       # 16: OUT_BASE[i] = w[i]
        ADDI(5, 5, 8),      # 17: i_off += 8
        BLTU(5, 6, -56),    # 18: if i_off < 56 goto 4
        LD(10, 16, 32),     # 19: x10 = w[4]
        JALR(0, 1, 0),      # 20: return
    ]


ALL_BINARIES: Dict[str, List[int]] = {
    "graph_shortest_path": build_graph_shortest_path_words(),
    "rle_encode": build_rle_encode_words(),
    "rle_decode": build_rle_decode_words(),
    "fixed_sqrt": build_fixed_sqrt_words(),
    "self_stab_counter": build_self_stab_counter_words(),
    "session_escrow": build_session_escrow_words(),
    "optics_pbr_cel": build_optics_pbr_cel_words(),
    "acoustics_wave": build_acoustics_wave_words(),
}


def words_to_bytes(words: Sequence[int]) -> bytes:
    for idx, w in enumerate(words):
        if (w & 0x7F) == 0x73:
            raise ValueError(f"forbidden SYSTEM opcode 0x73 at word {idx}: {w:#010x}")
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def bytes_to_words(raw: bytes) -> List[int]:
    if len(raw) == 0 or len(raw) % 4 != 0:
        raise ValueError(f"invalid RV64IM binary size: {len(raw)} bytes")
    words = [struct.unpack_from("<I", raw, off)[0] for off in range(0, len(raw), 4)]
    for idx, w in enumerate(words):
        if (w & 0x7F) == 0x73:
            raise ValueError(f"forbidden SYSTEM opcode 0x73 at word {idx}: {w:#010x}")
    return words


def emit_all_bins(bins_dir: Path) -> None:
    bins_dir.mkdir(parents=True, exist_ok=True)
    for name, words in ALL_BINARIES.items():
        (bins_dir / f"{name}.bin").write_bytes(words_to_bytes(words))


# ---------------------------------------------------------------------------
# Static ELF64 Builder & Live qemu-riscv64 Executor (matches elf.rs)
# ---------------------------------------------------------------------------

STUB_ECALL = 0x0000_0073


def _write_phdr(buf: bytearray, off: int, flags: int, p_off: int, vaddr: int, size: int) -> None:
    struct.pack_into("<IIQQQQQQ", buf, off, 1, flags, p_off, vaddr, vaddr, size, size, 0x1000)


def build_static_elf64(
    words: Sequence[int],
    input_words: Sequence[int],
    *,
    mode: str,
    meta_args: Sequence[int] = (),
    out_words: int = 0,
    out_is_array: bool = False,
    cmd: int = 0,
    args: Tuple[int, int, int] = (0, 0, 0),
    max_effects: int = 0,
) -> bytes:
    code_file_off = ELF_HDR_SIZE + RAM_SIZE
    image = bytearray(code_file_off + CODE_SEG_SIZE)

    # ELF64 header
    image[0:4] = b"\x7fELF"
    image[4] = 2  # ELFCLASS64
    image[5] = 1  # ELFDATA2LSB
    image[6] = 1  # EV_CURRENT
    struct.pack_into("<HHIQQQIHHHHHH", image, 16,
                     2, 243, 1, START_ADDR, 64, 0, 0, 64, 56, 3, 0, 0, 0)

    _write_phdr(image, 64, 4, 0, ELF_HDR_VADDR, ELF_HDR_SIZE)
    _write_phdr(image, 64 + 56, 6, ELF_HDR_SIZE, RAM_BASE, RAM_SIZE)
    _write_phdr(image, 64 + 112, 5, code_file_off, CODE_BASE, CODE_SEG_SIZE)

    if mode == "pure":
        ma = list(meta_args) + [0] * max(0, 5 - len(meta_args))
        a1, a2, a3, a4, a5 = ma[:5]
        a6, a7 = OUT_BASE, 0
        out_bytes = out_words * 8 if out_is_array else 0
        eff_bytes = 0
    elif mode == "machine":
        a1 = len(input_words)
        a2 = cmd
        a3, a4, a5 = args
        a6, a7 = OUT_BASE, EFFECT_BASE
        out_bytes = out_words * 8
        eff_bytes = max_effects * 32
    else:
        raise ValueError(f"unknown mode: {mode}")

    init_regs = [
        HALT_ADDR, INIT_SP, IN_BASE, a1, a2, a3, a4, a5, a6, a7, out_bytes, eff_bytes,
    ]
    for idx, val in enumerate(init_regs):
        struct.pack_into("<Q", image, INIT_TABLE_FILE_OFF + idx * 8, val & MASK64)

    for idx, val in enumerate(input_words):
        struct.pack_into("<Q", image, ELF_HDR_SIZE + idx * 8, val & MASK64)

    for idx, w in enumerate(words):
        struct.pack_into("<I", image, code_file_off + idx * 4, w & 0xFFFFFFFF)

    # _start at START_ADDR -> jump to BOOTSTRAP_ADDR
    start_off = code_file_off + (START_ADDR - CODE_BASE)
    struct.pack_into("<I", image, start_off, JAL(0, BOOTSTRAP_ADDR - START_ADDR))

    # Halt trampoline at HALT_ADDR
    halt_stub: List[int] = [
        LUI(5, RAM_BASE >> 12),
        SD(5, 10, RET_SAVE_A0_OFF),
        SD(5, 11, RET_SAVE_A1_OFF),
        SD(5, 12, RET_SAVE_A2_OFF),
    ]
    if mode == "pure":
        halt_stub.extend([
            ADDI(10, 0, 1),
            ADDI(11, 5, RET_SAVE_A0_OFF),
            ADDI(12, 0, 8),
            ADDI(17, 0, 64),
            STUB_ECALL,
        ])
        if out_is_array and out_words > 0:
            halt_stub.extend([
                LUI(5, RAM_BASE >> 12),
                ADDI(10, 0, 1),
                LUI(11, OUT_BASE >> 12),
                LD(12, 5, INIT_OUT_BYTES_OFF),
                ADDI(17, 0, 64),
                STUB_ECALL,
            ])
    else:
        halt_stub.extend([
            ADDI(10, 0, 1),
            ADDI(11, 5, RET_SAVE_A0_OFF),
            ADDI(12, 0, 24),
            ADDI(17, 0, 64),
            STUB_ECALL,
        ])
        if out_words > 0:
            halt_stub.extend([
                LUI(5, RAM_BASE >> 12),
                ADDI(10, 0, 1),
                LUI(11, OUT_BASE >> 12),
                LD(12, 5, INIT_OUT_BYTES_OFF),
                ADDI(17, 0, 64),
                STUB_ECALL,
            ])
        if max_effects > 0:
            halt_stub.extend([
                LUI(5, RAM_BASE >> 12),
                ADDI(10, 0, 1),
                LUI(11, EFFECT_BASE >> 12),
                LD(12, 5, INIT_EFF_BYTES_OFF),
                ADDI(17, 0, 64),
                STUB_ECALL,
            ])
    halt_stub.extend([ADDI(10, 0, 0), ADDI(17, 0, 93), STUB_ECALL])
    halt_off = code_file_off + (HALT_ADDR - CODE_BASE)
    for idx, w in enumerate(halt_stub):
        struct.pack_into("<I", image, halt_off + idx * 4, w & 0xFFFFFFFF)

    # Bootstrap stub at BOOTSTRAP_ADDR
    boot_stub: List[int] = []
    for reg in range(3, 10):
        boot_stub.append(ADDI(reg, 0, 0))
    for reg in range(18, 32):
        boot_stub.append(ADDI(reg, 0, 0))
    boot_stub.extend([
        LUI(5, RAM_BASE >> 12),
        LD(1, 5, INIT_RA_OFF),
        LD(2, 5, INIT_SP_OFF),
        LD(10, 5, INIT_A0_OFF),
        LD(11, 5, INIT_A1_OFF),
        LD(12, 5, INIT_A2_OFF),
        LD(13, 5, INIT_A3_OFF),
        LD(14, 5, INIT_A4_OFF),
        LD(15, 5, INIT_A5_OFF),
        LD(16, 5, INIT_A6_OFF),
        LD(17, 5, INIT_A7_OFF),
        ADDI(5, 0, 0),
    ])
    cur_pc = BOOTSTRAP_ADDR + len(boot_stub) * 4
    boot_stub.append(JAL(0, CODE_BASE - cur_pc))
    boot_off = code_file_off + (BOOTSTRAP_ADDR - CODE_BASE)
    for idx, w in enumerate(boot_stub):
        struct.pack_into("<I", image, boot_off + idx * 4, w & 0xFFFFFFFF)

    return bytes(image)


def _exec_elf_qemu(elf_bytes: bytes, timeout_s: float = 10.0) -> bytes:
    qemu_bin = shutil.which("qemu-riscv64")
    if not qemu_bin:
        raise RuntimeError("qemu-riscv64 not found on PATH")
    bwrap_bin = shutil.which("bwrap")
    if not bwrap_bin:
        raise RuntimeError("bwrap not found on PATH")

    with tempfile.NamedTemporaryFile(prefix="wrela_v4v5_", suffix=".elf", delete=False) as tf:
        tf.write(elf_bytes)
        tmp_path = tf.name
    try:
        os.chmod(tmp_path, 0o700)
        cmd = [
            bwrap_bin,
            "--ro-bind", "/", "/",
            "--tmpfs", "/home",
            "--tmpfs", "/root",
            "--tmpfs", "/run",
            "--tmpfs", "/var",
            "--tmpfs", "/tmp",
            "--dev", "/dev",
            "--proc", "/proc",
            "--clearenv",
            "--ro-bind", tmp_path, tmp_path,
            "--setenv", "PATH", "/usr/bin:/bin",
            "--unshare-all",
            "--new-session",
            "--die-with-parent",
            "--",
            qemu_bin,
            tmp_path,
        ]
        proc = subprocess.run(
            cmd,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"qemu-riscv64 failed (rc={proc.returncode}): "
                f"{proc.stderr.decode('utf-8', errors='replace')}"
            )
        return proc.stdout
    finally:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass


def run_pure_qemu(
    words: Sequence[int],
    input_words: Sequence[int],
    out_words: int = 0,
    out_is_array: bool = False,
) -> Tuple[int, List[int]]:
    elf = build_static_elf64(
        words,
        input_words,
        mode="pure",
        meta_args=[len(input_words)],
        out_words=out_words,
        out_is_array=out_is_array,
    )
    raw = _exec_elf_qemu(elf)
    expected_len = 8 + (out_words * 8 if out_is_array else 0)
    if len(raw) != expected_len:
        raise RuntimeError(f"QEMU output size mismatch: expected {expected_len}, got {len(raw)}")
    scalar = struct.unpack_from("<Q", raw, 0)[0]
    arr = [
        struct.unpack_from("<Q", raw, 8 + i * 8)[0]
        for i in range(out_words if out_is_array else 0)
    ]
    return scalar, arr


def run_machine_qemu(
    words: Sequence[int],
    state_words: Sequence[int],
    cmd: int,
    args: Tuple[int, int, int] = (0, 0, 0),
    max_effects: int = 0,
) -> Tuple[int, int, int, List[int]]:
    status, reply, eff_count, post, _ = run_machine_qemu_with_effects(
        words, state_words, cmd, args=args, max_effects=max_effects
    )
    return status, reply, eff_count, post


def run_machine_qemu_with_effects(
    words: Sequence[int],
    state_words: Sequence[int],
    cmd: int,
    args: Tuple[int, int, int] = (0, 0, 0),
    max_effects: int = 2,
) -> Tuple[int, int, int, List[int], List[Tuple[int, int, int, int]]]:
    elf = build_static_elf64(
        words,
        state_words,
        mode="machine",
        cmd=cmd,
        args=args,
        out_words=len(state_words),
        max_effects=max_effects,
    )
    raw = _exec_elf_qemu(elf)
    expected_len = 24 + len(state_words) * 8 + max_effects * 32
    if len(raw) != expected_len:
        raise RuntimeError(f"QEMU machine output size mismatch: expected {expected_len}, got {len(raw)}")
    status, reply, eff_count = struct.unpack_from("<QQQ", raw, 0)
    post = [
        struct.unpack_from("<Q", raw, 24 + i * 8)[0]
        for i in range(len(state_words))
    ]
    eff_off = 24 + len(state_words) * 8
    effects: List[Tuple[int, int, int, int]] = []
    for i in range(min(eff_count, max_effects)):
        effects.append(struct.unpack_from("<QQQQ", raw, eff_off + i * 32))
    return status, reply, eff_count, post, effects


def u64_to_i64(v: int) -> int:
    v &= MASK64
    return v - (1 << 64) if v >= (1 << 63) else v


def i64_to_u64(v: int) -> int:
    return v & MASK64


def print_lean_word_literals() -> None:
    for name, words in ALL_BINARIES.items():
        lits = ", ".join(f"0x{w:08x}#32" for w in words)
        print(f"-- {name} ({len(words)} words):")
        print(f"def {name}Words : List InstWord := [{lits}]\n")


if __name__ == "__main__":
    bins_dir = Path(__file__).resolve().parent / "bins"
    emit_all_bins(bins_dir)
    print(f"Emitted {len(ALL_BINARIES)} RV64IM binaries into {bins_dir}")
    print_lean_word_literals()
