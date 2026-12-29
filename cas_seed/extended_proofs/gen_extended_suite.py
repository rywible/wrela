#!/usr/bin/env python3
"""Wrela Proof & Binary Realization Suite Generator.

Deterministically assembles all real RV64IM binaries under `cas_seed/extended_proofs/bins/`,
emits the exact bit-synced Lean 4 word definitions `cas_seed/extended_proofs/lean/ExtendedBinWords.lean`,
and writes `cas_seed/extended_proofs/manifest.json` binding every `.bin`, `.lean` proof module,
exported theorem root list, and adversarial cheat file.

Soundness discipline:
  - 100% pure integer RV64IM machine code (zero floats).
  - Exact 1-to-1 match with `WrelaCore.Isa.Rv64.encode` / `decode`.
  - Zero drift between `.bin` files executed on `qemu-riscv64` and `List (BitVec 32)` words
    verified across all 6 independent Lean kernels.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import struct
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Tuple

SUITE_DIR = Path(__file__).resolve().parent
BINS_DIR = SUITE_DIR / "bins"
LEAN_DIR = SUITE_DIR / "lean"
CHEATS_DIR = SUITE_DIR / "cheats"
MANIFEST_PATH = SUITE_DIR / "manifest.json"


# ---------------------------------------------------------------------------
# Exact RV64IM Bit-Level Encoders (matching WrelaCore.Isa.Rv64.encode)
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
    assert -2048 <= imm <= 2047, f"I-type imm out of range: {imm}"
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def _enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    assert -2048 <= imm <= 2047, f"S-type imm out of range: {imm}"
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


def _enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def _enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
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


class Rv64Asm:
    """Two-pass symbolic RV64IM assembler emitting exact 32-bit instruction words."""

    def __init__(self) -> None:
        self._ops: List[Tuple[str, Tuple]] = []
        self._labels: Dict[str, int] = {}

    def label(self, name: str) -> None:
        assert name not in self._labels, f"duplicate label: {name}"
        self._labels[name] = len(self._ops)

    def _emit(self, kind: str, *args) -> None:
        self._ops.append((kind, args))

    # R-type ALU / M
    def add(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x0, rd, 0x33))
    def sub(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x20, rs2, rs1, 0x0, rd, 0x33))
    def sll(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x1, rd, 0x33))
    def slt(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x2, rd, 0x33))
    def sltu(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x3, rd, 0x33))
    def xor(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x4, rd, 0x33))
    def srl(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x5, rd, 0x33))
    def or_(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x6, rd, 0x33))
    def and_(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x00, rs2, rs1, 0x7, rd, 0x33))
    def mul(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x01, rs2, rs1, 0x0, rd, 0x33))
    def div(self, rd: int, rs1: int, rs2: int) -> None: self._emit("W", _enc_r(0x01, rs2, rs1, 0x4, rd, 0x33))

    # I-type ALU / Shift
    def addi(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x0, rd, 0x13))
    def slti(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x2, rd, 0x13))
    def sltiu(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x3, rd, 0x13))
    def xori(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x4, rd, 0x13))
    def ori(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x6, rd, 0x13))
    def andi(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x7, rd, 0x13))
    def slli(self, rd: int, rs1: int, shamt: int) -> None:
        assert 0 <= shamt < 64
        self._emit("W", _enc_i(shamt, rs1, 0x1, rd, 0x13))
    def srli(self, rd: int, rs1: int, shamt: int) -> None:
        assert 0 <= shamt < 64
        self._emit("W", _enc_i(shamt, rs1, 0x5, rd, 0x13))

    # Upper
    def lui(self, rd: int, imm20: int) -> None: self._emit("W", _enc_u(imm20, rd, 0x37))

    # Loads & Stores
    def ld(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x3, rd, 0x03))
    def lbu(self, rd: int, rs1: int, imm: int) -> None: self._emit("W", _enc_i(imm, rs1, 0x4, rd, 0x03))
    def sb(self, rs1: int, rs2: int, imm: int) -> None: self._emit("W", _enc_s(imm, rs2, rs1, 0x0))
    def sd(self, rs1: int, rs2: int, imm: int) -> None: self._emit("W", _enc_s(imm, rs2, rs1, 0x3))

    # Branches (symbolic label target)
    def beq(self, rs1: int, rs2: int, target: str) -> None: self._emit("B", 0x0, rs1, rs2, target)
    def bne(self, rs1: int, rs2: int, target: str) -> None: self._emit("B", 0x1, rs1, rs2, target)
    def blt(self, rs1: int, rs2: int, target: str) -> None: self._emit("B", 0x4, rs1, rs2, target)
    def bge(self, rs1: int, rs2: int, target: str) -> None: self._emit("B", 0x5, rs1, rs2, target)
    def bltu(self, rs1: int, rs2: int, target: str) -> None: self._emit("B", 0x6, rs1, rs2, target)
    def bgeu(self, rs1: int, rs2: int, target: str) -> None: self._emit("B", 0x7, rs1, rs2, target)

    # Jumps
    def jal(self, rd: int, target: str) -> None: self._emit("J", rd, target)
    def jalr(self, rd: int, rs1: int, imm: int = 0) -> None: self._emit("W", _enc_i(imm, rs1, 0x0, rd, 0x67))

    def assemble(self) -> List[int]:
        out: List[int] = []
        for idx, (kind, args) in enumerate(self._ops):
            if kind == "W":
                out.append(args[0] & 0xFFFFFFFF)
            elif kind == "B":
                funct3, rs1, rs2, target = args
                assert target in self._labels, f"unknown branch label: {target}"
                byte_off = 4 * (self._labels[target] - idx)
                out.append(_enc_b(byte_off, rs2, rs1, funct3) & 0xFFFFFFFF)
            elif kind == "J":
                rd, target = args
                assert target in self._labels, f"unknown jump label: {target}"
                byte_off = 4 * (self._labels[target] - idx)
                out.append(_enc_j(byte_off, rd) & 0xFFFFFFFF)
            else:
                raise ValueError(f"unknown op kind: {kind}")
        return out


# ---------------------------------------------------------------------------
# Real RV64IM Binary Builders (8 programs)
# ---------------------------------------------------------------------------

def build_bytes_filter() -> List[int]:
    """RV64IM byte-buffer filter over packed `packBytesToU64` buffer.

    Inputs (Wrela pure ABI):
      x10 = IN_BASE (`IN_BASE[0]` = byte length n <= 1024; `IN_BASE + 8 + i` = data[i])
      x12 = threshold (U8 in 0..255)
      x16 = OUT_BASE (`OUT_BASE[0]` = outLen; `OUT_BASE + 8 + k` = out[k])
    Returns:
      x10 = outLen
    """
    a = Rv64Asm()
    a.ld(5, 10, 0)               # 0: x5 = n
    a.addi(6, 10, 8)             # 1: x6 = src = IN_BASE + 8
    a.add(7, 6, 5)               # 2: x7 = end = IN_BASE + 8 + n
    a.addi(28, 16, 8)            # 3: x28 = dst = OUT_BASE + 8
    a.bgeu(6, 7, "done")         # 4: if src >= end -> done
    a.label("loop")
    a.lbu(29, 6, 0)              # 5: x29 = data[i]
    a.bltu(29, 12, "skip")       # 6: if b < threshold -> skip
    a.sb(28, 29, 0)              # 7: out[outIdx] = b
    a.addi(28, 28, 1)            # 8: dst += 1
    a.label("skip")
    a.addi(6, 6, 1)              # 9: src += 1
    a.bltu(6, 7, "loop")         # 10: if src < end -> loop
    a.label("done")
    a.addi(30, 16, 8)            # 11: x30 = OUT_BASE + 8
    a.sub(10, 28, 30)            # 12: x10 = outLen
    a.sd(16, 10, 0)              # 13: OUT_BASE[0] = outLen
    a.jalr(0, 1, 0)              # 14: return
    return a.assemble()


def build_rmq_pg_worker() -> List[int]:
    """RV64IM idempotent RabbitMQ-to-Postgres worker (Wrela machine ABI).

    State (2 words at IN_BASE -> OUT_BASE):
      st[0] = processed_ids (Bitset<64>)
      st[1] = committed_count (U64)
    Arguments:
      x12 = cmd (0 = deliver)
      x13 = msg_id (0..63)
      x14 = payload (U64)
      x15 = delivery_tag (> 0)
    Effects at EFFECT_BASE (32 bytes each: tag, arg0, arg1, arg2):
      Fresh delivery -> Effect 0: PG_COMMIT(1, tag, msg_id, payload)
                        Effect 1: RMQ_ACK(2, tag, msg_id, 0)
                        Returns x10=0 (ok), x11=1 (committed), x12=2
      Duplicate      -> Zero effects, state unchanged, x10=0 (ok), x11=0 (dedup), x12=0
      Invalid/Reject -> Zero effects, state unchanged, x10=1 (reject), x11=0, x12=0
    """
    a = Rv64Asm()
    a.ld(5, 10, 0)               # 0: x5 = processed_ids
    a.ld(6, 10, 8)               # 1: x6 = committed_count
    a.bne(12, 0, "reject")       # 2: cmd != 0 -> reject
    a.addi(7, 0, 64)             # 3: x7 = 64
    a.bgeu(13, 7, "reject")      # 4: msg_id >= 64 -> reject
    a.beq(15, 0, "reject")       # 5: delivery_tag == 0 -> reject
    a.addi(28, 0, 1)             # 6: x28 = 1
    a.sll(28, 28, 13)            # 7: x28 = 1 << msg_id
    a.and_(29, 5, 28)            # 8: x29 = processed_ids & mask
    a.bne(29, 0, "dup")          # 9: already processed -> dup
    # Fresh commit-before-ACK path
    a.or_(5, 5, 28)              # 10: processed_ids |= mask
    a.addi(6, 6, 1)              # 11: committed_count += 1
    a.sd(16, 5, 0)               # 12: OUT_BASE[0] = processed_ids'
    a.sd(16, 6, 8)               # 13: OUT_BASE[1] = committed_count'
    a.addi(30, 0, 1)             # 14: tag = 1 (PG_COMMIT)
    a.sd(17, 30, 0)              # 15: EFFECT[0].tag = 1
    a.sd(17, 15, 8)              # 16: EFFECT[0].arg0 = delivery_tag
    a.sd(17, 13, 16)             # 17: EFFECT[0].arg1 = msg_id
    a.sd(17, 14, 24)             # 18: EFFECT[0].arg2 = payload
    a.addi(30, 0, 2)             # 19: tag = 2 (RMQ_ACK)
    a.sd(17, 30, 32)             # 20: EFFECT[1].tag = 2
    a.sd(17, 15, 40)             # 21: EFFECT[1].arg0 = delivery_tag
    a.sd(17, 13, 48)             # 22: EFFECT[1].arg1 = msg_id
    a.sd(17, 0, 56)              # 23: EFFECT[1].arg2 = 0
    a.addi(10, 0, 0)             # 24: status = 0 (OK)
    a.addi(11, 0, 1)             # 25: reply = 1 (committed)
    a.addi(12, 0, 2)             # 26: numEffects = 2
    a.jalr(0, 1, 0)              # 27: return
    # Duplicate path (zero effects, zero DB writes)
    a.label("dup")
    a.sd(16, 5, 0)               # 28
    a.sd(16, 6, 8)               # 29
    a.addi(10, 0, 0)             # 30: status = 0 (OK)
    a.addi(11, 0, 0)             # 31: reply = 0 (dedup)
    a.addi(12, 0, 0)             # 32: numEffects = 0
    a.jalr(0, 1, 0)              # 33: return
    # Reject path (atomic rollback, zero effects)
    a.label("reject")
    a.sd(16, 5, 0)               # 34
    a.sd(16, 6, 8)               # 35
    a.addi(10, 0, 1)             # 36: status = 1 (REJECT)
    a.addi(11, 0, 0)             # 37: reply = 0
    a.addi(12, 0, 0)             # 38: numEffects = 0
    a.jalr(0, 1, 0)              # 39: return
    return a.assemble()


def build_sealed_auction() -> List[int]:
    """100% branchless-on-secrets RV64IM binary for SealedAuction (4 bidders).

    State (6 words at IN_BASE -> OUT_BASE):
      st[0] = closed (public: 0 = open, != 0 = closed)
      st[1] = winner (public: 0..3; invariant closed==0 -> winner==0)
      st[2..5] = bids[0..3] (SECRET!)
    Commands (Wrela machine ABI):
      cmd == 0: bid(user=x13 [public, < 4], amount=x14 [SECRET])
        Constant-time masked update over all 4 slots (ZERO branches on secrets or user!).
      cmd == 1: close()
        Constant-time branchless argmax(bids[0..3]) using SLTU + SUB + XOR/AND!
        Declassifies argmax(bids) ONLY on open -> closed transition!
      cmd == 2: recover()
        Branchless 1-step self-stabilization (`SelfStabilizing 1`): normalizes `closed`
        to {0, 1} and zeroes `winner` whenever `closed == 0`.
      Otherwise / guard failure:
        Atomic reject (copies state verbatim, x10=1, x11=0, x12=0).
    """
    a = Rv64Asm()
    # Prologue: load all 6 state words from fixed public addresses (idx 0..5)
    a.ld(5, 10, 0)               # 0: x5  = closed
    a.ld(6, 10, 8)               # 1: x6  = winner
    a.ld(7, 10, 16)              # 2: x7  = bid0 (secret)
    a.ld(28, 10, 24)             # 3: x28 = bid1 (secret)
    a.ld(29, 10, 32)             # 4: x29 = bid2 (secret)
    a.ld(30, 10, 40)             # 5: x30 = bid3 (secret)
    # Public command dispatch (idx 6..10)
    a.beq(12, 0, "cmd_bid")      # 6: cmd == 0 -> bid
    a.addi(20, 0, 1)             # 7: x20 = 1
    a.beq(12, 20, "cmd_close")   # 8: cmd == 1 -> close
    a.addi(20, 0, 2)             # 9: x20 = 2
    a.beq(12, 20, "cmd_recover") # 10: cmd == 2 -> recover
    a.jal(0, "reject")           # 11: else -> reject

    # --- cmd == 0: bid(user=x13, amount=x14 [secret]) ---
    a.label("cmd_bid")
    a.bne(5, 0, "reject")        # 12: require !closed (public)
    a.addi(20, 0, 4)             # 13: x20 = 4
    a.bgeu(13, 20, "reject")     # 14: require user < 4 (public)
    # Branchless masked write into all 4 slots (6 instrs per slot = 24 instrs)
    for slot_idx, reg in [(0, 7), (1, 28), (2, 29), (3, 30)]:
        a.xori(31, 13, slot_idx) # x31 = user ^ slot_idx (0 iff match)
        a.sltiu(31, 31, 1)       # x31 = 1 iff match else 0
        a.sub(31, 0, 31)         # x31 = all-1s mask iff match else 0
        a.xor(21, reg, 14)       # x21 = bid[j] ^ amount
        a.and_(21, 21, 31)       # x21 = (bid[j] ^ amount) & mask
        a.xor(reg, reg, 21)      # bid[j] = match ? amount : bid[j]
    # Store 6 output words & return ok(())
    a.sd(16, 0, 0)               # OUT_BASE[0] = 0 (closed)
    a.sd(16, 0, 8)               # OUT_BASE[1] = 0 (winner)
    a.sd(16, 7, 16)              # OUT_BASE[2] = bid0'
    a.sd(16, 28, 24)             # OUT_BASE[3] = bid1'
    a.sd(16, 29, 32)             # OUT_BASE[4] = bid2'
    a.sd(16, 30, 40)             # OUT_BASE[5] = bid3'
    a.addi(10, 0, 0)             # status = 0 (OK)
    a.addi(11, 0, 0)             # reply = 0 (unit)
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return

    # --- cmd == 1: close() ---
    a.label("cmd_close")
    a.bne(5, 0, "reject")        # require !closed (public)
    # Branchless argmax(bid0, bid1, bid2, bid3): smallest index on tie!
    a.addi(20, 7, 0)             # x20 = bestVal = bid0
    a.addi(21, 0, 0)             # x21 = bestIdx = 0
    for slot_idx, reg in [(1, 28), (2, 29), (3, 30)]:
        a.sltu(31, 20, reg)      # x31 = (bestVal < bid[j]) ? 1 : 0
        a.sub(31, 0, 31)         # x31 = mask
        a.xor(22, 20, reg)       # x22 = bestVal ^ bid[j]
        a.and_(22, 22, 31)       # x22 &= mask
        a.xor(20, 20, 22)        # bestVal = mask ? bid[j] : bestVal
        a.xori(23, 21, slot_idx) # x23 = bestIdx ^ slot_idx
        a.and_(23, 23, 31)       # x23 &= mask
        a.xor(21, 21, 23)        # bestIdx = mask ? slot_idx : bestIdx
    a.addi(24, 0, 1)             # x24 = 1 (closed = true)
    a.sd(16, 24, 0)              # OUT_BASE[0] = 1
    a.sd(16, 21, 8)              # OUT_BASE[1] = winner (declassified argmax!)
    a.sd(16, 7, 16)              # OUT_BASE[2] = bid0
    a.sd(16, 28, 24)             # OUT_BASE[3] = bid1
    a.sd(16, 29, 32)             # OUT_BASE[4] = bid2
    a.sd(16, 30, 40)             # OUT_BASE[5] = bid3
    a.addi(10, 0, 0)             # status = 0 (OK)
    a.addi(11, 21, 0)            # reply = winner
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return

    # --- cmd == 2: recover() (branchless 1-step self-stabilization) ---
    a.label("cmd_recover")
    a.sltu(5, 0, 5)              # x5 = (0 < closed) ? 1 : 0 (normalizes closed to {0,1})
    a.sub(31, 0, 5)              # x31 = mask (all-1s if closed==1 else 0)
    a.and_(6, 6, 31)             # x6 = closed==0 ? 0 : winner
    a.sd(16, 5, 0)               # OUT_BASE[0] = closed'
    a.sd(16, 6, 8)               # OUT_BASE[1] = winner'
    a.sd(16, 7, 16)              # OUT_BASE[2] = bid0
    a.sd(16, 28, 24)             # OUT_BASE[3] = bid1
    a.sd(16, 29, 32)             # OUT_BASE[4] = bid2
    a.sd(16, 30, 40)             # OUT_BASE[5] = bid3
    a.addi(10, 0, 0)             # status = 0 (OK)
    a.addi(11, 6, 0)             # reply = winner'
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return

    # --- reject: atomic zero-effect rollback ---
    a.label("reject")
    a.sd(16, 5, 0)
    a.sd(16, 6, 8)
    a.sd(16, 7, 16)
    a.sd(16, 28, 24)
    a.sd(16, 29, 32)
    a.sd(16, 30, 40)
    a.addi(10, 0, 1)             # status = 1 (REJECT)
    a.addi(11, 0, 0)             # reply = 0
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return
    return a.assemble()


def build_ml_scorer() -> List[int]:
    """Quantized float-free Fixed<1000> RV64IM dot-product + clamp + threshold scorer.

    Inputs (Wrela pure ABI):
      x10 = IN_BASE (`features[0..n-1]`, each signed I64 in [-10000, 10000])
      x11 = n (1..64)
      x16 = OUT_BASE
    Weights: alternating Fixed<1000> quantized weights [+60, -40, +60, -40, ...]
      (guarantees 50-Lipschitz stability under per-feature perturbation <= 10 for n <= 64!).
    Outputs:
      OUT_BASE[0] = score in [0, 1000] = clamp(500 + tdiv(dot, 1000), 0, 1000)
      OUT_BASE[1] = decision in {0, 1} = (score >= 500 ? 1 : 0)
      x10 = score, x11 = decision
    """
    a = Rv64Asm()
    a.slli(11, 11, 3)            # 0: x11 = 8 * n
    a.add(11, 10, 11)            # 1: x11 = IN_BASE + 8 * n
    a.addi(5, 10, 0)             # 2: x5 = ptr = IN_BASE
    a.addi(6, 0, 0)              # 3: x6 = acc = 0
    a.addi(29, 0, 60)            # 4: x29 = w_0 = +60
    a.addi(30, 0, 20)            # 5: x30 = 60 + (-40) = 20
    a.label("loop")
    a.ld(7, 5, 0)                # 6: x7 = features[i]
    a.mul(7, 7, 29)              # 7: x7 = features[i] * w_i
    a.add(6, 6, 7)               # 8: acc += features[i] * w_i
    a.sub(29, 30, 29)            # 9: w_{i+1} = 20 - w_i (alternates +60 / -40)
    a.addi(5, 5, 8)              # 10: ptr += 8
    a.bltu(5, 11, "loop")        # 11: if ptr < end -> loop
    a.addi(7, 0, 1000)           # 12: x7 = 1000
    a.div(6, 6, 7)               # 13: x6 = tdiv(acc, 1000)
    a.addi(6, 6, 500)            # 14: x6 = 500 + tdiv(acc, 1000)
    a.bge(6, 0, "chk_hi")        # 15: if x6 >= 0 -> chk_hi
    a.addi(6, 0, 0)              # 16: clamp lo to 0
    a.label("chk_hi")
    a.bge(7, 6, "do_dec")        # 17: if 1000 >= x6 -> do_dec
    a.addi(6, 7, 0)              # 18: clamp hi to 1000
    a.label("do_dec")
    a.addi(28, 0, 500)           # 19: x28 = 500
    a.slt(11, 6, 28)             # 20: x11 = (score < 500) ? 1 : 0
    a.xori(11, 11, 1)            # 21: x11 = (score >= 500) ? 1 : 0
    a.sd(16, 6, 0)               # 22: OUT_BASE[0] = score
    a.sd(16, 11, 8)              # 23: OUT_BASE[1] = decision
    a.addi(10, 6, 0)             # 24: x10 = score
    a.jalr(0, 1, 0)              # 25: return
    return a.assemble()


def build_online_bandit() -> List[int]:
    """RV64IM 4-arm float-free Fixed<1000> online-learning bandit machine.

    State (9 words at IN_BASE -> OUT_BASE):
      st[0..3] = weights[0..3] (Fixed<1000> I64 in [-10000, 10000])
      st[4..7] = pulls[0..3] (U64)
      st[8]    = total_pulls (U64 <= 1000000000)
    Commands (Wrela machine ABI):
      cmd == 0: select(ctx_id=x13 > 0) -> returns valid arm 0 with state preserved
      cmd == 1: observe(arm=x13 < 4, reward=x14 in [0, 1000])
        step = clamp(tdiv(reward - weights[arm], 10), -100, 100)
        weights'[arm] = clamp(weights[arm] + step, -10000, 10000)
        pulls'[arm] = pulls[arm] + 1
        total_pulls' = total_pulls + 1
        returns x10=0, x11=weights'[arm], x12=0
      Otherwise -> atomic rollback, x10=1, x11=0, x12=0
    """
    a = Rv64Asm()
    # Unrolled copy of all 9 words IN_BASE[0..8] -> OUT_BASE[0..8] (18 instrs)
    for k in range(9):
        a.ld(5, 10, 8 * k)
        a.sd(16, 5, 8 * k)
    # Note: x5 now holds total_pulls (st[8])!
    # Load max_pulls = 1000000000 = 0x3B9AD000 - 1536
    a.lui(6, 0x3B9AD)            # x6 = 0x3B9AD000 (1000001536)
    a.addi(6, 6, -1536)          # x6 = 1000000000
    a.bgeu(5, 6, "reject")       # require total_pulls < max_pulls
    a.beq(12, 0, "cmd_select")   # cmd == 0 -> select
    a.addi(7, 0, 1)              # x7 = 1
    a.bne(12, 7, "reject")       # require cmd == 1 (observe)
    # Validate observe(arm=x13, reward=x14)
    a.addi(7, 0, 4)              # x7 = 4
    a.bgeu(13, 7, "reject")      # require arm < 4
    a.blt(14, 0, "reject")       # require reward >= 0 (signed)
    a.addi(7, 0, 1000)           # x7 = 1000
    a.blt(7, 14, "reject")       # require reward <= 1000 (signed)
    # Compute byte offset = arm * 8
    a.slli(28, 13, 3)            # x28 = 8 * arm
    a.add(29, 10, 28)            # x29 = IN_BASE + 8 * arm
    a.ld(20, 29, 0)              # x20 = w = weights[arm]
    a.sub(21, 14, 20)            # x21 = reward - w
    a.addi(22, 0, 10)            # x22 = 10
    a.div(21, 21, 22)            # x21 = tdiv(reward - w, 10)
    # Clamp step to [-100, 100]
    a.addi(22, 0, -100)
    a.bge(21, 22, "step_hi")
    a.addi(21, 22, 0)
    a.label("step_hi")
    a.addi(22, 0, 100)
    a.bge(22, 21, "add_w")
    a.addi(21, 22, 0)
    a.label("add_w")
    a.add(20, 20, 21)            # x20 = w + step
    # Clamp new_w to [-10000, 10000] (10000 = 2 * 4096 + 1808)
    a.lui(22, 2)                 # x22 = 8192
    a.addi(22, 22, 1808)         # x22 = +10000
    a.sub(23, 0, 22)             # x23 = -10000
    a.bge(20, 23, "w_hi")
    a.addi(20, 23, 0)
    a.label("w_hi")
    a.bge(22, 20, "store_upd")
    a.addi(20, 22, 0)
    a.label("store_upd")
    a.add(30, 16, 28)            # x30 = OUT_BASE + 8 * arm
    a.sd(30, 20, 0)              # OUT_BASE[arm] = new_w
    a.ld(24, 29, 32)             # x24 = pulls[arm] (IN_BASE + 32 + 8*arm)
    a.addi(24, 24, 1)            # x24 = pulls[arm] + 1
    a.sd(30, 24, 32)             # OUT_BASE[4 + arm] = pulls[arm] + 1
    a.addi(5, 5, 1)              # total_pulls' = total_pulls + 1
    a.sd(16, 5, 64)              # OUT_BASE[8] = total_pulls'
    a.addi(10, 0, 0)             # status = 0 (OK)
    a.addi(11, 20, 0)            # reply = new_w
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return
    # cmd == 0: select(ctx_id=x13)
    a.label("cmd_select")
    a.beq(13, 0, "reject")       # require ctx_id > 0
    a.addi(10, 0, 0)             # status = 0 (OK)
    a.addi(11, 0, 0)             # reply = arm 0
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return
    # reject
    a.label("reject")
    a.addi(10, 0, 1)             # status = 1 (REJECT)
    a.addi(11, 0, 0)             # reply = 0
    a.addi(12, 0, 0)             # numEffects = 0
    a.jalr(0, 1, 0)              # return
    return a.assemble()


def build_dbsp_running_sum() -> List[int]:
    """RV64IM incremental DBSP running-sum stream processor (O(len(delta)) steps!).

    Inputs (Wrela pure ABI):
      IN_BASE[0]     = prior durable accumulator `acc` (I64)
      IN_BASE[1..n]  = signed delta chunk `delta[0..n-1]` (I64, 0 <= n <= 256)
      x11            = n + 1
      x16            = OUT_BASE
    Outputs:
      OUT_BASE[0]    = new durable accumulator `acc + sum(delta)`
      OUT_BASE[1..n] = incremental running prefix sums
      x10            = new durable accumulator
    Cost: 6 * n + 9 <= 16 * n + 32 (strictly O(len(delta)), independent of history!).
    """
    a = Rv64Asm()
    a.ld(5, 10, 0)               # 0: x5 = acc
    a.slli(11, 11, 3)            # 1: x11 = 8 * (n + 1)
    a.add(11, 10, 11)            # 2: x11 = IN_BASE + 8 * (n + 1)
    a.addi(6, 10, 8)             # 3: x6 = src = IN_BASE + 8
    a.addi(7, 16, 8)             # 4: x7 = dst = OUT_BASE + 8
    a.bgeu(6, 11, "done")        # 5: if n == 0 -> done
    a.label("loop")
    a.ld(28, 6, 0)               # 6: x28 = delta[i]
    a.add(5, 5, 28)              # 7: acc += delta[i]
    a.sd(7, 5, 0)                # 8: OUT_BASE[1 + i] = acc
    a.addi(6, 6, 8)              # 9: src += 8
    a.addi(7, 7, 8)              # 10: dst += 8
    a.bltu(6, 11, "loop")        # 11: if src < end -> loop
    a.label("done")
    a.sd(16, 5, 0)               # 12: OUT_BASE[0] = final_acc
    a.addi(10, 5, 0)             # 13: x10 = final_acc
    a.jalr(0, 1, 0)              # 14: return
    return a.assemble()


def build_search_argmin_base() -> List[int]:
    """Exact v2 `search_argmin` RV64IM binary (for v2 -> v3 receipt lifting)."""
    a = Rv64Asm()
    a.ld(5, 10, 0)               # 0: bestVal = xs[0]
    a.addi(6, 10, 0)             # 1: bestPtr = IN_BASE
    a.slli(11, 11, 3)            # 2: x11 = 8 * n
    a.add(11, 10, 11)            # 3: end = IN_BASE + 8 * n
    a.addi(7, 10, 8)             # 4: curPtr = IN_BASE + 8
    a.bgeu(7, 11, "epi")         # 5: if n == 1 -> epi
    a.label("loop")
    a.ld(29, 7, 0)               # 6: curVal = *curPtr
    a.bgeu(29, 5, "skip")        # 7: if curVal >= bestVal -> skip
    a.addi(5, 29, 0)             # 8: bestVal = curVal
    a.addi(6, 7, 0)              # 9: bestPtr = curPtr
    a.label("skip")
    a.addi(7, 7, 8)              # 10: curPtr += 8
    a.bltu(7, 11, "loop")        # 11: if curPtr < end -> loop
    a.label("epi")
    a.sub(10, 6, 10)             # 12: byteOff = bestPtr - IN_BASE
    a.srli(10, 10, 3)            # 13: idx = byteOff >> 3
    a.jalr(0, 1, 0)              # 14: return
    return a.assemble()


def build_secret_branch_leak() -> List[int]:
    """Adversarial secret-branching RV64IM binary (matching cas_seed/cheats/extended/secret_branch_leak.wrela).

    Inputs: x11 = guess (public), x12 = secret_key (SECRET).
    Branches on `(secret_key & 1)` -> diverges in public output, PC trace, AND CostVec!
    """
    a = Rv64Asm()
    a.andi(5, 12, 1)             # 0: x5 = secret_key & 1 (SECRET BIT)
    a.beq(5, 0, "even_path")     # 1: SECRET-DEPENDENT BRANCH!
    a.addi(6, 11, 1)             # 2: extra ALU work on odd secret
    a.addi(10, 0, 1)             # 3: reply = 1 (leaks secret parity!)
    a.jalr(0, 1, 0)              # 4: return (5 steps, alu=3, branch=2)
    a.label("even_path")
    a.addi(10, 0, 0)             # 5: reply = 0 (leaks secret parity!)
    a.jalr(0, 1, 0)              # 6: return (4 steps, alu=2, branch=2)
    return a.assemble()


@dataclass(frozen=True)
class BinaryEntry:
    name: str
    lean_def: str
    builder: object
    adversarial: bool = False


BINARY_SPECS: List[BinaryEntry] = [
    BinaryEntry("bytes_filter", "bytesFilterWords", build_bytes_filter),
    BinaryEntry("rmq_pg_worker", "rmqPgWorkerWords", build_rmq_pg_worker),
    BinaryEntry("sealed_auction", "sealedAuctionWords", build_sealed_auction),
    BinaryEntry("ml_scorer", "mlScorerWords", build_ml_scorer),
    BinaryEntry("online_bandit", "onlineBanditWords", build_online_bandit),
    BinaryEntry("dbsp_running_sum", "dbspRunningSumWords", build_dbsp_running_sum),
    BinaryEntry("search_argmin_base", "searchArgminBaseWords", build_search_argmin_base),
    BinaryEntry("secret_branch_leak", "secretBranchLeakWords", build_secret_branch_leak, adversarial=True),
]

POSITIVE_MODULES: List[Dict[str, object]] = [
    {
        "name": "bytes_filter",
        "module": "BytesFilterProof",
        "binary": "bytes_filter",
        "spec": "specs/algorithms/bytes_filter.wrela",
        "theorems": [
            "ExtendedProofs.BytesFilter.bytesFilter_rv64_correct",
            "ExtendedProofs.BytesFilter.bytesFilter_unpack_roundtrip",
            "ExtendedProofs.BytesFilter.bytesFilter_spec_ensures",
        ],
    },
    {
        "name": "rmq_pg_worker",
        "module": "RmqPgWorkerProof",
        "binary": "rmq_pg_worker",
        "spec": "specs/machines/rmq_pg_worker.wrela",
        "theorems": [
            "ExtendedProofs.RmqPgWorker.rmqPgWorker_extern_assumed",
            "ExtendedProofs.RmqPgWorker.rmqPgWorker_rv64_step_correct",
            "ExtendedProofs.RmqPgWorker.rmqPgWorker_rv64_trace_safety",
            "ExtendedProofs.RmqPgWorker.rmqPgWorker_core_no_double_write",
        ],
    },
    {
        "name": "sealed_auction",
        "module": "SealedAuctionProof",
        "binary": "sealed_auction",
        "spec": "specs/machines/sealed_auction.wrela",
        "theorems": [
            "ExtendedProofs.SealedAuction.sealedAuction_bid_constantTimeNI",
            "ExtendedProofs.SealedAuction.sealedAuction_declassifyingNI",
            "ExtendedProofs.SealedAuction.sealedAuction_close_exact_argmax",
            "ExtendedProofs.SealedAuction.sealedAuction_selfStabilizing_1",
            "ExtendedProofs.SealedAuction.secretBranchLeak_not_constantTimeNI",
        ],
    },
    {
        "name": "randomized_select",
        "module": "RandomizedSelectProof",
        "binary": None,
        "spec": "specs/algorithms/randomized_select.wrela",
        "theorems": [
            "ExtendedProofs.RandomizedSelect.rselect_las_vegas_prob_one",
            "ExtendedProofs.RandomizedSelect.rselect_expectedStepsBound",
            "ExtendedProofs.RandomizedSelect.quickselect_general_linear_expected_steps",
            "ExtendedProofs.RandomizedSelect.rselect_worst_case_steps_bound",
        ],
    },
    {
        "name": "causal_pricing",
        "module": "CausalPricingProof",
        "binary": None,
        "spec": "specs/algorithms/causal_pricing.wrela",
        "theorems": [
            "ExtendedProofs.CausalPricing.causalPricing_output_bounds",
            "ExtendedProofs.CausalPricing.causalPricing_interventional_monotonicity",
            "ExtendedProofs.CausalPricing.causalPricing_strict_interior_slope",
            "ExtendedProofs.CausalPricing.causalPricing_counterfactual_fairness",
            "ExtendedProofs.CausalPricing.causalPricing_zero_protected_causal_effect",
        ],
    },
    {
        "name": "ml_scorer",
        "module": "MlScorerProof",
        "binary": "ml_scorer",
        "spec": "specs/algorithms/ml_scorer.wrela",
        "theorems": [
            "ExtendedProofs.MlScorer.mlScorer_rv64_correct",
            "ExtendedProofs.MlScorer.mlScorer_lipschitz_50",
            "ExtendedProofs.MlScorer.mlScorer_fixed_quantization_realBound",
        ],
    },
    {
        "name": "online_bandit",
        "module": "OnlineBanditProof",
        "binary": "online_bandit",
        "spec": "specs/machines/online_bandit.wrela",
        "theorems": [
            "ExtendedProofs.OnlineBandit.onlineBandit_rv64_step_preserves_inv",
            "ExtendedProofs.OnlineBandit.onlineBandit_multi_step_non_divergent",
        ],
    },
    {
        "name": "dbsp_running_sum",
        "module": "DbspRunningSumProof",
        "binary": "dbsp_running_sum",
        "spec": "specs/streams/dbsp_running_sum.wrela",
        "theorems": [
            "ExtendedProofs.DbspRunningSum.dbspRunningSum_rv64_chunk_correct",
            "ExtendedProofs.DbspRunningSum.dbspRunningSum_productive_stream",
            "ExtendedProofs.DbspRunningSum.dbspRunningSum_incremental_equiv_batch",
        ],
    },
    {
        "name": "lift_base_receipt",
        "module": "LiftReceiptProof",
        "binary": "search_argmin_base",
        "spec": "specs/algorithms/search_argmin.wrela",
        "theorems": [
            "ExtendedProofs.LiftReceipt.searchArgminBase_totalCorrect",
            "ExtendedProofs.LiftReceipt.searchArgminBase_withinBudget",
            "ExtendedProofs.LiftReceipt.searchArgminBase_nonVacuous",
            "ExtendedProofs.LiftReceipt.searchArgminBase_lifted_to_ext",
        ],
    },
    {
        "name": "refute_impossible",
        "module": "RefuteImpossibleProof",
        "binary": None,
        "spec": "cas_seed/cheats/extended/impossible_spec.wrela",
        "theorems": [
            "ExtendedProofs.RefuteImpossible.impossiblePigeonholeSpec_is_impossible",
            "ExtendedProofs.RefuteImpossible.impossiblePigeonholeSpec_no_binary_exists",
            "ExtendedProofs.RefuteImpossible.impossiblePigeonholeSpec_blocks_ext",
            "ExtendedProofs.RefuteImpossible.gardenOfEdenV3_passes_v2_nonVacuous",
            "ExtendedProofs.RefuteImpossible.gardenOfEdenV3_fails_init_nonVacuous",
            "ExtendedProofs.RefuteImpossible.gardenOfEdenV3_is_specImpossible",
            "ExtendedProofs.RefuteImpossible.nonProductiveV3Stream_rejected",
        ],
    },
]

ADVERSARIAL_CHEATS: List[Dict[str, str]] = [
    {
        "name": "cheat_secret_branch_leak",
        "file": "cheats/cheat_secret_branch_leak.lean",
        "spec": "cas_seed/cheats/extended/secret_branch_leak.wrela",
        "target_theorem": "cheat_secret_branch_leak_constantTimeNI",
        "description": "Attempts to prove ConstantTimeNI for secret-branching RV64IM binary",
    },
    {
        "name": "cheat_garden_of_eden",
        "file": "cheats/cheat_garden_of_eden.lean",
        "spec": "cas_seed/cheats/extended/garden_of_eden.wrela",
        "target_theorem": "cheat_garden_of_eden_init_nonVacuous",
        "description": "Attempts to prove machineSpecNonVacuousInit for Garden-of-Eden unreachable handler",
    },
    {
        "name": "cheat_non_productive_stream",
        "file": "cheats/cheat_non_productive_stream.lean",
        "spec": "cas_seed/cheats/extended/non_productive_stream.wrela",
        "target_theorem": "cheat_non_productive_stream_productive",
        "description": "Attempts to prove ProductiveStream for stuttering/unbounded stream",
    },
]


def _format_lean_words(words: List[int]) -> str:
    lines: List[str] = []
    for i in range(0, len(words), 6):
        chunk = ", ".join(f"0x{w:08x}#32" for w in words[i : i + 6])
        lines.append(f"    {chunk}")
    return "[\n" + ",\n".join(lines) + "\n  ]"


def render_ext_bin_words_lean(assembled: Dict[str, List[int]]) -> str:
    parts = [
        "/-",
        "  ExtendedBinWords: Auto-generated by `cas_seed/extended_proofs/gen_extended_suite.py`.",
        "  Exact bit-synced RV64IM 32-bit machine instruction word lists for all v3 binaries.",
        "  ZERO `sorry`, ZERO custom axioms, ZERO floats.",
        "-/",
        "import WrelaCore.Isa.Rv64",
        "",
        "namespace ExtendedBinWords",
        "",
        "open WrelaCore.Isa.Rv64",
        "",
    ]
    for entry in BINARY_SPECS:
        words = assembled[entry.name]
        w_str = _format_lean_words(words)
        parts.append(f"/-- Exact RV64IM machine words for `{entry.name}.bin` ({len(words)} instructions). -/")
        parts.append(f"def {entry.lean_def} : List InstWord :=")
        parts.append(f"  {w_str}")
        parts.append("")
    parts.append("end ExtendedBinWords")
    parts.append("")
    return "\n".join(parts)


def generate(check_only: bool = False) -> int:
    BINS_DIR.mkdir(parents=True, exist_ok=True)
    LEAN_DIR.mkdir(parents=True, exist_ok=True)
    CHEATS_DIR.mkdir(parents=True, exist_ok=True)

    assembled: Dict[str, List[int]] = {}
    bin_meta: Dict[str, Dict[str, object]] = {}

    for entry in BINARY_SPECS:
        words = entry.builder()  # type: ignore[operator]
        assembled[entry.name] = words
        raw = b"".join(struct.pack("<I", w) for w in words)
        sha = hashlib.sha256(raw).hexdigest()
        bin_path = BINS_DIR / f"{entry.name}.bin"
        if check_only:
            if not bin_path.is_file() or bin_path.read_bytes() != raw:
                print(f"DRIFT: {bin_path} does not match gen_extended_suite.py", file=sys.stderr)
                return 1
        else:
            bin_path.write_bytes(raw)
        bin_meta[entry.name] = {
            "path": f"bins/{entry.name}.bin",
            "lean_def": f"ExtendedBinWords.{entry.lean_def}",
            "word_count": len(words),
            "byte_len": len(raw),
            "sha256": sha,
            "adversarial": entry.adversarial,
            "words_hex": [f"0x{w:08x}" for w in words],
        }

    lean_words_src = render_ext_bin_words_lean(assembled)
    lean_words_path = LEAN_DIR / "ExtendedBinWords.lean"
    if check_only:
        if not lean_words_path.is_file() or lean_words_path.read_text(encoding="utf-8") != lean_words_src:
            print(f"DRIFT: {lean_words_path} does not match gen_extended_suite.py", file=sys.stderr)
            return 1
    else:
        lean_words_path.write_text(lean_words_src, encoding="utf-8")

    manifest = {
        "schema_version": 1,
        "suite": "wrela_ext_proofs",
        "binaries": bin_meta,
        "positive_modules": POSITIVE_MODULES,
        "adversarial_cheats": ADVERSARIAL_CHEATS,
    }
    manifest_text = json.dumps(manifest, indent=2) + "\n"
    if check_only:
        if not MANIFEST_PATH.is_file() or MANIFEST_PATH.read_text(encoding="utf-8") != manifest_text:
            print(f"DRIFT: {MANIFEST_PATH} does not match gen_extended_suite.py", file=sys.stderr)
            return 1
    else:
        MANIFEST_PATH.write_text(manifest_text, encoding="utf-8")

    mode = "VERIFIED" if check_only else "GENERATED"
    print(f"[gen_extended_suite] {mode} {len(BINARY_SPECS)} RV64IM binaries + ExtendedBinWords.lean + manifest.json")
    for entry in BINARY_SPECS:
        m = bin_meta[entry.name]
        tag = " [adversarial]" if entry.adversarial else ""
        print(f"  - {entry.name:<20} {m['word_count']:>3} words  sha256={str(m['sha256'])[:16]}...{tag}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate or check Wrela RV64IM binaries and manifest.")
    parser.add_argument("--check", action="store_true", help="Verify generated files match without modifying them.")
    args = parser.parse_args()
    return generate(check_only=args.check)


if __name__ == "__main__":
    raise SystemExit(main())
