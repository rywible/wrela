#!/usr/bin/env python3
"""Deterministic RV64IM assembler for the RLE and core data-family proof corpus.

Generates raw 32-bit little-endian RV64IM instruction binaries (`prog.bin`) and
four-axis CostBound files (`cost.txt`) under `cas_seed/corpus_data/`.
"""

from __future__ import annotations

import struct
from pathlib import Path
from typing import Dict, List, Tuple


class Asm:
    """Minimal two-pass RV64IM symbolic assembler with exact branch/jump resolution."""

    def __init__(self) -> None:
        self.ops: List[Tuple[str, tuple]] = []
        self.labels: Dict[str, int] = {}

    def label(self, name: str) -> None:
        if name in self.labels:
            raise ValueError(f"duplicate label: {name}")
        self.labels[name] = len(self.ops)

    def add(self, rd: int, rs1: int, rs2: int) -> None:
        self.ops.append(("R", (0x00, rs2, rs1, 0x0, rd, 0x33)))

    def sub(self, rd: int, rs1: int, rs2: int) -> None:
        self.ops.append(("R", (0x20, rs2, rs1, 0x0, rd, 0x33)))

    def or_(self, rd: int, rs1: int, rs2: int) -> None:
        self.ops.append(("R", (0x00, rs2, rs1, 0x6, rd, 0x33)))

    def addi(self, rd: int, rs1: int, imm: int) -> None:
        assert -2048 <= imm <= 2047, f"addi imm out of range: {imm}"
        self.ops.append(("I", (imm, rs1, 0x0, rd, 0x13)))

    def andi(self, rd: int, rs1: int, imm: int) -> None:
        assert -2048 <= imm <= 2047, f"andi imm out of range: {imm}"
        self.ops.append(("I", (imm, rs1, 0x7, rd, 0x13)))

    def slli(self, rd: int, rs1: int, shamt: int) -> None:
        assert 0 <= shamt < 64
        self.ops.append(("I", (shamt, rs1, 0x1, rd, 0x13)))

    def srli(self, rd: int, rs1: int, shamt: int) -> None:
        assert 0 <= shamt < 64
        self.ops.append(("I", (shamt, rs1, 0x5, rd, 0x13)))

    def ld(self, rd: int, rs1: int, imm: int = 0) -> None:
        assert -2048 <= imm <= 2047
        self.ops.append(("I", (imm, rs1, 0x3, rd, 0x03)))

    def sd(self, rs2: int, rs1: int, imm: int = 0) -> None:
        assert -2048 <= imm <= 2047
        self.ops.append(("S", (imm, rs2, rs1, 0x3, 0x23)))

    def beq(self, rs1: int, rs2: int, target: str) -> None:
        self.ops.append(("B", (rs1, rs2, 0x0, target)))

    def bne(self, rs1: int, rs2: int, target: str) -> None:
        self.ops.append(("B", (rs1, rs2, 0x1, target)))

    def bltu(self, rs1: int, rs2: int, target: str) -> None:
        self.ops.append(("B", (rs1, rs2, 0x6, target)))

    def bgeu(self, rs1: int, rs2: int, target: str) -> None:
        self.ops.append(("B", (rs1, rs2, 0x7, target)))

    def jal(self, rd: int, target: str) -> None:
        self.ops.append(("J", (rd, target)))

    def ret(self) -> None:
        # JALR x0, x1, 0
        self.ops.append(("I", (0, 1, 0x0, 0, 0x67)))

    def assemble(self) -> List[int]:
        words: List[int] = []
        for idx, (kind, args) in enumerate(self.ops):
            if kind == "R":
                f7, rs2, rs1, f3, rd, op = args
                w = ((f7 & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)
            elif kind == "I":
                imm, rs1, f3, rd, op = args
                w = ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)
            elif kind == "S":
                imm, rs2, rs1, f3, op = args
                u = imm & 0xFFF
                w = (((u >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | ((u & 0x1F) << 7) | (op & 0x7F)
            elif kind == "B":
                rs1, rs2, f3, target = args
                off = (self.labels[target] - idx) * 4
                assert off % 2 == 0 and -4096 <= off <= 4094, f"B-imm {off} at {idx}->{target}"
                u = off & 0x1FFF
                b12 = (u >> 12) & 1
                b10_5 = (u >> 5) & 0x3F
                b4_1 = (u >> 1) & 0xF
                b11 = (u >> 11) & 1
                w = (b12 << 31) | (b10_5 << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 0x7) << 12) | (b4_1 << 8) | (b11 << 7) | 0x63
            elif kind == "J":
                rd, target = args
                off = (self.labels[target] - idx) * 4
                assert off % 2 == 0 and -(1 << 20) <= off <= (1 << 20) - 2
                u = off & 0x1FFFFF
                b20 = (u >> 20) & 1
                b10_1 = (u >> 1) & 0x3FF
                b11 = (u >> 11) & 1
                b19_12 = (u >> 12) & 0xFF
                w = (b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12) | ((rd & 0x1F) << 7) | 0x6F
            else:
                raise ValueError(f"unknown op kind {kind}")
            words.append(w)
        return words


def build_rle_exact_511() -> Tuple[List[int], str]:
    """Bounded-255 RLE encoder over 0..511 bytes -> OUT_BASE=[run_count, len0, val0, ...]."""
    a = Asm()
    a.bne(11, 0, "non_empty")
    a.sd(0, 16, 0)
    a.addi(10, 0, 0)
    a.addi(11, 0, 0)
    a.ret()

    a.label("non_empty")
    a.slli(5, 11, 3)         # x5 = 8 * n
    a.add(5, 10, 5)          # x5 = end = IN_BASE + 8 * n
    a.ld(6, 10, 0)           # x6 = cur_val = raw[0]
    a.addi(7, 0, 1)          # x7 = cur_cnt = 1
    a.addi(28, 10, 8)        # x28 = ptr = IN_BASE + 8
    a.addi(29, 16, 8)        # x29 = out_ptr = OUT_BASE + 8
    a.addi(30, 0, 0)         # x30 = run_count = 0
    a.addi(31, 0, 255)       # x31 = 255
    a.bgeu(28, 5, "emit_last")

    a.label("loop")
    a.ld(8, 28, 0)           # x8 = b
    a.bne(8, 6, "flush")
    a.beq(7, 31, "flush")
    a.addi(7, 7, 1)
    a.jal(0, "next_iter")

    a.label("flush")
    a.sd(7, 29, 0)
    a.sd(6, 29, 8)
    a.addi(29, 29, 16)
    a.addi(30, 30, 1)
    a.addi(6, 8, 0)
    a.addi(7, 0, 1)

    a.label("next_iter")
    a.addi(28, 28, 8)
    a.bltu(28, 5, "loop")

    a.label("emit_last")
    a.sd(7, 29, 0)
    a.sd(6, 29, 8)
    a.addi(30, 30, 1)
    a.sd(30, 16, 0)
    a.addi(10, 30, 0)
    a.addi(11, 0, 0)
    a.ret()

    # alu <= 5*n + 10, mem <= 3*n + 5, branch <= 4*n + 4, mulDiv = 0 -> total <= 12*n + 19 <= 24*n + 64
    return a.assemble(), "5,10,3,5,4,4,0,0"


def build_rle_exact_511_decode() -> Tuple[List[int], str]:
    """Inverse RLE decoder: IN_BASE=[run_count, len0, val0, ...], x11=1+2*runs -> OUT_BASE=[b0, ...]."""
    a = Asm()
    a.ld(5, 10, 0)           # x5 = run_count
    a.addi(28, 10, 8)        # x28 = ptr = IN_BASE + 8
    a.slli(6, 5, 4)          # x6 = 16 * run_count
    a.add(6, 28, 6)          # x6 = end = IN_BASE + 8 + 16 * run_count
    a.addi(29, 16, 0)        # x29 = out_ptr = OUT_BASE
    a.addi(30, 0, 0)         # x30 = total_bytes = 0
    a.bgeu(28, 6, "done")

    a.label("run_loop")
    a.ld(7, 28, 0)           # x7 = cnt
    a.ld(8, 28, 8)           # x8 = val
    a.addi(28, 28, 16)       # ptr += 16
    a.beq(7, 0, "run_next")

    a.label("byte_loop")
    a.sd(8, 29, 0)
    a.addi(29, 29, 8)
    a.addi(30, 30, 1)
    a.addi(7, 7, -1)
    a.bne(7, 0, "byte_loop")

    a.label("run_next")
    a.bltu(28, 6, "run_loop")

    a.label("done")
    a.addi(10, 30, 0)
    a.addi(11, 0, 0)
    a.ret()

    return a.assemble(), "5,10,3,5,4,4,0,0"


def build_rle_corrected_1024() -> Tuple[List[int], str]:
    """Bounded-255 RLE encoder over 0..1024 bytes -> OUT_BASE=[(len_k << 8) | val_k, ...]."""
    a = Asm()
    a.bne(11, 0, "non_empty")
    a.addi(10, 0, 0)
    a.addi(11, 0, 0)
    a.ret()

    a.label("non_empty")
    a.slli(5, 11, 3)         # x5 = 8 * n
    a.add(5, 10, 5)          # x5 = end
    a.ld(6, 10, 0)           # x6 = cur_val
    a.addi(7, 0, 1)          # x7 = cur_cnt
    a.addi(28, 10, 8)        # x28 = ptr
    a.addi(29, 16, 0)        # x29 = out_ptr = OUT_BASE
    a.addi(30, 0, 0)         # x30 = run_count = 0
    a.addi(31, 0, 255)       # x31 = 255
    a.bgeu(28, 5, "emit_last")

    a.label("loop")
    a.ld(8, 28, 0)
    a.bne(8, 6, "flush")
    a.beq(7, 31, "flush")
    a.addi(7, 7, 1)
    a.jal(0, "next_iter")

    a.label("flush")
    a.slli(9, 7, 8)
    a.or_(9, 9, 6)
    a.sd(9, 29, 0)
    a.addi(29, 29, 8)
    a.addi(30, 30, 1)
    a.addi(6, 8, 0)
    a.addi(7, 0, 1)

    a.label("next_iter")
    a.addi(28, 28, 8)
    a.bltu(28, 5, "loop")

    a.label("emit_last")
    a.slli(9, 7, 8)
    a.or_(9, 9, 6)
    a.sd(9, 29, 0)
    a.addi(30, 30, 1)
    a.addi(10, 30, 0)
    a.addi(11, 0, 0)
    a.ret()

    # alu <= 7*n + 12, mem <= 2*n + 3, branch <= 4*n + 4, mulDiv = 0 -> total <= 13*n + 19 <= 24*n + 64
    return a.assemble(), "7,12,2,3,4,4,0,0"


def build_rle_corrected_1024_decode() -> Tuple[List[int], str]:
    """Inverse decoder for packed runs: IN_BASE=[packed_0, ...], x11=run_count -> OUT_BASE=[b0, ...]."""
    a = Asm()
    a.slli(5, 11, 3)         # x5 = 8 * run_count
    a.add(5, 10, 5)          # x5 = end
    a.addi(28, 10, 0)        # x28 = ptr
    a.addi(29, 16, 0)        # x29 = out_ptr
    a.addi(30, 0, 0)         # x30 = total_bytes
    a.bgeu(28, 5, "done")

    a.label("run_loop")
    a.ld(6, 28, 0)           # x6 = packed
    a.srli(7, 6, 8)          # x7 = cnt
    a.andi(8, 6, 255)        # x8 = val
    a.addi(28, 28, 8)
    a.beq(7, 0, "run_next")

    a.label("byte_loop")
    a.sd(8, 29, 0)
    a.addi(29, 29, 8)
    a.addi(30, 30, 1)
    a.addi(7, 7, -1)
    a.bne(7, 0, "byte_loop")

    a.label("run_next")
    a.bltu(28, 5, "run_loop")

    a.label("done")
    a.addi(10, 30, 0)
    a.addi(11, 0, 0)
    a.ret()

    return a.assemble(), "7,12,2,3,4,4,0,0"


def build_bytes_filter() -> Tuple[List[int], str]:
    """Stable order-preserving byte filter: keeps every byte >= threshold in OUT_BASE."""
    a = Asm()
    a.addi(5, 10, 0)         # x5 = src = IN_BASE
    a.slli(6, 11, 3)         # x6 = 8 * n
    a.add(6, 10, 6)          # x6 = end = IN_BASE + 8 * n
    a.addi(7, 16, 0)         # x7 = dst = OUT_BASE
    a.addi(28, 0, 0)         # x28 = out_cnt = 0
    a.bgeu(5, 6, "done")

    a.label("loop")
    a.ld(29, 5, 0)
    a.bltu(29, 12, "skip")
    a.sd(29, 7, 0)
    a.addi(7, 7, 8)
    a.addi(28, 28, 1)

    a.label("skip")
    a.addi(5, 5, 8)
    a.bltu(5, 6, "loop")

    a.label("done")
    a.addi(10, 28, 0)
    a.addi(11, 0, 0)
    a.ret()

    # alu <= 3*n + 8, mem <= 2*n + 0, branch <= 2*n + 2, mulDiv = 0 -> total <= 7*n + 10 <= 16*n + 32
    return a.assemble(), "3,8,2,0,2,2,0,0"


def build_canonical_utf8() -> Tuple[List[int], str]:
    """Canonical RFC 3629 UTF-8 validator handling 1-, 2-, 3-, and 4-byte sequences."""
    a = Asm()
    a.addi(5, 0, 0)          # x5 = i = 0
    a.addi(6, 10, 0)         # x6 = ptr = IN_BASE
    a.addi(7, 0, 0)          # x7 = scalars = 0
    a.addi(15, 0, 64)        # x15 = 0x40 (continuation width)
    a.addi(28, 0, 128)       # x28 = 0x80 (ASCII upper bound)

    a.label("loop")
    a.bgeu(5, 11, "accept")
    a.ld(8, 6, 0)            # x8 = b0 = data[i]

    # 1-byte ASCII: 0x00..0x7F
    a.bgeu(8, 28, "not_ascii")
    a.addi(5, 5, 1)
    a.addi(6, 6, 8)
    a.addi(7, 7, 1)
    a.jal(0, "loop")

    # Reject 0x80..0xC1 (stray continuation or 2-byte overlong)
    a.label("not_ascii")
    a.addi(30, 0, 194)
    a.bltu(8, 30, "reject")

    # 2-byte: 0xC2..0xDF
    a.addi(30, 0, 224)
    a.bgeu(8, 30, "not_2byte")
    a.addi(31, 5, 1)
    a.bgeu(31, 11, "reject")
    a.ld(9, 6, 8)            # b1 = data[i+1]
    a.addi(30, 9, -128)
    a.bgeu(30, 15, "reject")
    a.addi(5, 5, 2)
    a.addi(6, 6, 16)
    a.addi(7, 7, 1)
    a.jal(0, "loop")

    # 3-byte: 0xE0..0xEF
    a.label("not_2byte")
    a.addi(30, 0, 240)
    a.bgeu(8, 30, "not_3byte")
    a.addi(31, 5, 2)
    a.bgeu(31, 11, "reject")
    a.ld(9, 6, 8)            # b1 = data[i+1]
    a.ld(12, 6, 16)          # b2 = data[i+2]
    a.addi(30, 9, -128)
    a.bgeu(30, 15, "reject")
    a.addi(30, 12, -128)
    a.bgeu(30, 15, "reject")
    # Overlong 3-byte: b0 == 0xE0 => b1 >= 0xA0 (160)
    a.addi(30, 0, 224)
    a.bne(8, 30, "chk_surr")
    a.addi(30, 0, 160)
    a.bltu(9, 30, "reject")
    a.label("chk_surr")
    # Surrogates U+D800..U+DFFF: b0 == 0xED (237) => b1 < 0xA0 (160)
    a.addi(30, 0, 237)
    a.bne(8, 30, "ok_3byte")
    a.addi(30, 0, 160)
    a.bgeu(9, 30, "reject")
    a.label("ok_3byte")
    a.addi(5, 5, 3)
    a.addi(6, 6, 24)
    a.addi(7, 7, 1)
    a.jal(0, "loop")

    # 4-byte: 0xF0..0xF4 (0xF5..0xFF rejected)
    a.label("not_3byte")
    a.addi(30, 0, 245)
    a.bgeu(8, 30, "reject")
    a.addi(31, 5, 3)
    a.bgeu(31, 11, "reject")
    a.ld(9, 6, 8)            # b1 = data[i+1]
    a.ld(12, 6, 16)          # b2 = data[i+2]
    a.ld(13, 6, 24)          # b3 = data[i+3]
    a.addi(30, 9, -128)
    a.bgeu(30, 15, "reject")
    a.addi(30, 12, -128)
    a.bgeu(30, 15, "reject")
    a.addi(30, 13, -128)
    a.bgeu(30, 15, "reject")
    # Overlong 4-byte: b0 == 0xF0 (240) => b1 >= 0x90 (144)
    a.addi(30, 0, 240)
    a.bne(8, 30, "chk_max")
    a.addi(30, 0, 144)
    a.bltu(9, 30, "reject")
    a.label("chk_max")
    # Out-of-range > U+10FFFF: b0 == 0xF4 (244) => b1 < 0x90 (144)
    a.addi(30, 0, 244)
    a.bne(8, 30, "ok_4byte")
    a.addi(30, 0, 144)
    a.bgeu(9, 30, "reject")
    a.label("ok_4byte")
    a.addi(5, 5, 4)
    a.addi(6, 6, 32)
    a.addi(7, 7, 1)
    a.jal(0, "loop")

    a.label("accept")
    a.sd(0, 16, 0)           # OUT_BASE[0] = 0 (ok)
    a.sd(7, 16, 8)           # OUT_BASE[1] = scalar_count
    a.addi(10, 7, 0)
    a.addi(11, 0, 0)
    a.ret()

    a.label("reject")
    a.addi(10, 0, 1)
    a.addi(11, 0, 1)
    a.sd(11, 16, 0)          # OUT_BASE[0] = 1 (reject)
    a.sd(10, 16, 8)          # OUT_BASE[1] = 1 (err)
    a.ret()

    # Worst-case per-byte: alu <= 12*n + 24, mem <= 2*n + 4, branch <= 10*n + 20 -> total <= 24*n + 48 <= 24*n + 64
    return a.assemble(), "12,24,2,4,10,20,0,0"


def build_bounded_tree_fold() -> Tuple[List[int], str]:
    """Preorder rose-tree validator and deterministic structural sum fold."""
    a = Asm()
    a.addi(5, 10, 0)         # x5 = arity_ptr = IN_BASE
    a.slli(6, 11, 3)         # x6 = 8 * n
    a.add(6, 10, 6)          # x6 = arity_end = IN_BASE + 8 * n
    a.addi(7, 6, 0)          # x7 = val_ptr = IN_BASE + 8 * n
    a.addi(28, 0, 1)         # x28 = need = 1
    a.addi(29, 0, 0)         # x29 = acc = 0
    a.beq(11, 0, "reject_truncated")

    a.label("loop")
    a.beq(28, 0, "reject_trailing")
    a.ld(30, 5, 0)           # arity
    a.ld(31, 7, 0)           # val
    a.addi(28, 28, -1)
    a.add(28, 28, 30)
    a.add(29, 29, 31)
    a.addi(5, 5, 8)
    a.addi(7, 7, 8)
    a.bltu(5, 6, "loop")

    a.bne(28, 0, "reject_truncated")
    a.sd(0, 16, 0)           # OUT_BASE[0] = 0 (ok)
    a.sd(29, 16, 8)          # OUT_BASE[1] = fold_sum
    a.addi(10, 29, 0)
    a.addi(11, 0, 0)
    a.ret()

    a.label("reject_trailing")
    a.addi(10, 0, 1)
    a.jal(0, "reject_epilogue")

    a.label("reject_truncated")
    a.addi(10, 0, 2)

    a.label("reject_epilogue")
    a.addi(11, 0, 1)
    a.sd(11, 16, 0)
    a.sd(10, 16, 8)
    a.ret()

    # alu <= 5*n + 10, mem <= 2*n + 2, branch <= 2*n + 3 -> total <= 9*n + 15 <= 24*n + 64
    return a.assemble(), "5,10,2,2,2,3,0,0"


def build_map_256() -> Tuple[List[int], str]:
    """Bounded 256-entry sorted keyed map: lookup (op=0) and insert/replace (op=1)."""
    a = Asm()
    # Inputs: x10=IN_BASE (keys[0..n-1], vals[0..n-1]), x11=n, x12=n, x13=op, x14=key, x15=val, x16=OUT_BASE
    a.slli(5, 11, 3)         # x5 = 8 * n (byte offset of vals in IN_BASE)
    a.add(6, 10, 5)          # x6 = vals_in = IN_BASE + 8 * n
    a.addi(7, 0, 0)          # x7 = pos = 0
    a.addi(28, 10, 0)        # x28 = kptr = IN_BASE
    a.bgeu(7, 11, "not_found")

    a.label("find_loop")
    a.ld(29, 28, 0)          # x29 = keys[pos]
    a.beq(29, 14, "found")
    a.bltu(14, 29, "not_found")
    a.addi(7, 7, 1)
    a.addi(28, 28, 8)
    a.bltu(7, 11, "find_loop")

    # ---- Not found: key not in keys, sorted insertion point is pos (x7) ----
    a.label("not_found")
    a.bne(13, 0, "insert_fresh")
    # Lookup miss -> reject (x10 = 0, x11 = 1)
    a.addi(10, 0, 0)
    a.addi(11, 0, 1)
    a.sd(11, 16, 0)
    a.sd(10, 16, 8)
    a.ret()

    a.label("insert_fresh")
    a.addi(30, 0, 256)
    a.bgeu(11, 30, "full_reject")
    # Insert fresh at pos (x7): new_n = n + 1
    a.addi(8, 11, 1)         # x8 = new_n = n + 1
    a.sd(0, 16, 0)           # OUT_BASE[0] = 0 (ok)
    a.sd(8, 16, 8)           # OUT_BASE[1] = new_n
    a.addi(9, 16, 16)        # x9 = out_keys = OUT_BASE + 16
    a.slli(30, 8, 3)         # x30 = 8 * new_n
    a.add(31, 9, 30)         # x31 = out_vals = OUT_BASE + 16 + 8 * new_n

    # Copy prefix j = 0 .. pos - 1
    a.addi(28, 0, 0)         # x28 = j = 0
    a.bgeu(28, 7, "write_new")
    a.label("pref_loop")
    a.slli(30, 28, 3)        # 8 * j
    a.add(12, 10, 30)        # &keys[j]
    a.ld(29, 12, 0)
    a.add(12, 9, 30)         # &out_keys[j]
    a.sd(29, 12, 0)
    a.add(12, 6, 30)         # &vals[j]
    a.ld(29, 12, 0)
    a.add(12, 31, 30)        # &out_vals[j]
    a.sd(29, 12, 0)
    a.addi(28, 28, 1)
    a.bltu(28, 7, "pref_loop")

    # Write (key, val) at index pos
    a.label("write_new")
    a.slli(30, 7, 3)         # 8 * pos
    a.add(12, 9, 30)
    a.sd(14, 12, 0)          # out_keys[pos] = key
    a.add(12, 31, 30)
    a.sd(15, 12, 0)          # out_vals[pos] = val

    # Copy suffix j = pos .. n - 1 into index j + 1
    a.addi(28, 7, 0)         # x28 = j = pos
    a.bgeu(28, 11, "insert_done")
    a.label("suff_loop")
    a.slli(30, 28, 3)        # 8 * j
    a.add(12, 10, 30)        # &keys[j]
    a.ld(29, 12, 0)
    a.add(12, 9, 30)         # &out_keys[j]
    a.sd(29, 12, 8)          # out_keys[j + 1] = keys[j]
    a.add(12, 6, 30)         # &vals[j]
    a.ld(29, 12, 0)
    a.add(12, 31, 30)        # &out_vals[j]
    a.sd(29, 12, 8)          # out_vals[j + 1] = vals[j]
    a.addi(28, 28, 1)
    a.bltu(28, 11, "suff_loop")

    a.label("insert_done")
    a.addi(10, 8, 0)         # x10 = new_n
    a.addi(11, 0, 0)         # x11 = 0 (ok)
    a.ret()

    a.label("full_reject")
    a.addi(10, 0, 256)
    a.addi(11, 0, 1)
    a.sd(11, 16, 0)
    a.sd(10, 16, 8)
    a.ret()

    # ---- Found at index pos (x7) ----
    a.label("found")
    a.bne(13, 0, "overwrite")
    # Lookup hit -> return vals[pos]
    a.slli(30, 7, 3)
    a.add(12, 6, 30)
    a.ld(29, 12, 0)
    a.sd(0, 16, 0)
    a.sd(29, 16, 8)
    a.addi(10, 29, 0)
    a.addi(11, 0, 0)
    a.ret()

    a.label("overwrite")
    a.sd(0, 16, 0)           # OUT_BASE[0] = 0 (ok)
    a.sd(11, 16, 8)          # OUT_BASE[1] = n
    a.addi(9, 16, 16)        # x9 = out_keys
    a.add(31, 9, 5)          # x31 = out_vals = OUT_BASE + 16 + 8 * n
    a.addi(28, 0, 0)         # x28 = j = 0
    # Copy all n entries (n >= 1 since key was found)
    a.label("ow_loop")
    a.slli(30, 28, 3)
    a.add(12, 10, 30)
    a.ld(29, 12, 0)
    a.add(12, 9, 30)
    a.sd(29, 12, 0)          # out_keys[j] = keys[j]
    a.add(12, 6, 30)
    a.ld(29, 12, 0)
    a.bne(28, 7, "ow_keep")
    a.addi(29, 15, 0)        # replace vals[pos] with val
    a.label("ow_keep")
    a.add(12, 31, 30)
    a.sd(29, 12, 0)
    a.addi(28, 28, 1)
    a.bltu(28, 11, "ow_loop")

    a.addi(10, 11, 0)        # x10 = n
    a.addi(11, 0, 0)         # x11 = 0 (ok)
    a.ret()

    # Worst-case: find (2 alu, 1 mem, 3 br)*n + copy (7 alu, 4 mem, 2 br)*n + overhead
    # alu <= 10*n + 24, mem <= 5*n + 10, branch <= 5*n + 12 -> total <= 20*n + 46 <= 24*n + 96
    return a.assemble(), "10,24,5,10,5,12,0,0"


def write_bin(path: Path, words: List[int]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(b"".join(struct.pack("<I", w) for w in words))


def main() -> None:
    base = Path(__file__).resolve().parent
    targets = [
        ("rle_exact_511", "prog.bin", build_rle_exact_511()),
        ("rle_exact_511", "decode.bin", build_rle_exact_511_decode()),
        ("rle_corrected_1024", "prog.bin", build_rle_corrected_1024()),
        ("rle_corrected_1024", "decode.bin", build_rle_corrected_1024_decode()),
        ("bytes_filter", "prog.bin", build_bytes_filter()),
        ("canonical_utf8", "prog.bin", build_canonical_utf8()),
        ("bounded_tree_fold", "prog.bin", build_bounded_tree_fold()),
        ("map_256", "prog.bin", build_map_256()),
    ]
    for name, fname, (words, cost_csv) in targets:
        out_dir = base / name
        write_bin(out_dir / fname, words)
        if fname == "prog.bin":
            (out_dir / "cost.txt").write_text(cost_csv + "\n", encoding="utf-8")
        print(f"  wrote {name}/{fname}: {len(words)} words ({len(words)*4} bytes), cost={cost_csv}")


if __name__ == "__main__":
    main()
