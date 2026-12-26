#!/usr/bin/env python3
"""Wrela v2/v3 Stage-1 untrusted RV64IM / Zbb / RVV compiler & Lean 4 proof generator.

Compiles greenfield Wrela v2 open-world specifications AND v3 specifications into:
  - prog.bin       (raw little-endian 32-bit RV64IM / Zbb / RVV machine words)
  - cost.txt       (20-field CostBound CSV)
  - Solution.lean  (sorry-free, axiom-free Lean 4 proof)

Supported v2 families (100% preserved, default --target rv64im):
  Pure:
    - argmin / argmax (any | smallest | largest; --opt fast|naive; --stdlib)
    - contains (all 6 CmpOps; --stdlib WrelaSymExec)
    - firstIndex (all 6 CmpOps)
    - countPred (all 6 CmpOps)
    - sumMod64
    - is_sorted (--stdlib WrelaSymExec)
    - binary_search (O(log n) binary search with sublinear CostBound)
    - dot_product (multi-array RV64IM with MUL; --target rv64imv RVV 1.0)
  Machine:
    - seats (64-seat bitset allocator, x12 = 0; --target rv64im_zbb cpop+ctz)
    - ledger (conservative 4-account ledger, x12 = 0)
    - rate_limiter (durable tokens + ephemeral last_tick, inductive invariant)
    - echo_ledger (effectful 4-account ledger with ordered tcp_send/set_timer)

Supported v3 families:
  - bytes_filter     (Bytes dynamic output filter, Wrela.Core.DataAndStreams)
  - rmq_pg_worker    (idempotent Postgres+RabbitMQ commit-before-ACK worker, Wrela.Core.RelationsAndOwnership)
  - sealed_auction   (branchless constant-time auction + 1-step self-stab, Wrela.Core.HyperProbReflect)
  - dbsp_running_sum (productive stream O(len(delta)) running sum, Wrela.Constitution.SpecBridge.TotalCorrectStream)
  - ml_scorer        (float-free Fixed<1000> Lipschitz scorer, Wrela.Core.HyperProbReflect.LipschitzStable)
  - online_bandit    (4-arm float-free Fixed<1000> bounded online bandit, Wrela.Core.DataAndStreams.Fixed)

CLI:
  wrela_compiler_v1.py <spec_path> --out <out_dir> [--opt naive|fast] [--stdlib <lib_name>]
                       [--target rv64im|rv64im_zbb|rv64imv]
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import os
import re
import shutil
import struct
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, List, Optional, Tuple


# ---------------------------------------------------------------------------
# RV64IM bit-exact instruction encoder (matches Wrela.Isa.Rv64.encode)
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


def enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x1, rd, 0x33)
def SLT(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x2, rd, 0x33)
def SLTU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x3, rd, 0x33)
def XOR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
def SRL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x5, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)
def MUL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)
def DIV(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x4, rd, 0x33)
def DIVU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x5, rd, 0x33)
def REMU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x7, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def SLTI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x2, rd, 0x13)
def SLTIU(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x6, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13)
def LUI(rd: int, imm20: int) -> int: return enc_u(imm20, rd, 0x37)

def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)

def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def BLT(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x4)
def BGE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x5)
def BLTU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x7)

def JAL(rd: int, imm: int) -> int: return enc_j(imm, rd)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)


# ---------------------------------------------------------------------------
# Unified v2 CostBound & AxisBound representations
# ---------------------------------------------------------------------------

@dataclass
class AxisBound:
    lin_num: int = 0
    lin_den: int = 1
    log_mul: int = 0
    quad_mul: int = 0
    const_val: int = 0

    def to_csv_fields(self) -> str:
        return f"{self.lin_num},{self.lin_den},{self.log_mul},{self.quad_mul},{self.const_val}"

    def to_lean(self) -> str:
        return (
            f"{{ linNum := {self.lin_num}, linDen := {self.lin_den}, "
            f"logMul := {self.log_mul}, quadMul := {self.quad_mul}, constVal := {self.const_val} }}"
        )


@dataclass
class CostBound:
    alu: AxisBound
    mem: AxisBound
    branch: AxisBound
    mul_div: AxisBound

    @staticmethod
    def linear(
        alu_n: int, alu_c: int,
        mem_n: int, mem_c: int,
        br_n: int, br_c: int,
        md_n: int, md_c: int,
    ) -> "CostBound":
        return CostBound(
            alu=AxisBound(lin_num=alu_n, lin_den=1, const_val=alu_c),
            mem=AxisBound(lin_num=mem_n, lin_den=1, const_val=mem_c),
            branch=AxisBound(lin_num=br_n, lin_den=1, const_val=br_c),
            mul_div=AxisBound(lin_num=md_n, lin_den=1, const_val=md_c),
        )

    @staticmethod
    def from_csv(csv_str: str) -> "CostBound":
        vals = [int(x.strip()) for x in csv_str.strip().split(",")]
        assert len(vals) == 20, f"expected 20 CSV fields for CostBound, got {len(vals)}"
        return CostBound(
            alu=AxisBound(*vals[0:5]),
            mem=AxisBound(*vals[5:10]),
            branch=AxisBound(*vals[10:15]),
            mul_div=AxisBound(*vals[15:20]),
        )

    def to_csv(self) -> str:
        return (
            f"{self.alu.to_csv_fields()},{self.mem.to_csv_fields()},"
            f"{self.branch.to_csv_fields()},{self.mul_div.to_csv_fields()}"
        )

    def to_lean(self) -> str:
        return (
            f"{{ alu := {self.alu.to_lean()}, mem := {self.mem.to_lean()}, "
            f"branch := {self.branch.to_lean()}, mulDiv := {self.mul_div.to_lean()} }}"
        )


# ---------------------------------------------------------------------------
# Recursive-descent parser for canonical v2 `lowered_lean` AST
# ---------------------------------------------------------------------------

_TOK_RE = re.compile(r"\s*([{}()\[\],]|:=|[A-Za-z0-9_.#]+)")


class LeanTermParser:
    def __init__(self, src: str):
        self.tokens: List[str] = []
        pos = 0
        while pos < len(src):
            if src[pos].isspace():
                pos += 1
                continue
            m = _TOK_RE.match(src, pos)
            if not m:
                raise RuntimeError(f"unexpected character in lowered_lean at {pos}: {src[pos:pos+30]!r}")
            self.tokens.append(m.group(1))
            pos = m.end()
        self.i = 0

    def peek(self) -> Optional[str]:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def next(self) -> str:
        t = self.tokens[self.i]
        self.i += 1
        return t

    def expect(self, tok: str) -> None:
        got = self.next()
        if got != tok:
            raise RuntimeError(f"expected {tok!r}, got {got!r} at token {self.i}")

    def parse_atom(self) -> Any:
        t = self.peek()
        if t == "{":
            return self.parse_struct()
        if t == "[":
            return self.parse_list()
        if t == "(":
            self.next()
            items = []
            while self.peek() != ")":
                items.append(self.parse_atom())
            self.expect(")")
            return tuple(items)
        return self.next()

    def parse_struct(self) -> dict:
        self.expect("{")
        out = {}
        while self.peek() != "}":
            k = self.next()
            self.expect(":=")
            vals = []
            while self.peek() not in (",", "}"):
                vals.append(self.parse_atom())
            out[k] = vals[0] if len(vals) == 1 else tuple(vals)
            if self.peek() == ",":
                self.next()
        self.expect("}")
        return out

    def parse_list(self) -> list:
        self.expect("[")
        out = []
        while self.peek() != "]":
            vals = []
            while self.peek() not in (",", "]"):
                vals.append(self.parse_atom())
            out.append(vals[0] if len(vals) == 1 else tuple(vals))
            if self.peek() == ",":
                self.next()
        self.expect("]")
        return out


def parse_u64_lit(tok: Any) -> int:
    if isinstance(tok, str) and tok.endswith("#64"):
        return int(tok[:-3])
    raise RuntimeError(f"expected U64 literal, got {tok!r}")


def strip_ns(tok: Any) -> str:
    if isinstance(tok, str):
        return tok.rsplit(".", 1)[-1]
    return ""


@dataclass
class ParsedSpec:
    kind: str  # "pure" or "machine"
    lowered_lean: str
    task_family: str
    task_param: Optional[str]
    min_len: int
    max_len: int
    budget: dict  # linNum, linDen, logMul, quadMul, constVal
    extra: dict


def _is_arr_elem(node: Any, arr_idx: int, expected_idx: Any) -> bool:
    return (
        isinstance(node, tuple)
        and len(node) == 3
        and strip_ns(node[0]) == "arrElem"
        and node[1] == str(arr_idx)
        and node[2] == expected_idx
    )


def _is_out0(node: Any) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and strip_ns(node[0]) == "outWord" and node[1] == "0"


def _is_arrlen(node: Any, arr_idx: int) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and strip_ns(node[0]) == "arrLen" and node[1] == str(arr_idx)


def _is_scalar(node: Any, idx: int) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and strip_ns(node[0]) == "scalar" and node[1] == str(idx)


def _is_bvar(node: Any, depth: int) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and strip_ns(node[0]) == "bvar" and node[1] == str(depth)


def _is_lit(node: Any, val: int) -> bool:
    return isinstance(node, tuple) and len(node) == 2 and strip_ns(node[0]) == "lit" and node[1] == f"{val}#64"


def _is_sorted_pred(node: Any) -> bool:
    if not (isinstance(node, tuple) and len(node) == 4 and strip_ns(node[0]) == "forallR"):
        return False
    if not (_is_lit(node[1], 0) and _is_arrlen(node[2], 0)):
        return False
    inner = node[3]
    if not (isinstance(inner, tuple) and len(inner) == 4 and strip_ns(inner[0]) == "forallR"):
        return False
    if not (_is_bvar(inner[1], 0) and _is_arrlen(inner[2], 0)):
        return False
    cmp = inner[3]
    return (
        isinstance(cmp, tuple)
        and len(cmp) == 4
        and strip_ns(cmp[0]) == "cmp"
        and strip_ns(cmp[1]) == "le"
        and _is_arr_elem(cmp[2], 0, ("Wrela.Semantics.WExpr.bvar", "1"))
        and _is_arr_elem(cmp[3], 0, ("Wrela.Semantics.WExpr.bvar", "0"))
    )


def classify_pure_spec(lowered_lean: str, d: dict) -> ParsedSpec:
    bounds = d["arrayBounds"]
    scalar_count = int(d["scalarCount"])
    out_words = int(d["outWords"])
    out_is_array = d["outIsArray"] == "true"
    reqs = d["requires"]
    enss = d["ensures"]
    tie = strip_ns(d["tie"])
    budget = {k: int(v) for k, v in d["budget"].items()}

    if out_is_array or out_words != 1:
        raise RuntimeError(f"unsupported pure output shape: outWords={out_words}, outIsArray={out_is_array}")

    # 2-array dot_product
    if len(bounds) == 2 and scalar_count == 0 and len(reqs) == 1 and len(enss) == 1:
        min0, max0 = int(bounds[0]["minLen"]), int(bounds[0]["maxLen"])
        min1, max1 = int(bounds[1]["minLen"]), int(bounds[1]["maxLen"])
        req0 = reqs[0]
        ens0 = enss[0]
        if (
            isinstance(req0, tuple) and len(req0) == 4 and strip_ns(req0[0]) == "cmp"
            and strip_ns(req0[1]) == "eq" and _is_arrlen(req0[2], 0) and _is_arrlen(req0[3], 1)
            and isinstance(ens0, tuple) and len(ens0) == 4 and strip_ns(ens0[0]) == "cmp"
            and strip_ns(ens0[1]) == "eq" and _is_out0(ens0[2])
            and isinstance(ens0[3], tuple) and len(ens0[3]) == 4 and strip_ns(ens0[3][0]) == "sumRange"
            and _is_lit(ens0[3][1], 0) and _is_arrlen(ens0[3][2], 0)
            and isinstance(ens0[3][3], tuple) and len(ens0[3][3]) == 4
            and strip_ns(ens0[3][3][0]) == "binOp" and strip_ns(ens0[3][3][1]) == "mul"
        ):
            return ParsedSpec(
                "pure", lowered_lean, "dot_product", None, min0, max0, budget,
                {"min1": min1, "max1": max1},
            )

    if len(bounds) != 1:
        raise RuntimeError(f"unsupported pure array count: {len(bounds)}")

    min_len = int(bounds[0]["minLen"])
    max_len = int(bounds[0]["maxLen"])

    # binary_search: 1 array, 1 scalar, sorted require, 3 ensures
    if scalar_count == 1 and len(reqs) == 1 and _is_sorted_pred(reqs[0]) and len(enss) == 3:
        return ParsedSpec("pure", lowered_lean, "binary_search", None, min_len, max_len, budget, {})

    if len(reqs) != 0:
        raise RuntimeError(f"unsupported pure requires: {reqs}")

    # 0-scalar pure specs: argmin, argmax, sumMod64, is_sorted
    if scalar_count == 0:
        if len(enss) == 2:
            e0, e1 = enss
            # argmin / argmax
            if (
                isinstance(e0, tuple) and len(e0) == 4 and strip_ns(e0[0]) == "cmp"
                and strip_ns(e0[1]) == "lt" and _is_out0(e0[2]) and _is_arrlen(e0[3], 0)
                and isinstance(e1, tuple) and len(e1) == 4 and strip_ns(e1[0]) == "forallR"
                and _is_lit(e1[1], 0) and _is_arrlen(e1[2], 0)
                and isinstance(e1[3], tuple) and len(e1[3]) == 4 and strip_ns(e1[3][0]) == "cmp"
                and strip_ns(e1[3][1]) == "le"
            ):
                lhs, rhs = e1[3][2], e1[3][3]
                if _is_arr_elem(lhs, 0, ("Wrela.Semantics.WExpr.outWord", "0")) and _is_arr_elem(rhs, 0, ("Wrela.Semantics.WExpr.bvar", "0")):
                    return ParsedSpec("pure", lowered_lean, "argmin", tie, min_len, max_len, budget, {})
                if _is_arr_elem(lhs, 0, ("Wrela.Semantics.WExpr.bvar", "0")) and _is_arr_elem(rhs, 0, ("Wrela.Semantics.WExpr.outWord", "0")):
                    return ParsedSpec("pure", lowered_lean, "argmax", tie, min_len, max_len, budget, {})
            # is_sorted
            if (
                isinstance(e0, tuple) and len(e0) == 4 and strip_ns(e0[0]) == "cmp"
                and strip_ns(e0[1]) == "le" and _is_out0(e0[2]) and _is_lit(e0[3], 1)
                and isinstance(e1, tuple) and len(e1) == 3 and strip_ns(e1[0]) == "iff"
                and _is_sorted_pred(e1[2])
            ):
                return ParsedSpec("pure", lowered_lean, "is_sorted", None, min_len, max_len, budget, {})
        if len(enss) == 1:
            e0 = enss[0]
            if (
                isinstance(e0, tuple) and len(e0) == 4 and strip_ns(e0[0]) == "cmp"
                and strip_ns(e0[1]) == "eq" and _is_out0(e0[2])
                and isinstance(e0[3], tuple) and len(e0[3]) == 4 and strip_ns(e0[3][0]) == "sumRange"
                and _is_lit(e0[3][1], 0) and _is_arrlen(e0[3][2], 0)
                and _is_arr_elem(e0[3][3], 0, ("Wrela.Semantics.WExpr.bvar", "0"))
            ):
                return ParsedSpec("pure", lowered_lean, "sumMod64", None, min_len, max_len, budget, {})

    # 1-scalar pure specs: contains, firstIndex, countPred
    if scalar_count == 1:
        if len(enss) == 2:
            e0, e1 = enss
            if (
                isinstance(e0, tuple) and len(e0) == 4 and strip_ns(e0[0]) == "cmp"
                and strip_ns(e0[1]) == "le" and _is_out0(e0[2]) and _is_lit(e0[3], 1)
                and isinstance(e1, tuple) and len(e1) == 3 and strip_ns(e1[0]) == "iff"
                and isinstance(e1[2], tuple) and len(e1[2]) == 4 and strip_ns(e1[2][0]) == "existsR"
                and isinstance(e1[2][3], tuple) and len(e1[2][3]) == 4 and strip_ns(e1[2][3][0]) == "cmp"
            ):
                op = strip_ns(e1[2][3][1])
                return ParsedSpec("pure", lowered_lean, "contains", op, min_len, max_len, budget, {})
        if len(enss) == 1:
            e0 = enss[0]
            # countPred
            if (
                isinstance(e0, tuple) and len(e0) == 4 and strip_ns(e0[0]) == "cmp"
                and strip_ns(e0[1]) == "eq" and _is_out0(e0[2])
                and isinstance(e0[3], tuple) and len(e0[3]) == 4 and strip_ns(e0[3][0]) == "countRange"
                and isinstance(e0[3][3], tuple) and len(e0[3][3]) == 4 and strip_ns(e0[3][3][0]) == "cmp"
            ):
                op = strip_ns(e0[3][3][1])
                return ParsedSpec("pure", lowered_lean, "countPred", op, min_len, max_len, budget, {})
            # firstIndex
            if (
                isinstance(e0, tuple) and len(e0) == 3 and strip_ns(e0[0]) == "or"
                and isinstance(e0[1], tuple) and len(e0[1]) == 3 and strip_ns(e0[1][0]) == "and"
                and isinstance(e0[1][1], tuple) and len(e0[1][1]) == 3 and strip_ns(e0[1][1][0]) == "and"
                and isinstance(e0[1][1][2], tuple) and len(e0[1][1][2]) == 4
                and strip_ns(e0[1][1][2][0]) == "cmp"
            ):
                op = strip_ns(e0[1][1][2][1])
                return ParsedSpec("pure", lowered_lean, "firstIndex", op, min_len, max_len, budget, {})

    raise RuntimeError(f"unsupported pure spec pattern: {lowered_lean[:200]}...")


def _is_state_elem(node: Any, field_idx: int, elem_pred: Any) -> bool:
    return (
        isinstance(node, tuple)
        and len(node) == 3
        and strip_ns(node[0]) == "state"
        and node[1] == str(field_idx)
        and elem_pred(node[2])
    )


def _is_state0(node: Any, field_idx: int) -> bool:
    return _is_state_elem(node, field_idx, lambda e: _is_lit(e, 0))


def _is_cmp_node(node: Any, op: str) -> bool:
    return (
        isinstance(node, tuple)
        and len(node) == 4
        and strip_ns(node[0]) == "cmp"
        and strip_ns(node[1]) == op
    )


def _is_binop_node(node: Any, op: str) -> bool:
    return (
        isinstance(node, tuple)
        and len(node) == 4
        and strip_ns(node[0]) == "binOp"
        and strip_ns(node[1]) == op
    )


def _is_rate_limiter_refill_expr(node: Any, cap: int) -> bool:
    """Strictly verify token-bucket overflow-safe refill expression:
    `ite (cmp ge (sub (scalar 0) (state 1 0)) (sub (lit cap) (state 0 0)))
         (lit cap)
         (add (state 0 0) (sub (scalar 0) (state 1 0)))`."""
    if not (isinstance(node, tuple) and len(node) == 4 and strip_ns(node[0]) == "ite"):
        return False
    cond, then_e, else_e = node[1], node[2], node[3]
    if not _is_cmp_node(cond, "ge"):
        return False
    elapsed = cond[2]
    headroom = cond[3]
    if not (_is_binop_node(elapsed, "sub") and _is_scalar(elapsed[2], 0) and _is_state0(elapsed[3], 1)):
        return False
    if not (_is_binop_node(headroom, "sub") and _is_lit(headroom[2], cap) and _is_state0(headroom[3], 0)):
        return False
    if not _is_lit(then_e, cap):
        return False
    if not (_is_binop_node(else_e, "add") and _is_state0(else_e[2], 0) and else_e[3] == elapsed):
        return False
    return True


def _extract_field_init_words(field_dict: dict) -> List[int]:
    """Match `Wrela.Semantics.fieldInitWords` (truncate/zero-pad `initWords` to `wordCount`)."""
    wc = int(field_dict["wordCount"])
    iw = field_dict.get("initWords", "none")
    if isinstance(iw, tuple) and len(iw) == 2 and strip_ns(iw[0]) == "some" and isinstance(iw[1], list):
        vals = [parse_u64_lit(x) for x in iw[1]]
        return [vals[k] if k < len(vals) else 0 for k in range(wc)]
    return [0] * wc


def classify_machine_spec(lowered_lean: str, d: dict) -> ParsedSpec:
    fields = d["fields"]
    effects = d["effects"]
    handlers = d["handlers"]
    invs = d["invariants"]
    max_effects = int(d["maxEffects"])
    budget = {k: int(v) for k, v in d["budget"].items()}

    # 1. seats: 1 durable 1-word field, 0 effects, 2 handlers (`reserve` with bitset pick + `release` with clearBit)
    if (
        len(fields) == 1 and int(fields[0]["wordCount"]) == 1 and fields[0]["durable"] == "true"
        and len(effects) == 0 and max_effects == 0 and len(handlers) == 2
        and len(invs) == 1
        and _is_cmp_node(invs[0], "le")
        and isinstance(invs[0][2], tuple) and len(invs[0][2]) == 2
        and strip_ns(invs[0][2][0]) == "popcount" and _is_state0(invs[0][2][1], 0)
        and isinstance(invs[0][3], tuple) and len(invs[0][3]) == 2 and strip_ns(invs[0][3][0]) == "lit"
        and int(handlers[0]["cmdId"]) == 0 and int(handlers[0]["argCount"]) == 0
        and isinstance(handlers[0]["pick"], tuple) and handlers[0]["pick"][0] == "some"
        and int(handlers[1]["cmdId"]) == 1 and int(handlers[1]["argCount"]) == 1
        and handlers[1]["pick"] == "none"
    ):
        pk = handlers[0]["pick"][1]
        cap = parse_u64_lit(invs[0][3][1])
        h0_upds = handlers[0]["updates"]
        h1_upds = handlers[1]["updates"]
        h1_reqs = handlers[1]["requires"]
        if (
            _is_lit(pk["lo"], 0)
            and _is_lit(pk["hi"], cap)
            and strip_ns(pk["tie"]) == "smallest"
            and len(h0_upds) == 1 and int(h0_upds[0]["fieldIdx"]) == 0
            and isinstance(h0_upds[0]["value"], tuple) and strip_ns(h0_upds[0]["value"][0]) == "setBit"
            and _is_bvar(handlers[0]["reply"], 0)
            and len(h1_reqs) == 2
            and _is_cmp_node(h1_reqs[0], "lt") and _is_scalar(h1_reqs[0][2], 0) and _is_lit(h1_reqs[0][3], cap)
            and len(h1_upds) == 1 and int(h1_upds[0]["fieldIdx"]) == 0
            and isinstance(h1_upds[0]["value"], tuple) and strip_ns(h1_upds[0]["value"][0]) == "clearBit"
        ):
            return ParsedSpec(
                "machine", lowered_lean, "seats", str(cap), 1, 1, budget,
                {"cap": cap, "init_words": _extract_field_init_words(fields[0])},
            )

    # 2. rate_limiter: strictly verify token-bucket invariant + consume(now, cost) + refill(now) semantics!
    #    (Never blindly match arbitrary 2-field / 2-handler machines!)
    if (
        len(fields) == 2
        and int(fields[0]["wordCount"]) == 1 and fields[0]["durable"] == "true"
        and int(fields[1]["wordCount"]) == 1 and fields[1]["durable"] == "false"
        and len(effects) == 0 and max_effects == 0 and len(handlers) == 2
        and len(invs) == 1
        and _is_cmp_node(invs[0], "le")
        and _is_state0(invs[0][2], 0)
        and isinstance(invs[0][3], tuple) and len(invs[0][3]) == 2 and strip_ns(invs[0][3][0]) == "lit"
    ):
        cap = parse_u64_lit(invs[0][3][1])
        h0, h1 = handlers[0], handlers[1]
        h0_reqs, h0_upds = h0["requires"], h0["updates"]
        h1_reqs, h1_upds = h1["requires"], h1["updates"]
        h0_ok = (
            int(h0["cmdId"]) == 0 and int(h0["argCount"]) == 2
            and h0["pick"] == "none" and len(h0["emits"]) == 0
            and len(h0_reqs) == 3
            and _is_cmp_node(h0_reqs[0], "ge") and _is_scalar(h0_reqs[0][2], 0) and _is_state0(h0_reqs[0][3], 1)
            and _is_cmp_node(h0_reqs[1], "gt") and _is_scalar(h0_reqs[1][2], 1) and _is_lit(h0_reqs[1][3], 0)
            and _is_cmp_node(h0_reqs[2], "ge") and _is_rate_limiter_refill_expr(h0_reqs[2][2], cap) and _is_scalar(h0_reqs[2][3], 1)
            and len(h0_upds) == 2
            and int(h0_upds[0]["fieldIdx"]) == 0 and _is_lit(h0_upds[0]["elemIdx"], 0)
            and _is_binop_node(h0_upds[0]["value"], "sub")
            and _is_rate_limiter_refill_expr(h0_upds[0]["value"][2], cap)
            and _is_scalar(h0_upds[0]["value"][3], 1)
            and int(h0_upds[1]["fieldIdx"]) == 1 and _is_lit(h0_upds[1]["elemIdx"], 0)
            and _is_scalar(h0_upds[1]["value"], 0)
            and _is_state0(h0["reply"], 0)
        )
        h1_ok = (
            int(h1["cmdId"]) == 1 and int(h1["argCount"]) == 1
            and h1["pick"] == "none" and len(h1["emits"]) == 0
            and len(h1_reqs) == 1
            and _is_cmp_node(h1_reqs[0], "ge") and _is_scalar(h1_reqs[0][2], 0) and _is_state0(h1_reqs[0][3], 1)
            and len(h1_upds) == 2
            and int(h1_upds[0]["fieldIdx"]) == 0 and _is_lit(h1_upds[0]["elemIdx"], 0)
            and _is_rate_limiter_refill_expr(h1_upds[0]["value"], cap)
            and int(h1_upds[1]["fieldIdx"]) == 1 and _is_lit(h1_upds[1]["elemIdx"], 0)
            and _is_scalar(h1_upds[1]["value"], 0)
            and _is_state0(h1["reply"], 0)
        )
        if h0_ok and h1_ok:
            return ParsedSpec(
                "machine", lowered_lean, "rate_limiter", str(cap), 2, 2, budget,
                {
                    "cap": cap,
                    "init_tokens": _extract_field_init_words(fields[0])[0],
                    "init_tick": _extract_field_init_words(fields[1])[0],
                },
            )

    # 3. ledger: 1 durable accounts-word field, 0 effects, 1 transfer handler with debit/credit & overflow guards
    if (
        len(fields) == 1 and int(fields[0]["wordCount"]) >= 2 and fields[0]["durable"] == "true"
        and len(effects) == 0 and max_effects == 0 and len(handlers) == 1
    ):
        accounts = int(fields[0]["wordCount"])
        h0 = handlers[0]
        h0_reqs, h0_upds = h0["requires"], h0["updates"]
        if (
            int(h0["cmdId"]) == 0 and int(h0["argCount"]) == 3 and h0["pick"] == "none"
            and len(h0_reqs) == 5
            and _is_cmp_node(h0_reqs[0], "lt") and _is_scalar(h0_reqs[0][2], 0) and _is_lit(h0_reqs[0][3], accounts)
            and _is_cmp_node(h0_reqs[1], "lt") and _is_scalar(h0_reqs[1][2], 1) and _is_lit(h0_reqs[1][3], accounts)
            and _is_cmp_node(h0_reqs[2], "ne") and _is_scalar(h0_reqs[2][2], 0) and _is_scalar(h0_reqs[2][3], 1)
            and _is_cmp_node(h0_reqs[3], "le") and _is_scalar(h0_reqs[3][2], 2)
            and _is_state_elem(h0_reqs[3][3], 0, lambda e: _is_scalar(e, 0))
            and _is_cmp_node(h0_reqs[4], "ge") and _is_binop_node(h0_reqs[4][2], "add")
            and len(h0_upds) == 2
            and int(h0_upds[0]["fieldIdx"]) == 0 and _is_scalar(h0_upds[0]["elemIdx"], 0)
            and _is_binop_node(h0_upds[0]["value"], "sub")
            and int(h0_upds[1]["fieldIdx"]) == 0 and _is_scalar(h0_upds[1]["elemIdx"], 1)
            and _is_binop_node(h0_upds[1]["value"], "add")
        ):
            return ParsedSpec(
                "machine", lowered_lean, "ledger", str(accounts), accounts, accounts, budget,
                {"accounts": accounts, "init_words": _extract_field_init_words(fields[0])},
            )

    # 4. echo_ledger: 1 durable accounts-word field, 2 arity-2 effects, maxEffects == 2, transfer + balance handlers
    if (
        len(fields) == 1 and int(fields[0]["wordCount"]) >= 2 and fields[0]["durable"] == "true"
        and len(effects) == 2 and max_effects == 2 and len(handlers) == 2
        and int(effects[0]["tag"]) == 0 and int(effects[0]["arity"]) == 2
        and int(effects[1]["tag"]) == 1 and int(effects[1]["arity"]) == 2
    ):
        accounts = int(fields[0]["wordCount"])
        h0, h1 = handlers[0], handlers[1]
        if (
            int(h0["cmdId"]) == 0 and int(h0["argCount"]) == 3 and h0["pick"] == "none"
            and len(h0["requires"]) == 6 and len(h0["updates"]) == 2 and len(h0["emits"]) == 2
            and _is_binop_node(h0["updates"][0]["value"], "sub")
            and _is_binop_node(h0["updates"][1]["value"], "add")
            and int(h1["cmdId"]) == 1 and int(h1["argCount"]) == 1 and h1["pick"] == "none"
            and len(h1["requires"]) == 1 and len(h1["updates"]) == 0 and len(h1["emits"]) == 1
            and _is_cmp_node(h1["requires"][0], "lt") and _is_scalar(h1["requires"][0][2], 0)
            and _is_lit(h1["requires"][0][3], accounts)
        ):
            return ParsedSpec(
                "machine", lowered_lean, "echo_ledger", str(accounts), accounts, accounts, budget,
                {"accounts": accounts, "invariants": invs, "init_words": _extract_field_init_words(fields[0])},
            )

    raise RuntimeError(
        "unsupported machine spec pattern (refusing unsafe template match; "
        f"fields={len(fields)}, handlers={len(handlers)}, effects={len(effects)}): {lowered_lean[:200]}..."
    )


def parse_lowered_lean(lowered_lean: str) -> ParsedSpec:
    p = LeanTermParser(lowered_lean.strip())
    tree = p.parse_atom()
    if not (isinstance(tree, tuple) and len(tree) == 2 and isinstance(tree[1], dict)):
        raise RuntimeError(f"unexpected top-level WrelaSpec term: {lowered_lean[:160]}")
    ctor = strip_ns(tree[0])
    if ctor == "pure":
        return classify_pure_spec(lowered_lean.strip(), tree[1])
    if ctor == "machine":
        return classify_machine_spec(lowered_lean.strip(), tree[1])
    raise RuntimeError(f"unsupported WrelaSpec kind '{ctor}'")


def find_repo_root() -> Path:
    env_root = os.environ.get("WRELA_ROOT")
    if env_root:
        p = Path(env_root)
        if (p / "wrela" / "defaults.wrela").is_file():
            return p
    script_dir = Path(__file__).resolve().parent
    for parent in [script_dir, *script_dir.parents]:
        if (parent / "wrela" / "defaults.wrela").is_file():
            return parent
    return Path.cwd()


def find_wrela_bin(root: Path) -> Path:
    """Resolve `wrela` binary strictly relative to repo root or PATH (no hardcoded user dirs)."""
    rel = root / "target" / "release" / "wrela"
    dbg = root / "target" / "debug" / "wrela"
    if rel.is_file() and dbg.is_file():
        return rel if rel.stat().st_mtime >= dbg.stat().st_mtime else dbg
    if rel.is_file():
        return rel
    if dbg.is_file():
        return dbg
    on_path = shutil.which("wrela")
    if on_path:
        return Path(on_path)
    raise RuntimeError(f"wrela binary not found at {dbg}, {rel}, or on PATH")


def _strip_wrela_comments(src: str) -> str:
    lines = []
    for line in src.splitlines():
        out = []
        in_str = False
        esc = False
        i = 0
        while i < len(line):
            ch = line[i]
            if in_str:
                out.append(ch)
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
                i += 1
            else:
                if ch == '"':
                    in_str = True
                    out.append(ch)
                    i += 1
                elif ch == "#":
                    break
                elif ch == "/" and i + 1 < len(line) and line[i + 1] == "/":
                    break
                else:
                    out.append(ch)
                    i += 1
        lines.append("".join(out))
    return "\n".join(lines)


def _parse_v3_linear_budget(clean_src: str, default_slope: int, default_const: int) -> dict:
    m = re.search(
        r"budget\s+steps\s*<=\s*(\d+)\s*\*\s*len\s*\([^)]+\)\s*\+\s*(\d+)",
        clean_src,
    )
    if m:
        return {
            "linNum": int(m.group(1)),
            "linDen": 1,
            "logMul": 0,
            "quadMul": 0,
            "constVal": int(m.group(2)),
        }
    m = re.search(r"budget\s+steps\s*<=\s*(\d+)", clean_src)
    if m:
        return {
            "linNum": 0,
            "linDen": 1,
            "logMul": 0,
            "quadMul": 0,
            "constVal": int(m.group(1)),
        }
    return {
        "linNum": default_slope,
        "linDen": 1,
        "logMul": 0,
        "quadMul": 0,
        "constVal": default_const,
    }


def _parse_v3_param_int(clean_src: str, name: str, default: int) -> int:
    m = re.search(rf"param\s+{re.escape(name)}\s*:\s*(?:U64|I64)\s*=\s*(-?\d+)", clean_src)
    return int(m.group(1)) if m else default


def parse_v3_surface_spec(spec_path: Path, check_spec_json: Optional[dict] = None) -> Optional[ParsedSpec]:
    """Direct v3 `.wrela` surface recognizer (fallback when `wrela check-spec` is v2-only,
    and compatible once `wrela-spec` v3 lowering lands)."""
    if not spec_path.is_file():
        return None
    raw = spec_path.read_text(encoding="utf-8")
    clean = _strip_wrela_comments(raw)

    # 1. `Bytes` dynamic output filter (`specs/v3/bytes_filter.wrela`)
    m_bytes = re.search(
        r"\bspec\s+(\w+)\s*\{.*?\binput\s+\w+\s*:\s*Bytes\s*\[\s*(\d+)\s*\.\.\s*(\d+)\s*\].*?"
        r"\binput\s+\w+\s*:\s*U8\b.*?\boutput\s+\w+\s*:\s*Bytes\s*\[\s*(\d+)\s*\.\.\s*(\d+)\s*\]",
        clean,
        re.S,
    )
    if m_bytes:
        name = m_bytes.group(1)
        min_len, max_len = int(m_bytes.group(2)), int(m_bytes.group(3))
        budget = _parse_v3_linear_budget(clean, 16, 32)
        return ParsedSpec(
            kind="v3_pure",
            lowered_lean="",
            task_family="v3_bytes_filter",
            task_param=name,
            min_len=min_len,
            max_len=max_len,
            budget=budget,
            extra={
                "spec_name": name,
                "out_min": int(m_bytes.group(4)),
                "out_max": int(m_bytes.group(5)),
                "check_spec_json": check_spec_json,
            },
        )

    # 2. `extern` / `vocab Postgres` + `vocab RabbitMQ` worker (`specs/v3/rmq_pg_worker.wrela`)
    m_mach = re.search(r"\bmachine\s+(\w+)\s*\{", clean)
    if m_mach and (
        ("use vocab Postgres" in clean and "use vocab RabbitMQ" in clean)
        or ("pg_commit" in clean and "rmq_ack" in clean and "on begin_delivery" in clean)
    ):
        name = m_mach.group(1)
        max_msg_id = _parse_v3_param_int(clean, "max_msg_id", 64)
        budget = _parse_v3_linear_budget(clean, 0, 512)
        m_eff = re.search(r"budget\s+effects\s*<=\s*(\d+)", clean)
        max_effects = int(m_eff.group(1)) if m_eff else 4
        return ParsedSpec(
            kind="v3_machine",
            lowered_lean="",
            task_family="v3_rmq_pg_worker",
            task_param=str(max_msg_id),
            min_len=3,
            max_len=3,
            budget=budget,
            extra={
                "spec_name": name,
                "max_msg_id": max_msg_id,
                "max_effects": max_effects,
                "check_spec_json": check_spec_json,
            },
        )

    # 3. `secret` + `declassify` + `hyper` constant-time auction (`specs/v3/sealed_auction.wrela`)
    if m_mach and (
        "secret" in clean
        and "declassify" in clean
        and "hyper" in clean
        and "on bid" in clean
        and "on close" in clean
    ):
        name = m_mach.group(1)
        budget = _parse_v3_linear_budget(clean, 0, 256)
        m_rec = re.search(r"recover\s+within\s+(\d+)\s+steps", clean)
        recover_k = int(m_rec.group(1)) if m_rec else 1
        return ParsedSpec(
            kind="v3_machine",
            lowered_lean="",
            task_family="v3_sealed_auction",
            task_param=str(recover_k),
            min_len=4,
            max_len=4,
            budget=budget,
            extra={
                "spec_name": name,
                "recover_k": recover_k,
                "check_spec_json": check_spec_json,
            },
        )

    # 4. Productive `stream` incremental `len(delta)` running sum (`specs/v3/dbsp_running_sum.wrela`)
    m_stream = re.search(r"\bstream\s+(\w+)\s*\{", clean)
    if m_stream and "on chunk" in clean and "delta" in clean:
        name = m_stream.group(1)
        buckets = _parse_v3_param_int(clean, "buckets", 64)
        max_diff = _parse_v3_param_int(clean, "max_diff", 1_000_000)
        max_total = _parse_v3_param_int(clean, "max_total", 1_000_000_000_000)
        m_dlen = re.search(r"input\s+delta\s*:\s*Array<[^>]+>\s*\[\s*(\d+)\s*\.\.\s*(\d+)\s*\]", clean)
        min_d = int(m_dlen.group(1)) if m_dlen else 1
        max_d = int(m_dlen.group(2)) if m_dlen else 256
        budget = _parse_v3_linear_budget(clean, 16, 32)
        m_within = re.search(
            r"within\s+(\d+)\s*\*\s*len\s*\([^)]+\)\s*\+\s*(\d+)\s+steps",
            clean,
        )
        within_slope = int(m_within.group(1)) if m_within else 32
        within_const = int(m_within.group(2)) if m_within else 64
        return ParsedSpec(
            kind="v3_stream",
            lowered_lean="",
            task_family="v3_dbsp_running_sum",
            task_param=str(buckets),
            min_len=min_d,
            max_len=max_d,
            budget=budget,
            extra={
                "spec_name": name,
                "buckets": buckets,
                "max_diff": max_diff,
                "max_total": max_total,
                "within_slope": within_slope,
                "within_const": within_const,
                "check_spec_json": check_spec_json,
            },
        )

    # 5. Quantized float-free `Fixed<scale>` ML scorer (`specs/v3/ml_scorer.wrela`)
    m_ml = re.search(
        r"\bspec\s+(\w+)\s*\{.*?\binput\s+\w+\s*:\s*Array<\s*Fixed<\s*(\d+)\s*>\s*>\s*\[\s*(\d+)\s*\.\.\s*(\d+)\s*\]",
        clean,
        re.S,
    )
    if m_ml and "output score" in clean and "output decision" in clean:
        name = m_ml.group(1)
        scale = int(m_ml.group(2))
        min_len, max_len = int(m_ml.group(3)), int(m_ml.group(4))
        budget = _parse_v3_linear_budget(clean, 32, 128)
        return ParsedSpec(
            kind="v3_pure",
            lowered_lean="",
            task_family="v3_ml_scorer",
            task_param=str(scale),
            min_len=min_len,
            max_len=max_len,
            budget=budget,
            extra={
                "spec_name": name,
                "scale": scale,
                "check_spec_json": check_spec_json,
            },
        )

    # 6. Online-learning bounded `Fixed<scale>` weights bandit (`specs/v3/online_bandit.wrela`)
    if m_mach and (
        "Fixed<" in clean
        and "on select" in clean
        and "on observe" in clean
        and "weights" in clean
    ):
        name = m_mach.group(1)
        arms = _parse_v3_param_int(clean, "arms", 4)
        min_w = _parse_v3_param_int(clean, "min_weight", -10000)
        max_w = _parse_v3_param_int(clean, "max_weight", 10000)
        step_cap = _parse_v3_param_int(clean, "step_cap", 100)
        max_pulls = _parse_v3_param_int(clean, "max_pulls", 1_000_000_000)
        m_sc = re.search(r"Fixed<\s*(\d+)\s*>", clean)
        scale = int(m_sc.group(1)) if m_sc else 1000
        budget = _parse_v3_linear_budget(clean, 0, 256)
        return ParsedSpec(
            kind="v3_machine",
            lowered_lean="",
            task_family="v3_online_bandit",
            task_param=str(arms),
            min_len=2 * arms + 1,
            max_len=2 * arms + 1,
            budget=budget,
            extra={
                "spec_name": name,
                "arms": arms,
                "min_weight": min_w,
                "max_weight": max_w,
                "step_cap": step_cap,
                "max_pulls": max_pulls,
                "scale": scale,
                "check_spec_json": check_spec_json,
            },
        )

    # 7. Causal pricing with Pearl do-interventions (`specs/v3/causal_pricing.wrela`)
    m_cp = re.search(r"\bspec\s+(\w+)\s*\{", clean)
    if m_cp and (
        "output quoted_price" in clean
        and "output expected_demand" in clean
        and "protected_group" in clean
        and "do(" in clean
    ):
        name = m_cp.group(1)
        budget = _parse_v3_linear_budget(clean, 0, 256)
        return ParsedSpec(
            kind="v3_pure",
            lowered_lean="",
            task_family="v3_causal_pricing",
            task_param=name,
            min_len=1,
            max_len=1,
            budget=budget,
            extra={
                "spec_name": name,
                "check_spec_json": check_spec_json,
            },
        )

    return None


def load_spec(spec_path: Path, root: Path) -> ParsedSpec:
    wrela_err: Optional[str] = None
    data: Optional[dict] = None
    try:
        wrela_bin = find_wrela_bin(root)
    except RuntimeError as exc:
        wrela_err = str(exc)
        wrela_bin = None

    if wrela_bin is not None:
        proc = subprocess.run(
            [str(wrela_bin), "check-spec", str(spec_path), "--json", "--root", str(root)],
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            data = json.loads(proc.stdout)
            lowered = data.get("lowered_lean")
            if lowered:
                try:
                    return parse_lowered_lean(lowered)
                except RuntimeError:
                    # Compatible with future `wrela-spec` v3 lowering into extended terms
                    pass
        else:
            wrela_err = f"wrela check-spec failed:\n{proc.stderr}{proc.stdout}"

    v3_spec = parse_v3_surface_spec(spec_path, check_spec_json=data)
    if v3_spec is not None:
        return v3_spec

    if wrela_err is not None:
        raise RuntimeError(wrela_err)
    raise RuntimeError(f"spec '{spec_path}' did not lower to a supported WrelaSpec")


def fmt_words_lean(words: List[int]) -> str:
    return "[" + ", ".join(f"0x{w & 0xFFFFFFFF:08x}#32" for w in words) + "]"


def _decode_word_to_noseed_proof(w: int) -> str:
    """Decode an emitted RV64IM / Zbb / RVV 32-bit instruction word into an O(1) Lean proof term
    of `isSeedWord w = false` via `decode_encode` / `decodeExt_encodeExt` (avoiding kernel WHNF `decode`)."""
    w &= 0xFFFFFFFF
    op = w & 0x7F
    rd = (w >> 7) & 0x1F
    f3 = (w >> 12) & 0x7
    rs1 = (w >> 15) & 0x1F
    rs2 = (w >> 20) & 0x1F
    f7 = (w >> 25) & 0x7F
    imm12 = (w >> 20) & 0xFFF

    if op == 0x33:
        if f7 == 0x05 and f3 in (5, 7):
            nm = "minu" if f3 == 5 else "maxu"
            return f"isSeedWord_encodeExt (.{nm} .x{rd} .x{rs1} .x{rs2}) (fun _ h => by cases h)"
        r_map = {
            (0x00, 0): "ADD", (0x20, 0): "SUB", (0x00, 1): "SLL", (0x00, 2): "SLT",
            (0x00, 3): "SLTU", (0x00, 4): "XOR", (0x00, 5): "SRL", (0x20, 5): "SRA",
            (0x00, 6): "OR", (0x00, 7): "AND",
            (0x01, 0): "MUL", (0x01, 1): "MULH", (0x01, 2): "MULHSU", (0x01, 3): "MULHU",
            (0x01, 4): "DIV", (0x01, 5): "DIVU", (0x01, 6): "REM", (0x01, 7): "REMU",
        }
        nm = r_map.get((f7, f3))
        if nm:
            return f"isSeedWord_encode (.{nm} .x{rd} .x{rs1} .x{rs2}) trivial"
    elif op == 0x13:
        if f3 == 1 and imm12 in (0x600, 0x601, 0x602):
            nm = {0x600: "clz", 0x601: "ctz", 0x602: "cpop"}[imm12]
            return f"isSeedWord_encodeExt (.{nm} .x{rd} .x{rs1}) (fun _ h => by cases h)"
        if f3 == 1 and ((w >> 26) & 0x3F) == 0:
            sh = (w >> 20) & 0x3F
            return f"isSeedWord_encode (.SLLI .x{rd} .x{rs1} {sh}#6) trivial"
        if f3 == 5 and ((w >> 26) & 0x3F) in (0x00, 0x10):
            sh = (w >> 20) & 0x3F
            nm = "SRLI" if ((w >> 26) & 0x3F) == 0 else "SRAI"
            return f"isSeedWord_encode (.{nm} .x{rd} .x{rs1} {sh}#6) trivial"
        i_map = {0: "ADDI", 2: "SLTI", 3: "SLTIU", 4: "XORI", 6: "ORI", 7: "ANDI"}
        nm = i_map.get(f3)
        if nm:
            return f"isSeedWord_encode (.{nm} .x{rd} .x{rs1} {imm12}#12) trivial"
    elif op == 0x37:
        return f"isSeedWord_encode (.LUI .x{rd} {(w >> 12) & 0xFFFFF}#20) trivial"
    elif op == 0x17:
        return f"isSeedWord_encode (.AUIPC .x{rd} {(w >> 12) & 0xFFFFF}#20) trivial"
    elif op == 0x03:
        l_map = {0: "LB", 1: "LH", 2: "LW", 3: "LD", 4: "LBU", 5: "LHU", 6: "LWU"}
        nm = l_map.get(f3)
        if nm:
            return f"isSeedWord_encode (.{nm} .x{rd} .x{rs1} {imm12}#12) trivial"
    elif op == 0x23:
        s_map = {0: "SB", 1: "SH", 2: "SW", 3: "SD"}
        nm = s_map.get(f3)
        simm = (((w >> 25) & 0x7F) << 5) | ((w >> 7) & 0x1F)
        if nm:
            return f"isSeedWord_encode (.{nm} .x{rs1} .x{rs2} {simm}#12) trivial"
    elif op == 0x63:
        b_map = {0: "BEQ", 1: "BNE", 4: "BLT", 5: "BGE", 6: "BLTU", 7: "BGEU"}
        nm = b_map.get(f3)
        bimm = (
            (((w >> 31) & 1) << 12)
            | (((w >> 7) & 1) << 11)
            | (((w >> 25) & 0x3F) << 5)
            | (((w >> 8) & 0xF) << 1)
        )
        if nm:
            return f"isSeedWord_encode (.{nm} .x{rs1} .x{rs2} {bimm}#13) rfl"
    elif op == 0x6F:
        jimm = (
            (((w >> 31) & 1) << 20)
            | (((w >> 12) & 0xFF) << 12)
            | (((w >> 20) & 1) << 11)
            | (((w >> 21) & 0x3FF) << 1)
        )
        return f"isSeedWord_encode (.JAL .x{rd} {jimm}#21) rfl"
    elif op == 0x67 and f3 == 0:
        return f"isSeedWord_encode (.JALR .x{rd} .x{rs1} {imm12}#12) trivial"
    elif op == 0x07 and f3 == 7:
        vm = "true" if ((w >> 25) & 1) == 1 else "false"
        return f"isSeedWord_encodeExt (.vle64 {rd}#5 .x{rs1} {vm}) (fun _ h => by cases h)"
    elif op == 0x27 and f3 == 7:
        vm = "true" if ((w >> 25) & 1) == 1 else "false"
        return f"isSeedWord_encodeExt (.vse64 {rd}#5 .x{rs1} {vm}) (fun _ h => by cases h)"
    elif op == 0x57:
        f6 = (w >> 26) & 0x3F
        vm = "true" if ((w >> 25) & 1) == 1 else "false"
        if f3 == 7 and ((w >> 31) & 1) == 0:
            vtypei = (w >> 20) & 0x7FF
            return f"isSeedWord_encodeExt (.vsetvli .x{rd} .x{rs1} {vtypei}#11) (fun _ h => by cases h)"
        if f3 == 0 and f6 == 0x00:
            return f"isSeedWord_encodeExt (.vadd_vv {rd}#5 {rs2}#5 {rs1}#5 {vm}) (fun _ h => by cases h)"
        if f3 == 2 and f6 == 0x25:
            return f"isSeedWord_encodeExt (.vmul_vv {rd}#5 {rs2}#5 {rs1}#5 {vm}) (fun _ h => by cases h)"
        if f3 == 2 and f6 == 0x00:
            return f"isSeedWord_encodeExt (.vredsum_vs {rd}#5 {rs2}#5 {rs1}#5 {vm}) (fun _ h => by cases h)"
        if f3 == 2 and f6 == 0x10 and rs1 == 0:
            return f"isSeedWord_encodeExt (.vmv_x_s .x{rd} {rs2}#5) (fun _ h => by cases h)"
        if f3 == 3 and f6 == 0x17:
            return f"isSeedWord_encodeExt (.vmv_v_i {rd}#5 {rs1}#5) (fun _ h => by cases h)"
    raise RuntimeError(f"cannot emit fast noSeed proof for instruction word 0x{w:08x}")


def _emit_candidate_words_noseed_block(words: List[int]) -> str:
    """Emit O(n) kernel-light `candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false`."""
    uses_ext = any((w & 0x7F) in (0x07, 0x27, 0x57) or ((w & 0x7F) == 0x13 and ((w >> 12) & 7) == 1 and ((w >> 20) & 0xFFF) in (0x600, 0x601, 0x602)) or ((w & 0x7F) == 0x33 and ((w >> 25) & 0x7F) == 0x05) for w in words)
    lines = [
        "",
        "private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :",
        "    isSeedWord (encode i) = false := by",
        "  unfold isSeedWord; rw [decode_encode i hv]",
    ]
    if uses_ext:
        lines.extend([
            "",
            "private theorem isSeedWord_encodeExt (e : ExtInstr) (h : ∀ r, e ≠ .seed r) :",
            "    isSeedWord (encodeExt e) = false := by",
            "  unfold isSeedWord",
            "  cases decode (encodeExt e) with",
            "  | some _ => rfl",
            "  | none =>",
            "    rw [decodeExt_encodeExt e]",
            "    cases e with",
            "    | seed r => exact absurd rfl (h r)",
            "    | _ => rfl",
        ])
    branches = " | ".join(["rfl"] * len(words))
    lines.extend([
        "",
        "private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by",
        "  intro w hw",
        "  simp only [candidateWords, List.mem_cons, List.not_mem_nil, or_false] at hw",
        f"  rcases hw with {branches}",
    ])
    for w in words:
        lines.append(f"  · exact {_decode_word_to_noseed_proof(w)}")
    return "\n".join(lines) + "\n"


def _inject_fast_noseed(sol: str, words: List[int]) -> str:
    """If `sol` references `candidateWords_noSeed`, inject the O(n) helper block right after `candidate_cost_exact`."""
    if "candidateWords_noSeed" not in sol:
        return sol
    marker = "theorem candidate_cost_exact :"
    idx = sol.find(marker)
    if idx < 0:
        raise RuntimeError("missing candidate_cost_exact anchor for candidateWords_noSeed injection")
    nl = sol.find("\n", idx)
    if nl < 0:
        nl = len(sol)
    block = _emit_candidate_words_noseed_block(words)
    return sol[: nl + 1] + block + sol[nl + 1 :]


# ---------------------------------------------------------------------------
# Shared Lean 4 helper blocks (opaque step combinators keep con-leche < 1s!)
# ---------------------------------------------------------------------------

STEP_OPAQUE_HELPERS = """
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

private theorem costVec_le_add_le {c0 c1 c2 d1 d2 d : CostVec}
    (h1 : c1.le (c0 + d1)) (h2 : c2.le (c1 + d2)) (hd : (d1 + d2).le d) :
    c2.le (c0 + d) :=
  CostVec.le_trans h2 (CostVec.le_trans (CostVec.add_le_add h1 (CostVec.le_refl d2))
    (by rw [CostVec.add_assoc]; exact CostVec.add_le_add (CostVec.le_refl c0) hd))

private theorem costVec_le_of_eq_add {c0 c1 d1 d : CostVec}
    (h1 : c1 = c0 + d1) (hd : d1.le d) : c1.le (c0 + d) := by
  rw [h1]; exact CostVec.add_le_add (CostVec.le_refl c0) hd
"""

COMMON_PURE_HELPERS = """
private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

private theorem eval_lin_bound (m c n : Nat) :
    AxisBound.eval { linNum := m, linDen := 1, logMul := 0, quadMul := 0, constVal := c } n = m * n + c := by
  unfold AxisBound.eval
  rw [ceilDiv_one, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]

private theorem getD_eq {xs : List Word} {i : Nat} (hi : i < xs.length) :
    xs.getD i 0#64 = xs[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt x.isLt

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

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide))
"""

ORDER_HELPERS = """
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
"""

CMP_BRIDGE_LEMMA = """
private theorem not_ult_eq_ule (a b : Word) : (!BitVec.ult b a) = BitVec.ule a b := by
  unfold BitVec.ult BitVec.ule
  by_cases h : a.toNat ≤ b.toNat
  · have h2 : ¬ (b.toNat < a.toNat) := by omega
    simp [h, h2]
  · have h2 : b.toNat < a.toNat := by omega
    simp [h, h2]
"""


# ---------------------------------------------------------------------------
# Budget & NonVacuous proof emitters for v2 specs
# ---------------------------------------------------------------------------

def pure_linear_budget(spec: ParsedSpec, use_symexec_ceil: bool = False) -> str:
    ceil_thm = "WrelaSymExec.ceilDiv_one" if use_symexec_ceil else "ceilDiv_one"
    if use_symexec_ceil:
        return f"""
theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, {ceil_thm}]
  omega
"""
    return f"""
theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, {ceil_thm}]
  omega
"""


def pure_nonvacuous_1arr(spec: ParsedSpec, has_scalar: bool, bad_kind: str) -> str:
    """Emits a fast sorry-free `spec_non_vacuous` for any 1-array pure spec."""
    scalars_init = "[0#64]" if has_scalar else "[]"
    # Construct pureDomain witness for inp0 := { arrays := [List.replicate minLen 0#64], scalars := ... }
    req_proof = "fun _ hp => by cases hp"
    if spec.task_family == "binary_search":
        req_proof = """fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      intro i _ _ j _ _
      simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]
      have h0 : ∀ k : Nat, (List.replicate """ + str(spec.min_len) + """ 0#64).getD k 0#64 = 0#64 := fun k => by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      rw [h0, h0]; rfl"""

    if bad_kind == "lt_len":
        # Outword = len(xs) violates outWord 0 < len(xs) directly without unfolding evalPred via simp
        bad_proof = """  · intro inp _
    refine ⟨[BitVec.ofNat 64 (inp.arrays.getD 0 []).length], rfl, fun hens => ?_⟩
    have h1 := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
    exact Nat.lt_irrefl _ (of_decide_eq_true h1)"""
    elif bad_kind == "le_one":
        # Outword = 2#64 violates outWord 0 <= 1#64 directly
        bad_proof = """  · intro inp _
    refine ⟨[2#64], rfl, fun hens => ?_⟩
    have h1 := hens.2 (.cmp .le (.outWord 0) (.lit 1#64)) (List.mem_cons_self ..)
    exact Bool.noConfusion h1"""
    elif bad_kind == "first_index":
        # Outword = xs.length + 1 violates both out < len and out == len
        bad_proof = """  · intro inp hdom
    rcases hdom with ⟨_, _, _, _, haLen, _, hbounds, _, _⟩
    cases ha : inp.arrays with
    | nil => simp [ha] at haLen
    | cons xs rest =>
      cases rest with
      | cons _ _ => simp [ha] at haLen
      | nil =>
        have hb0 := hbounds 0 (by decide) (by simp [ha])
        simp only [ha, List.getElem_cons_zero] at hb0
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        refine ⟨[BitVec.ofNat 64 (xs.length + 1)], rfl, fun hens => ?_⟩
        have h1 := hens.2 _ (List.mem_cons_self ..)
        simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, ha, List.getD_cons_zero] at h1
        have hlt1 : (BitVec.ofNat 64 (xs.length + 1)).toNat = xs.length + 1 := by
          unfold MAX_ARRAY_LEN at hmax; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hlt2 : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
          unfold MAX_ARRAY_LEN at hmax; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rcases h1 with ⟨⟨hlt, _⟩, _⟩ | ⟨heq, _⟩
        · unfold BitVec.ult at hlt; rw [hlt1, hlt2] at hlt; simp at hlt; omega
        · have heq' := congrArg BitVec.toNat (eq_of_beq heq); rw [hlt1, hlt2] at heq'; omega"""
    elif bad_kind == "eq_expr":
        # Outword = rhs + 1#64 violates outWord 0 == rhs
        bad_proof = """  · intro inp _
    let rhs := match (""" + spec.lowered_lean + """) with
      | .pure d => match d.ensures with
        | (.cmp .eq _ r) :: _ => evalExpr (EvalEnv.ofPure inp []) r
        | _ => 0#64
      | _ => 0#64
    refine ⟨[rhs + 1#64], rfl, fun hens => ?_⟩
    have h1 := hens.2 _ (List.mem_cons_self ..)
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1
    have heq : rhs + 1#64 = rhs := eq_of_beq h1
    have h1n := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add] at h1n
    have hv1 : (1#64 : Word).toNat = 1 := rfl
    rw [hv1] at h1n
    have hlt := rhs.isLt
    omega"""
    elif bad_kind == "le_len":
        # Outword = xs.length + 1 violates outWord 0 <= len(xs)
        bad_proof = """  · intro inp hdom
    rcases hdom with ⟨_, _, _, _, haLen, _, hbounds, _, _⟩
    cases ha : inp.arrays with
    | nil => simp [ha] at haLen
    | cons xs rest =>
      cases rest with
      | cons _ _ => simp [ha] at haLen
      | nil =>
        have hb0 := hbounds 0 (by decide) (by simp [ha])
        simp only [ha, List.getElem_cons_zero] at hb0
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        refine ⟨[BitVec.ofNat 64 (xs.length + 1)], rfl, fun hens => ?_⟩
        have h1 := hens.2 _ (List.mem_cons_self ..)
        simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, ha, List.getD_cons_zero] at h1
        have hlt1 : (BitVec.ofNat 64 (xs.length + 1)).toNat = xs.length + 1 := by
          unfold MAX_ARRAY_LEN at hmax; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hlt2 : (BitVec.ofNat 64 xs.length).toNat = xs.length := by
          unfold MAX_ARRAY_LEN at hmax; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [BitVec.ule, hlt1, hlt2, decide_eq_true_eq] at h1; omega"""
    else:
        raise RuntimeError(f"unknown bad_kind: {bad_kind}")

    return f"""
theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} := by
  apply Wrela.Semantics.pureSpecNonVacuous_of_witness _
    {{ arrays := [List.replicate {spec.min_len} 0#64], scalars := {scalars_init} }}
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, {req_proof}⟩
    intro i hi _
    cases i with
    | zero =>
      change 1 ≤ {spec.min_len} ∧ {spec.min_len} ≤ (List.replicate {spec.min_len} 0#64).length ∧
        (List.replicate {spec.min_len} 0#64).length ≤ {spec.max_len} ∧ {spec.max_len} ≤ MAX_ARRAY_LEN
      rw [List.length_replicate]
      exact ⟨by decide, Nat.le_refl _, by decide, by decide⟩
    | succ _ => exact absurd (Nat.lt_of_succ_lt_succ hi) (Nat.not_lt_zero _)
{bad_proof}
"""


# ---------------------------------------------------------------------------
# Family 1 & 2: argmin / argmax (fast stdlib, fast standalone, naive)
# ---------------------------------------------------------------------------

def extremum_branch_info(family: str, tie: str) -> Tuple[int, str, str, str, str, str, str]:
    is_min = (family == "argmin")
    is_largest = (tie == "largest")
    if is_min and not is_largest:
        return (BGEU(29, 5, 12), "step_BGEU", ".BGEU .x29 .x5 12#13",
                "(!BitVec.ult cur best)", "(fun a b => BitVec.ule a b = true)",
                "(fun a b => BitVec.ult a b = true)", "min_small")
    elif is_min and is_largest:
        return (BLTU(5, 29, 12), "step_BLTU", ".BLTU .x5 .x29 12#13",
                "(BitVec.ult best cur)", "(fun a b => BitVec.ule a b = true)",
                "(fun a b => BitVec.ult a b = true)", "min_large")
    elif (not is_min) and not is_largest:
        return (BGEU(5, 29, 12), "step_BGEU", ".BGEU .x5 .x29 12#13",
                "(!BitVec.ult best cur)", "(fun a b => BitVec.ule b a = true)",
                "(fun a b => BitVec.ult b a = true)", "max_small")
    else:
        return (BLTU(29, 5, 12), "step_BLTU", ".BLTU .x29 .x5 12#13",
                "(BitVec.ult cur best)", "(fun a b => BitVec.ule b a = true)",
                "(fun a b => BitVec.ult b a = true)", "max_large")


def compile_extremum_fast_stdlib(spec: ParsedSpec, stdlib: str) -> Tuple[List[int], CostBound, str]:
    tie = spec.task_param or "smallest"
    w7 = BGEU(29, 5, 12) if spec.task_family == "argmin" else BGEU(5, 29, 12)
    words = [
        LD(5, 10, 0), ADDI(6, 10, 0), SLLI(11, 11, 3), ADD(11, 10, 11),
        ADDI(7, 10, 8), BGEU(7, 11, 28), LD(29, 7, 0), w7,
        ADDI(5, 29, 0), ADDI(6, 7, 0), ADDI(7, 7, 8), BLTU(7, 11, -20),
        SUB(10, 6, 10), SRLI(10, 10, 3), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(3, 3, 1, 0, 2, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    wrapper = f"{stdlib}.extremum_fast_argmin" if spec.task_family == "argmin" else f"{stdlib}.extremum_fast_argmax"

    sol = f"""import Wrela.Constitution.Bridge
import {stdlib}

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open {stdlib}

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound :=
  {wrapper} {spec.min_len} {spec.max_len} _ candidateWords candidateCostBound rfl rfl

theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, ceilDiv, beq_iff_eq, Nat.one_ne_zero,
    ↓reduceIte, Nat.add_sub_cancel, Nat.div_one]
  omega
{pure_nonvacuous_1arr(spec, False, "lt_len")}"""
    return words, cost, sol


def _extremum_denote_wrap(family: str, tie: str, is_largest: bool) -> str:
    is_min = (family == "argmin")
    if is_min:
        ens_forall_show = "show BitVec.ule (xs.getD (s_fin.getReg .x10).toNat 0#64) (xs.getD (BitVec.ofNat 64 j).toNat 0#64) = true"
        ens_forall_rw = (
            "rw [bv64_toNat_ofNat_lt j (Nat.le_trans (Nat.le_of_lt hjlt) hmax), getD_eq hb, getD_eq hjlt]\n"
            "              exact hle j hjlt"
        )
        tie_change = "change BitVec.ule (xs.getD v.toNat 0#64) (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) = true at hbi_ev"
        tie_rw = (
            "rw [bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax), getD_eq hvlt, getD_eq hb] at hbi_ev"
        )
    else:
        ens_forall_show = "show BitVec.ule (xs.getD (BitVec.ofNat 64 j).toNat 0#64) (xs.getD (s_fin.getReg .x10).toNat 0#64) = true"
        ens_forall_rw = (
            "rw [bv64_toNat_ofNat_lt j (Nat.le_trans (Nat.le_of_lt hjlt) hmax), getD_eq hjlt, getD_eq hb]\n"
            "              exact hle j hjlt"
        )
        tie_change = "change BitVec.ule (xs.getD (BitVec.ofNat 64 (s_fin.getReg .x10).toNat).toNat 0#64) (xs.getD v.toNat 0#64) = true at hbi_ev"
        tie_rw = (
            "rw [bv64_toNat_ofNat_lt _ (Nat.le_trans (Nat.le_of_lt hb) hmax), getD_eq hb, getD_eq hvlt] at hbi_ev"
        )

    ens_block = f"""        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · show BitVec.ult (s_fin.getReg .x10) (BitVec.ofNat 64 xs.length) = true
            unfold BitVec.ult; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hb
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · intro j _ hjlt
              change j < (BitVec.ofNat 64 xs.length).toNat at hjlt
              rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
              {ens_forall_show}
              {ens_forall_rw}
            · exact absurd hp'' List.not_mem_nil"""

    if tie == "any":
        return f"""        refine ⟨rfl, ?_⟩
{ens_block}"""
    elif tie == "smallest":
        return f"""        refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
{ens_block}
        · intro v hv hens
          change v.toNat < (s_fin.getReg .x10).toNat at hv
          have hvlt : v.toNat < xs.length := Nat.lt_trans hv hb
          have h2 := hens.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            change (s_fin.getReg .x10).toNat < (BitVec.ofNat 64 xs.length).toNat
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          {tie_change}
          {tie_rw}
          exact Nat.not_lt_of_ge (of_decide_eq_true hbi_ev) (of_decide_eq_true (hst v.toNat hvlt hv))"""
    else:  # largest
        return f"""        refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
{ens_block}
        · intro v hv hens
          change (s_fin.getReg .x10).toNat < v.toNat at hv
          have h1 := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (List.mem_cons_self ..)
          change BitVec.ult v (BitVec.ofNat 64 xs.length) = true at h1
          unfold BitVec.ult at h1; rw [bv64_toNat_ofNat_lt xs.length hmax] at h1
          have hvlt : v.toNat < xs.length := of_decide_eq_true h1
          have h2 := hens.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            change (s_fin.getReg .x10).toNat < (BitVec.ofNat 64 xs.length).toNat
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          {tie_change}
          {tie_rw}
          exact Nat.not_lt_of_ge (of_decide_eq_true hbi_ev) (of_decide_eq_true (hst v.toNat hvlt hv))"""


def compile_extremum_fast_standalone(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    tie = spec.task_param or "smallest"
    is_largest = (tie == "largest")
    w7, step_thm, instr_lean, _, le_rel, strict_rel, mode = extremum_branch_info(spec.task_family, tie)
    words = [
        LD(5, 10, 0), ADDI(6, 10, 0), SLLI(11, 11, 3), ADD(11, 10, 11),
        ADDI(7, 10, 8), BGEU(7, 11, 28), LD(29, 7, 0), w7,
        ADDI(5, 29, 0), ADDI(6, 7, 0), ADDI(7, 7, 8), BLTU(7, 11, -20),
        SUB(10, 6, 10), SRLI(10, 10, 3), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(3, 3, 1, 0, 2, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if mode == "min_small":
        h7_rs = ".x29 .x5"
        h7_expr = "(!BitVec.ult (xs[k]'hk) (xs[bi]'hbi_lt))"
        skip_true_le = "ule_of_not_ult (of_not_eq_true hcond)"
        skip_false_st = "of_not_eq_false hcond"
        upd_le = "ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)"
        upd_st = "ult_of_ult_ule hst_cur (hinv_le j hj)"
    elif mode == "max_small":
        h7_rs = ".x5 .x29"
        h7_expr = "(!BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk))"
        skip_true_le = "ule_of_not_ult (of_not_eq_true hcond)"
        skip_false_st = "of_not_eq_false hcond"
        upd_le = "ule_trans (hinv_le j hjk) (ule_of_ult hst_cur)"
        upd_st = "ult_of_ule_ult (hinv_le j hj) hst_cur"
    elif mode == "min_large":
        h7_rs = ".x5 .x29"
        h7_expr = "(BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans hle_cur (hinv_le j hjk)"
    else:
        h7_rs = ".x29 .x5"
        h7_expr = "(BitVec.ult (xs[k]'hk) (xs[bi]'hbi_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans (hinv_le j hjk) hle_cur"

    if not is_largest:
        join_st_field = f"(hst : ∀ (j : Nat) (hj : j < bi1), {strict_rel} (xs[bi1]'hbi1_lt) (xs[j]'(Nat.lt_trans hj hbi1_lt)))"
        join_inv_st_arg = f"(hinv_st : ∀ (j : Nat) (hj : j < bi), {strict_rel} (xs[bi]'(Nat.lt_trans hbi hk)) (xs[j]'(Nat.lt_trans hj (Nat.lt_trans hbi hk))))"
        loop_st_field = f"(hst : ∀ (j : Nat) (hj : j < xs.length), j < bi' → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        loop_inv_st_arg = f"(∀ (j : Nat) (hj : j < bi), {strict_rel} (xs[bi]'(Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum)))) (xs[j]'(Nat.lt_trans hj (Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum))))))"
        run_st_field = f"(hst : ∀ (j : Nat) (hj : j < xs.length), j < (s_fin.getReg .x10).toNat → {strict_rel} (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj))"
        skip_true_st_proof = "hinv_st"
        skip_true_st_tac = ""
        upd_cur_have = f"have hst_cur : {strict_rel} (xs[k]'hk) (xs[bi]'hbi_lt) := {skip_false_st}"
        upd_st_expr = f"fun j hj => {upd_st}"
        upd_st_tac = ""
        end_st_zero = "fun j _ hlt => hinv1_st j hlt"
        pro_st_base = "(fun _ hj => absurd hj (Nat.not_lt_zero _))"
        run_st_loop = "fun j hj hlt => hto.symm ▸ hstd j hj (hto ▸ hlt)"
        single_st_proof = "fun _ _ hlt => absurd (hto ▸ hlt) (Nat.not_lt_zero _)"
    else:
        join_st_field = f"(hst : ∀ (j : Nat) (hj : j < k + 1), bi1 < j → {strict_rel} (xs[bi1]'hbi1_lt) (xs[j]'(Nat.lt_of_lt_of_le hj hk)))"
        join_inv_st_arg = f"(hinv_st : ∀ (j : Nat) (hj : j < k), bi < j → {strict_rel} (xs[bi]'(Nat.lt_trans hbi hk)) (xs[j]'(Nat.lt_trans hj hk)))"
        loop_st_field = f"(hst : ∀ (j : Nat) (hj : j < xs.length), bi' < j → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        loop_inv_st_arg = f"(∀ (j : Nat) (hj : j < k), bi < j → {strict_rel} (xs[bi]'(Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum)))) (xs[j]'(Nat.lt_trans hj (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum)))))"
        run_st_field = f"(hst : ∀ (j : Nat) (hj : j < xs.length), (s_fin.getReg .x10).toNat < j → {strict_rel} (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj))"
        skip_true_st_proof = "?_"
        skip_true_st_tac = f"""
    · intro j hj hgt
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk => exact hinv_st j hjk hgt
      | inr hjeq => subst hjeq; exact {skip_true_st}"""
        upd_cur_have = f"have hle_cur : {le_rel} (xs[k]'hk) (xs[bi]'hbi_lt) := {skip_false_le}"
        upd_st_expr = "fun j hj hgt => absurd hgt (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj))"
        upd_st_tac = ""
        end_st_zero = "fun j hj hgt => hinv1_st j (hk1_eq.symm ▸ hj) hgt"
        pro_st_base = "(fun j hj hgt => absurd hgt (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj)))"
        run_st_loop = "fun j hj hgt => hto.symm ▸ hstd j hj (hto ▸ hgt)"
        single_st_proof = "fun j hj hgt => absurd (hto ▸ hgt) (Nat.not_lt_of_ge (Nat.le_of_lt_succ (show j < 1 from hlen1 ▸ hj)))"

    denote_wrap = _extremum_denote_wrap(spec.task_family, tie, is_largest)

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{ORDER_HELPERS}
private theorem cost_step_add (r : Nat) :
    (({{ alu := 3, mem := 1, branch := 2, mulDiv := 0 }} : CostVec) +
     ({{ alu := 3 * r, mem := r, branch := 2 * r, mulDiv := 0 }} : CostVec)).le
    {{ alu := 3 * (r + 1), mem := r + 1, branch := 2 * (r + 1), mulDiv := 0 }} :=
  ⟨Nat.le_of_eq (by change 3 + 3 * r = 3 * (r + 1); rw [Nat.mul_succ, Nat.add_comm]),
   Nat.le_of_eq (Nat.add_comm 1 r),
   Nat.le_of_eq (by change 2 + 2 * r = 2 * (r + 1); rw [Nat.mul_succ, Nat.add_comm]),
   Nat.le_refl 0⟩

private theorem cost_fin_le (n : Nat) (h1 : 1 ≤ n) :
    (({{ alu := 4, mem := 1, branch := 1, mulDiv := 0 }} : CostVec) +
     ({{ alu := 3 * (n - 1), mem := n - 1, branch := 2 * (n - 1), mulDiv := 0 }} : CostVec) +
     ({{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }} : CostVec)).le (candidateCostBound.eval n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 4 + 3 * (n - 1) + 2 ≤ AxisBound.eval {{ linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }} n
    rw [eval_lin_bound]; omega
  · change 1 + (n - 1) + 0 ≤ AxisBound.eval {{ linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }} n
    rw [eval_lin_bound]; omega
  · change 1 + 2 * (n - 1) + 1 ≤ AxisBound.eval {{ linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }} n
    rw [eval_lin_bound]; omega
  · exact Nat.zero_le _

private theorem hcode0  : loadWords CODE_BASE candidateWords CODE_BASE           = some (encode (.LD   .x5  .x10 0#12)) := fetch_at 0  _ _ rfl rfl (by decide)
private theorem hcode1  : loadWords CODE_BASE candidateWords (CODE_BASE + 4#64)  = some (encode (.ADDI .x6  .x10 0#12)) := fetch_at 1  _ _ rfl rfl (by decide)
private theorem hcode2  : loadWords CODE_BASE candidateWords (CODE_BASE + 8#64)  = some (encode (.SLLI .x11 .x11 3#6))  := fetch_at 2  _ _ rfl rfl (by decide)
private theorem hcode3  : loadWords CODE_BASE candidateWords (CODE_BASE + 12#64) = some (encode (.ADD  .x11 .x10 .x11)) := fetch_at 3  _ _ rfl rfl (by decide)
private theorem hcode4  : loadWords CODE_BASE candidateWords (CODE_BASE + 16#64) = some (encode (.ADDI .x7  .x10 8#12)) := fetch_at 4  _ _ rfl rfl (by decide)
private theorem hcode5  : loadWords CODE_BASE candidateWords (CODE_BASE + 20#64) = some (encode (.BGEU .x7  .x11 28#13)) := fetch_at 5  _ _ rfl rfl (by decide)
private theorem hcode6  : loadWords CODE_BASE candidateWords (CODE_BASE + 24#64) = some (encode (.LD   .x29 .x7  0#12)) := fetch_at 6  _ _ rfl rfl (by decide)
private theorem hcode7  : loadWords CODE_BASE candidateWords (CODE_BASE + 28#64) = some (encode ({instr_lean})) := fetch_at 7  _ _ rfl rfl (by decide)
private theorem hcode8  : loadWords CODE_BASE candidateWords (CODE_BASE + 32#64) = some (encode (.ADDI .x5  .x29 0#12)) := fetch_at 8  _ _ rfl rfl (by decide)
private theorem hcode9  : loadWords CODE_BASE candidateWords (CODE_BASE + 36#64) = some (encode (.ADDI .x6  .x7  0#12)) := fetch_at 9  _ _ rfl rfl (by decide)
private theorem hcode10 : loadWords CODE_BASE candidateWords (CODE_BASE + 40#64) = some (encode (.ADDI .x7  .x7  8#12)) := fetch_at 10 _ _ rfl rfl (by decide)
private theorem hcode11 : loadWords CODE_BASE candidateWords (CODE_BASE + 44#64) = some (encode (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20)))) := fetch_at 11 _ _ rfl rfl (by decide)
private theorem hcode12 : loadWords CODE_BASE candidateWords (CODE_BASE + 48#64) = some (encode (.SUB  .x10 .x6  .x10)) := fetch_at 12 _ _ rfl rfl (by decide)
private theorem hcode13 : loadWords CODE_BASE candidateWords (CODE_BASE + 52#64) = some (encode (.SRLI .x10 .x10 3#6))  := fetch_at 13 _ _ rfl rfl (by decide)
private theorem hcode14 : loadWords CODE_BASE candidateWords (CODE_BASE + 56#64) = some (encode (.JALR .x0  .x1  0#12)) := fetch_at 14 _ _ rfl rfl (by decide)

private inductive EpiRes (s : MachineState) (bi : Nat) : Prop where
  | mk (s' : MachineState)
      (hrun : stepN 3 s = some s')
      (hpc : s'.pc = HALT_ADDR)
      (hx10 : s'.getReg .x10 = BitVec.ofNat 64 bi)
      (hcost : s'.cost = s.cost + {{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }})

private theorem extremum_epi (s : MachineState) (bi : Nat)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + 48#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hbi : bi ≤ MAX_ARRAY_LEN) :
    EpiRes s bi := by
  rcases mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact hcode12)) with
    ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 52#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  rcases mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact hcode13)) with
    ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩
  have hp2 : s2.pc = CODE_BASE + 56#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hx1' : s2.getReg .x1 = HALT_ADDR :=
    (reg_ne hr2 .x1 (by decide)).trans ((reg_ne hr1 .x1 (by decide)).trans hx1)
  have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact hcode14) (by rw [hx1']; rfl)
  rw [MachineState.setReg_x0] at hs3r
  rcases mk_step_pc hs3r with ⟨s3, hs3, hp3', _, _, hco3, hr3⟩
  refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
    by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
  have hx10_1 : s1.getReg .x10 = (IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE :=
    (reg_eq hr1).trans (by rw [hx6, hx10])
  have hx10_2 : s2.getReg .x10 = BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * bi)) - IN_BASE) 3 :=
    (reg_eq hr2).trans (by rw [hx10_1]; rfl)
  exact (hr3 .x10).trans (hx10_2.trans (epilogue_index_of_ptr bi hbi))

private inductive JoinRes (xs : List Word) (s : MachineState) (k : Nat) (hk : k < xs.length) : Prop where
  | mk (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (hbi1 : bi1 < k + 1) (hbi1_lt : bi1 < xs.length)
      (hrun : stepN st_mid s = some s_skip)
      (hpc : s_skip.pc = CODE_BASE + 40#64)
      (hcode : s_skip.code = loadWords CODE_BASE candidateWords)
      (hmem : s_skip.mem = initMemWords IN_BASE xs)
      (hx1 : s_skip.getReg .x1 = HALT_ADDR)
      (hx10 : s_skip.getReg .x10 = IN_BASE)
      (hx11 : s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
      (hx6 : s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1))
      (hx5 : s_skip.getReg .x5 = xs[bi1]'hbi1_lt)
      (hcost : s_skip.cost.le (s.cost + {{ alu := 2, mem := 1, branch := 1, mulDiv := 0 }}))
      (hle : ∀ (j : Nat) (hj : j < k + 1), {le_rel} (xs[bi1]'hbi1_lt) (xs[j]'(Nat.lt_of_lt_of_le hj hk)))
      {join_st_field}

private theorem extremum_iter_join (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN)
    (s : MachineState) (k bi : Nat) (hk : k < xs.length) (hbi : bi < k)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hsm : s.mem = initMemWords IN_BASE xs)
    (hpc : s.pc = CODE_BASE + 24#64)
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx10 : s.getReg .x10 = IN_BASE)
    (hx11 : s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
    (hx7 : s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k))
    (hx6 : s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi))
    (hx5 : s.getReg .x5 = xs[bi]'(Nat.lt_trans hbi hk))
    (hinv_le : ∀ (j : Nat) (hj : j < k), {le_rel} (xs[bi]'(Nat.lt_trans hbi hk)) (xs[j]'(Nat.lt_trans hj hk)))
    {join_inv_st_arg} :
    JoinRes xs s k hk := by
  have hbi_lt : bi < xs.length := Nat.lt_trans hbi hk
  rcases mk_step_reg (by decide) (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact hcode6)
    (by rw [hx7, add_zero_imm]; exact inBase_valid_dword k (Nat.lt_of_lt_of_le hk hmax))) with
    ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : s1.pc = CODE_BASE + 28#64 := hp1'.trans (congrArg (· + 4#64) hpc)
  have hcd1 : s1.code = loadWords CODE_BASE candidateWords := hcd1'.trans hsc
  have hm1 : s1.mem = initMemWords IN_BASE xs := hm1'.trans hsm
  have hx29 : s1.getReg .x29 = xs[k]'hk :=
    (reg_eq hr1).trans (by rw [hsm, hx7, add_zero_imm]; exact readDword_initPureMem xs k hk hmax)
  have hx5_1 : s1.getReg .x5 = xs[bi]'hbi_lt := (reg_ne hr1 .x5 (by decide)).trans hx5
  have hx1_1 : s1.getReg .x1 = HALT_ADDR := (reg_ne hr1 .x1 (by decide)).trans hx1
  have hx10_1 : s1.getReg .x10 = IN_BASE := (reg_ne hr1 .x10 (by decide)).trans hx10
  have hx11_1 : s1.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := (reg_ne hr1 .x11 (by decide)).trans hx11
  have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) := (reg_ne hr1 .x7 (by decide)).trans hx7
  have hx6_1 : s1.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) := (reg_ne hr1 .x6 (by decide)).trans hx6
  have hs2_raw := {step_thm} s1 {h7_rs} 12#13 (by rw [hcd1, hp1]; exact hcode7) (by decide) (fun _ => by rw [hp1]; rfl)
  have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hp1]; rfl
  have hs2_f : s1.pc + 4#64 = CODE_BASE + 32#64 := by rw [hp1]; rfl
  rw [hs2_t, hs2_f, hx29, hx5_1] at hs2_raw
  cases hcond : {h7_expr} with
  | true =>
    rw [hcond, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hs2_raw
    rcases mk_step_pc hs2_raw with ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
    refine ⟨2, s2, bi, Nat.lt_succ_of_lt hbi, hbi_lt,
      by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
      hp2', hcd2'.trans hcd1, hm2'.trans hm1,
      (hr2 .x1).trans hx1_1, (hr2 .x10).trans hx10_1, (hr2 .x11).trans hx11_1,
      (hr2 .x7).trans hx7_1, (hr2 .x6).trans hx6_1, (hr2 .x5).trans hx5_1,
      costVec_le_of_eq_add (hco2.trans (by rw [hco1, CostVec.add_assoc])) ⟨by decide, by decide, by decide, by decide⟩,
      ?_, {skip_true_st_proof}⟩
    · intro j hj
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hjk => exact hinv_le j hjk
      | inr hjeq =>
        subst hjeq
        exact {skip_true_le}{skip_true_st_tac}
  | false =>
    rw [hcond, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at hs2_raw
    rcases mk_step_pc hs2_raw with ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩
    have hcd2 : s2.code = loadWords CODE_BASE candidateWords := hcd2'.trans hcd1
    rcases mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact hcode8)) with
      ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩
    have hp3 : s3.pc = CODE_BASE + 36#64 := hp3'.trans (congrArg (· + 4#64) hp2')
    have hcd3 : s3.code = loadWords CODE_BASE candidateWords := hcd3'.trans hcd2
    rcases mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact hcode9)) with
      ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩
    {upd_cur_have}
    have hx7_3 : s3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) :=
      (reg_ne hr3 .x7 (by decide)).trans ((hr2 .x7).trans hx7_1)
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
      ?_, {upd_st_expr}⟩
    intro j hj
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
    | inl hjk => exact {upd_le}
    | inr hjeq => subst hjeq; exact ule_refl _{upd_st_tac}

private inductive LoopRes (xs : List Word) (s : MachineState) (rem : Nat) : Prop where
  | mk (steps : Nat) (s' : MachineState)
      (hrun : stepN steps s = some s')
      (hpc : s'.pc = CODE_BASE + 48#64)
      (hcode : s'.code = loadWords CODE_BASE candidateWords)
      (hx1 : s'.getReg .x1 = HALT_ADDR)
      (hx10 : s'.getReg .x10 = IN_BASE)
      (hcost : s'.cost.le (s.cost + {{ alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }}))
      (bi' : Nat) (hbi' : bi' < xs.length)
      (hx6 : s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi'))
      (hle : ∀ (j : Nat) (hj : j < xs.length), {le_rel} (xs[bi']'hbi') (xs[j]'hj))
      {loop_st_field}

private theorem extremum_loop (xs : List Word) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
      (hsum : k + rem = xs.length) (h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE xs →
      s.pc = CODE_BASE + 24#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
      (hbi : bi < k) →
      s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
      s.getReg .x5 = xs[bi]'(Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum))) →
      (∀ (j : Nat) (hj : j < k), {le_rel} (xs[bi]'(Nat.lt_trans hbi (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum)))) (xs[j]'(Nat.lt_trans hj (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h1r) (Nat.le_of_eq hsum))))) →
      {loop_inv_st_arg} →
      LoopRes xs s rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1r; exact absurd h1r (by decide)
  | succ rem' ih =>
    intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
    have hk_lt : k < xs.length := hsum ▸ Nat.lt_add_of_pos_right (Nat.succ_pos rem')
    rcases extremum_iter_join xs hmax s k bi hk_lt hbi hsc hsm hpc hx1 hx10 hx11 hx7 hx6 hx5 hinv_le hinv_st with
      ⟨st_mid, s_skip, bi1, hbi1, hbi1_lt, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
       hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩
    rcases mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact hcode10)) with
      ⟨s_inc, hs_inc, hp_inc', hcd_inc', hm_inc', hco_inc, hr_inc⟩
    have hp_inc : s_inc.pc = CODE_BASE + 44#64 := hp_inc'.trans (congrArg (· + 4#64) hsk_pc)
    have hcd_inc : s_inc.code = loadWords CODE_BASE candidateWords := hcd_inc'.trans hsk_code
    have hx7_inc : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) :=
      (reg_eq hr_inc).trans (by rw [hsk_x7]; exact ptr_add8 k (Nat.lt_of_lt_of_le hk_lt hmax))
    have hx11_inc : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) :=
      (reg_ne hr_inc .x11 (by decide)).trans hsk_x11
    rcases mk_step_pc
      (step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd_inc, hp_inc]; exact hcode11)
        (by decide) (fun _ => by rw [hp_inc]; rfl)) with
      ⟨s_br, hs_br, hp_br', hcd_br', hm_br', hco_br, hr_br⟩
    have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
      rw [hx7_inc, hx11_inc]; exact ptr_ult_iff (k + 1) xs.length (Nat.le_trans hk_lt hmax) hmax
    have hrun_iter : stepN (st_mid + 2) s = some s_br :=
      stepN_trans hrun_mid (by rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero])
    have hcost_br : s_br.cost.le (s.cost + {{ alu := 3, mem := 1, branch := 2, mulDiv := 0 }}) :=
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
        hcost_br,
        bi1, hbi1_lt,
        (hr_br .x6).trans ((reg_ne hr_inc .x6 (by decide)).trans hsk_x6),
        fun j hj => hinv1_le j (hk1_eq.symm ▸ hj),
        {end_st_zero}⟩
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
        costVec_le_add_le hcost_br hend_cost (cost_step_add (rem'' + 1)),
        bi', hbi', hend_x6, hend_le, hend_st⟩

private inductive ProRes (xs : List Word) (h1len : 1 ≤ xs.length) : Prop where
  | mk (p6 : MachineState)
      (hrun : stepN 6 (initPureState candidateWords {{ arrays := [xs], scalars := [] }}) = some p6)
      (hpc : p6.pc = if !decide (1 < xs.length) then CODE_BASE + 48#64 else CODE_BASE + 24#64)
      (hcode : p6.code = loadWords CODE_BASE candidateWords)
      (hmem : p6.mem = initMemWords IN_BASE xs)
      (hx1 : p6.getReg .x1 = HALT_ADDR)
      (hx10 : p6.getReg .x10 = IN_BASE)
      (hx11 : p6.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length))
      (hx7 : p6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1))
      (hx6 : p6.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0))
      (hx5 : p6.getReg .x5 = xs[0]'h1len)
      (hcost : p6.cost = {{ alu := 4, mem := 1, branch := 1, mulDiv := 0 }})

private theorem extremum_pro (xs : List Word) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    ProRes xs h1len := by
  let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [] }}
  rcases mk_step_reg (by decide)
    (step_LD s0 .x5 .x10 0#12 (by rw [initPureState_code, initPureState_pc]; exact hcode0) (by rw [initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by decide))) with
    ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩
  have hp1 : p1.pc = CODE_BASE + 4#64 := hp1'
  have hcd1 : p1.code = loadWords CODE_BASE candidateWords := hcd1'
  rcases mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact hcode1)) with
    ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩
  have hp2 : p2.pc = CODE_BASE + 8#64 := hp2'.trans (congrArg (· + 4#64) hp1)
  have hcd2 : p2.code = loadWords CODE_BASE candidateWords := hcd2'.trans hcd1
  rcases mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact hcode2)) with
    ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩
  have hp3 : p3.pc = CODE_BASE + 12#64 := hp3'.trans (congrArg (· + 4#64) hp2)
  have hcd3 : p3.code = loadWords CODE_BASE candidateWords := hcd3'.trans hcd2
  rcases mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact hcode3)) with
    ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩
  have hp4 : p4.pc = CODE_BASE + 16#64 := hp4'.trans (congrArg (· + 4#64) hp3)
  have hcd4 : p4.code = loadWords CODE_BASE candidateWords := hcd4'.trans hcd3
  rcases mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact hcode4)) with
    ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩
  have hp5 : p5.pc = CODE_BASE + 20#64 := hp5'.trans (congrArg (· + 4#64) hp4)
  have hcd5 : p5.code = loadWords CODE_BASE candidateWords := hcd5'.trans hcd4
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
    (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact hcode5) (by decide) (fun _ => by rw [hp5]; rfl)) with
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

private inductive RunRes (xs : List Word) : Prop where
  | mk (steps : Nat) (s_fin : MachineState)
      (hrun : stepN steps (initPureState candidateWords {{ arrays := [xs], scalars := [] }}) = some s_fin)
      (hpc : s_fin.pc = HALT_ADDR)
      (hcost : s_fin.cost.le (candidateCostBound.eval xs.length))
      (hb : (s_fin.getReg .x10).toNat < xs.length)
      (hle : ∀ (j : Nat) (hj : j < xs.length), {le_rel} (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj))
      {run_st_field}

private theorem extremum_run (xs : List Word) (h1len : 1 ≤ xs.length) (hmax : xs.length ≤ MAX_ARRAY_LEN) :
    RunRes xs := by
  rcases extremum_pro xs h1len hmax with
    ⟨p6, hrun_pro, hp6, hcd6, hm6, hx1_6, hx10_6, hx11_6, hx7_6, hx6_6, hx5_6, hp6_c⟩
  by_cases h1lt : 1 < xs.length
  · have hrem_pos : 1 ≤ xs.length - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt h1lt)
    have hsum : 1 + (xs.length - 1) = xs.length := Nat.add_sub_cancel' h1len
    rcases extremum_loop xs hmax (xs.length - 1) p6 1 0 hsum hrem_pos hcd6 hm6
        (by rw [hp6, decide_eq_true h1lt]; rfl) hx1_6 hx10_6 hx11_6 hx7_6 (by decide) hx6_6 hx5_6
        (fun j hj => by cases j with | zero => exact ule_refl _ | succ _ => exact absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero _))
        {pro_st_base} with
      ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, bi', hbi', hx6d, hled, hstd⟩
    rcases extremum_epi sd bi' hcd hpd hx1d hx10d hx6d (Nat.le_trans (Nat.le_of_lt hbi') hmax) with
      ⟨s_fin, hre, hpf, hx10f, hcf⟩
    have hto : (s_fin.getReg .x10).toNat = bi' := hx10f ▸ bv64_toNat_ofNat_lt bi' (Nat.le_trans (Nat.le_of_lt hbi') hmax)
    refine ⟨(6 + stl) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf,
      CostVec.le_trans (by rw [hcf]; rw [hp6_c] at hcod; exact CostVec.add_le_add hcod (CostVec.le_refl _)) (cost_fin_le xs.length h1len),
      hto.symm ▸ hbi',
      fun j hj => hto.symm ▸ hled j hj,
      {run_st_loop}⟩
  · have hlen1 : xs.length = 1 := Nat.le_antisymm (Nat.le_of_not_lt h1lt) h1len
    rcases extremum_epi p6 0 hcd6 (by rw [hp6, decide_eq_false h1lt]; rfl) hx1_6 hx10_6 hx6_6 (by decide) with
      ⟨s_fin, hre, hpf, hx10f, hcf⟩
    have hto : (s_fin.getReg .x10).toNat = 0 := congrArg BitVec.toNat hx10f
    refine ⟨6 + 3, s_fin, stepN_trans hrun_pro hre, hpf,
      by rw [hcf, hp6_c, hlen1]; exact ⟨by decide, by decide, by decide, by decide⟩,
      hto.symm ▸ h1len,
      fun j hj => by
        have heq : j = 0 := Nat.lt_one_iff.mp (hlen1 ▸ hj)
        subst heq; simp only [hto]; exact ule_refl (xs[0]'h1len),
      {single_st_proof}⟩

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
        rcases extremum_run xs h1len hmax with ⟨steps, s_fin, hrun, hpc, hcost, hb, hle, hst⟩
        refine ⟨steps, s_fin, hrun, hpc, hcost, ?_⟩
{denote_wrap}
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, False, "lt_len")}"""
    return words, cost, sol


def compile_extremum_naive(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    """Indexed `i * 8` loop (14 words = 56 bytes; alu=5*n+2, mem=1*n, branch=3*n, mulDiv=0).
    Strictly dominated by `--opt fast` (15 words = 60 bytes; alu=3*n+3, mem=1*n, branch=2*n, mulDiv=0)
    across EVERY `n ∈ [1..1024]` on all 4 CostVec axes, while staying on the 5D Pareto frontier (56B < 60B)!"""
    tie = spec.task_param or "smallest"
    is_largest = (tie == "largest")
    w7, step_thm, instr_lean, _, le_rel, strict_rel, mode = extremum_branch_info(spec.task_family, tie)
    words = [
        LD(5, 10, 0),       # 0  (pc+0):  best_val = xs[0]
        ADDI(6, 0, 0),      # 1  (pc+4):  best_idx = 0
        ADDI(7, 0, 1),      # 2  (pc+8):  i = 1
        BGEU(7, 11, 36),    # 3  (pc+12): if i >= n goto done (pc+48, w12)
        SLLI(28, 7, 3),     # 4  (pc+16): off = i * 8
        ADD(28, 10, 28),    # 5  (pc+20): addr = IN_BASE + off
        LD(29, 28, 0),      # 6  (pc+24): cur = xs[i]
        w7,                 # 7  (pc+28): if skip goto skip (pc+40, w10)
        ADDI(5, 29, 0),     # 8  (pc+32): best_val = cur
        ADDI(6, 7, 0),      # 9  (pc+36): best_idx = i
        ADDI(7, 7, 1),      # 10 (pc+40): i += 1
        JAL(0, -32),        # 11 (pc+44): goto loop (pc+12, w3)
        ADDI(10, 6, 0),     # 12 (pc+48): a0 = best_idx
        JALR(0, 1, 0),      # 13 (pc+52): ret
    ]
    # Exact cost: alu = 2 + 5*(n-1) + 1 = 5*n - 2 <= 5*n + 2; mem = n; branch = 3*n - 1 <= 3*n
    cost = CostBound.linear(5, 2, 1, 0, 3, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if mode == "min_small":
        h7_rs = ".x29 .x5"
        h7_expr = "(!BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt))"
        skip_true_le = "by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond"
        skip_false_st = "by simp only [Bool.not_eq_false'] at hcond; exact hcond"
        upd_le = "ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)"
        upd_st = "ult_of_ult_ule hst_cur (hinv_le j hj)"
    elif mode == "max_small":
        h7_rs = ".x5 .x29"
        h7_expr = "(!BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk_lt))"
        skip_true_le = "by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond"
        skip_false_st = "by simp only [Bool.not_eq_false'] at hcond; exact hcond"
        upd_le = "ule_trans (hinv_le j hjk) (ule_of_ult hst_cur)"
        upd_st = "ult_of_ule_ult (hinv_le j hj) hst_cur"
    elif mode == "min_large":
        h7_rs = ".x5 .x29"
        h7_expr = "(BitVec.ult (xs[bi]'hbi_lt) (xs[k]'hk_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans hle_cur (hinv_le j hjk)"
    else:
        h7_rs = ".x29 .x5"
        h7_expr = "(BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt))"
        skip_true_le = "ule_of_ult hcond"
        skip_true_st = "hcond"
        skip_false_le = "ule_of_not_ult hcond"
        upd_le = "ule_trans (hinv_le j hjk) hle_cur"

    if not is_largest:
        inv_st_ty = f"(∀ (j : Nat) (hj : j < bi), {strict_rel} (xs[bi]'(by omega)) (xs[j]'(by omega)))"
        inv_st_out = f"(∀ (j : Nat) (hj : j < xs.length), j < bi' → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        inv_st_join = f"(∀ (j : Nat) (hj : j < bi1), {strict_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega)))"
        skip_true_st_proof = "exact hinv_st"
        upd_tail = f"""                have hst_cur : {strict_rel} (xs[k]'hk_lt) (xs[bi]'hbi_lt) := {skip_false_st}
                refine ⟨7, s7, k, by omega,
                  by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                         stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                         stepN_cons 0 s6 s7 hs7, stepN_zero],
                  hs7_pc, hs7_code, hs7_mem, hs7_x1, hs7_x10, hs7_x11, hs7_x7, hs7_x6, hs7_x5,
                  by rw [hs7_cost, hs6_cost, hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, ?_⟩
                · intro j hj
                  by_cases hjk : j < k
                  · exact {upd_le}
                  · have hjeq : j = k := by omega
                    subst hjeq; exact ule_refl _
                · intro j hj; exact {upd_st}"""
        end_st_zero = "intro j _ hlt; exact hinv_st j hlt"
        pro_st_base = "(fun j hj => by omega)"
        res_st_ty = f"(∀ (j : Nat) (hj : j < xs.length), j < (s_fin.getReg .x10).toNat → {strict_rel} (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj))"
    else:
        inv_st_ty = f"(∀ (j : Nat) (hj : j < k), bi < j → {strict_rel} (xs[bi]'(by omega)) (xs[j]'(by omega)))"
        inv_st_out = f"(∀ (j : Nat) (hj : j < xs.length), bi' < j → {strict_rel} (xs[bi']'hbi') (xs[j]'hj))"
        inv_st_join = f"(∀ (j : Nat) (hj : j < k + 1), bi1 < j → {strict_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega)))"
        skip_true_st_proof = f"""intro j hj hgt
                  by_cases hjk : j < k
                  · exact hinv_st j hjk hgt
                  · have hjeq : j = k := by omega
                    subst hjeq; exact {skip_true_st}"""
        upd_tail = f"""                have hle_cur : {le_rel} (xs[k]'hk_lt) (xs[bi]'hbi_lt) := {skip_false_le}
                refine ⟨7, s7, k, by omega,
                  by rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                         stepN_cons 3 s3 s4 hs4, stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6,
                         stepN_cons 0 s6 s7 hs7, stepN_zero],
                  hs7_pc, hs7_code, hs7_mem, hs7_x1, hs7_x10, hs7_x11, hs7_x7, hs7_x6, hs7_x5,
                  by rw [hs7_cost, hs6_cost, hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, ?_⟩
                · intro j hj
                  by_cases hjk : j < k
                  · exact {upd_le}
                  · have hjeq : j = k := by omega
                    subst hjeq; exact ule_refl _
                · intro j hj hgt; omega"""
        end_st_zero = "intro j hj hgt; exact hinv_st j (by omega) hgt"
        pro_st_base = "(fun j hj hgt => by omega)"
        res_st_ty = f"(∀ (j : Nat) (hj : j < xs.length), (s_fin.getReg .x10).toNat < j → {strict_rel} (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj))"

    denote_wrap = _extremum_denote_wrap(spec.task_family, tie, is_largest)

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{ORDER_HELPERS}
private theorem bv64_add_one (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ult_ofNat (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (BitVec.ofNat 64 k) (BitVec.ofNat 64 n) = decide (k < n) := by
  unfold BitVec.ult; rw [bv64_toNat_ofNat_lt k hk, bv64_toNat_ofNat_lt n hn]

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
        have hb0 := hbounds 0 (by decide) (by simp [ha])
        simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = {{ arrays := [xs], scalars := [] }} := by cases inp; simp_all
        rw [hinp]
        have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
        have hcode1  := fetch_at 1  _ (.ADDI .x6  .x0  0#12) rfl rfl (by decide)
        have hcode2  := fetch_at 2  _ (.ADDI .x7  .x0  1#12) rfl rfl (by decide)
        have hcode3  := fetch_at 3  _ (.BGEU .x7  .x11 36#13) rfl rfl (by decide)
        have hcode4  := fetch_at 4  _ (.SLLI .x28 .x7  3#6)  rfl rfl (by decide)
        have hcode5  := fetch_at 5  _ (.ADD  .x28 .x10 .x28) rfl rfl (by decide)
        have hcode6  := fetch_at 6  _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
        have hcode7  := fetch_at 7  _ ({instr_lean}) rfl rfl (by decide)
        have hcode8  := fetch_at 8  _ (.ADDI .x5  .x29 0#12) rfl rfl (by decide)
        have hcode9  := fetch_at 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
        have hcode10 := fetch_at 10 _ (.ADDI .x7  .x7  1#12) rfl rfl (by decide)
        have hcode11 := fetch_at 11 _ (.JAL  .x0  (BitVec.ofNat 21 (2097152 - 32))) rfl rfl (by decide)
        have hcode12 := fetch_at 12 _ (.ADDI .x10 .x6  0#12) rfl rfl (by decide)
        have hcode13 := fetch_at 13 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat) (_hsum : k + rem = xs.length),
            s.code = loadWords CODE_BASE candidateWords →
            s.mem = initMemWords IN_BASE xs →
            s.pc = CODE_BASE + 12#64 →
            s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE →
            s.getReg .x11 = BitVec.ofNat 64 xs.length →
            s.getReg .x7 = BitVec.ofNat 64 k →
            (hbi : bi < k) →
            s.getReg .x6 = BitVec.ofNat 64 bi →
            s.getReg .x5 = xs[bi]'(by omega) →
            (∀ (j : Nat) (hj : j < k), {le_rel} (xs[bi]'(by omega)) (xs[j]'(by omega))) →
            {inv_st_ty} →
            ∃ steps s', stepN steps s = some s' ∧
              s'.pc = CODE_BASE + 48#64 ∧
              s'.code = loadWords CODE_BASE candidateWords ∧
              s'.getReg .x1 = HALT_ADDR ∧
              s'.cost.le (s.cost + {{ alu := 5 * rem, mem := rem, branch := 3 * rem + 1, mulDiv := 0 }}) ∧
              ∃ bi', ∃ hbi' : bi' < xs.length,
                s'.getReg .x6 = BitVec.ofNat 64 bi' ∧
                (∀ (j : Nat) (hj : j < xs.length), {le_rel} (xs[bi']'hbi') (xs[j]'hj)) ∧
                {inv_st_out} := by
          intro rem
          induction rem with
          | zero =>
            intro s k bi hsum hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
            have hult : BitVec.ult (s.getReg .x7) (s.getReg .x11) = false := by
              rw [hx7, hx11, bv64_ult_ofNat k xs.length (by omega) hmax]; exact decide_eq_false (by omega)
            have hs1_raw := step_BGEU s .x7 .x11 36#13 (by rw [hsc, hpc]; exact hcode3) (by decide) (fun _ => by rw [hpc]; rfl)
            rw [hult] at hs1_raw; simp only [Bool.not_false, ↓reduceIte] at hs1_raw
            obtain ⟨s1, hs1, hs1_pc, hs1_code, _, hs1_cost, hs1_reg⟩ := mk_step_pc hs1_raw
            refine ⟨1, s1, by rw [stepN_one]; exact hs1, by rw [hs1_pc, hpc]; rfl, by rw [hs1_code, hsc],
              by rw [hs1_reg, hx1], ?_, bi, by omega, by rw [hs1_reg, hx6],
              fun j hj => hinv_le j (by omega), by {end_st_zero}⟩
            rw [hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
          | succ rem' ih =>
            intro s k bi hsum hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
            have hk_lt : k < xs.length := by omega
            have hbi_lt : bi < xs.length := by omega
            have hult : BitVec.ult (s.getReg .x7) (s.getReg .x11) = true := by
              rw [hx7, hx11, bv64_ult_ofNat k xs.length (by omega) hmax]; exact decide_eq_true hk_lt
            have hs1_raw := step_BGEU s .x7 .x11 36#13 (by rw [hsc, hpc]; exact hcode3) (by decide) (fun _ => by rw [hpc]; rfl)
            rw [hult] at hs1_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs1_raw
            obtain ⟨s1, hs1, hs1_pc', hs1_code', hs1_mem', hs1_cost, hs1_reg⟩ := mk_step_pc hs1_raw
            have hs1_pc : s1.pc = CODE_BASE + 16#64 := by rw [hs1_pc', hpc]; rfl
            have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by rw [hs1_code', hsc]
            have hs1_mem : s1.mem = initMemWords IN_BASE xs := by rw [hs1_mem', hsm]
            obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ :=
              mk_step_reg (by decide) (step_SLLI s1 .x28 .x7 3#6 (by rw [hs1_code, hs1_pc]; exact hcode4))
            have hs2_pc : s2.pc = CODE_BASE + 20#64 := by rw [hs2_pc', hs1_pc]; rfl
            have hs2_code : s2.code = loadWords CODE_BASE candidateWords := by rw [hs2_code', hs1_code]
            have hs2_mem : s2.mem = initMemWords IN_BASE xs := by rw [hs2_mem', hs1_mem]
            obtain ⟨s3, hs3, hs3_pc', hs3_code', hs3_mem', hs3_cost, hs3_reg⟩ :=
              mk_step_reg (by decide) (step_ADD s2 .x28 .x10 .x28 (by rw [hs2_code, hs2_pc]; exact hcode5))
            have hs3_pc : s3.pc = CODE_BASE + 24#64 := by rw [hs3_pc', hs2_pc]; rfl
            have hs3_code : s3.code = loadWords CODE_BASE candidateWords := by rw [hs3_code', hs2_code]
            have hs3_mem : s3.mem = initMemWords IN_BASE xs := by rw [hs3_mem', hs2_mem]
            have hs3_x28 : s3.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * k) := by
              rw [hs3_reg]; simp only [↓reduceIte]; simp [hs2_reg, hs1_reg, hx10, hx7]; exact sll3_mul8 k (by omega)
            obtain ⟨s4, hs4, hs4_pc', hs4_code', hs4_mem', hs4_cost, hs4_reg⟩ :=
              mk_step_reg (by decide) (step_LD s3 .x29 .x28 0#12 (by rw [hs3_code, hs3_pc]; exact hcode6)
                (by rw [hs3_x28, add_zero_imm]; exact inBase_valid_dword k (by omega)))
            have hs4_pc : s4.pc = CODE_BASE + 28#64 := by rw [hs4_pc', hs3_pc]; rfl
            have hs4_code : s4.code = loadWords CODE_BASE candidateWords := by rw [hs4_code', hs3_code]
            have hs4_mem : s4.mem = initMemWords IN_BASE xs := by rw [hs4_mem', hs3_mem]
            have hs4_x29 : s4.getReg .x29 = xs[k]'hk_lt := by
              rw [hs4_reg]; simp only [↓reduceIte]; rw [hs3_mem, hs3_x28, add_zero_imm]
              exact readDword_initPureMem xs k hk_lt hmax
            have hs4_x5 : s4.getReg .x5 = xs[bi]'hbi_lt := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx5]
            have hs4_x1 : s4.getReg .x1 = HALT_ADDR := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1]
            have hs4_x10 : s4.getReg .x10 = IN_BASE := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10]
            have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11]
            have hs4_x7 : s4.getReg .x7 = BitVec.ofNat 64 k := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx7]
            have hs4_x6 : s4.getReg .x6 = BitVec.ofNat 64 bi := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx6]
            have hs5_raw := {step_thm} s4 {h7_rs} 12#13 (by rw [hs4_code, hs4_pc]; exact hcode7) (by decide) (fun _ => by rw [hs4_pc]; rfl)
            have hs5_t : s4.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hs4_pc]; rfl
            have hs5_f : s4.pc + 4#64 = CODE_BASE + 32#64 := by rw [hs4_pc]; rfl
            rw [hs5_t, hs5_f] at hs5_raw
            have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
                stepN st_mid s = some s_skip ∧ s_skip.pc = CODE_BASE + 40#64 ∧
                s_skip.code = loadWords CODE_BASE candidateWords ∧ s_skip.mem = initMemWords IN_BASE xs ∧
                s_skip.getReg .x1 = HALT_ADDR ∧ s_skip.getReg .x10 = IN_BASE ∧
                s_skip.getReg .x11 = BitVec.ofNat 64 xs.length ∧ s_skip.getReg .x7 = BitVec.ofNat 64 k ∧
                s_skip.getReg .x6 = BitVec.ofNat 64 bi1 ∧ s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
                s_skip.cost.le (s.cost + {{ alu := 4, mem := 1, branch := 2, mulDiv := 0 }}) ∧
                (∀ (j : Nat) (hj : j < k + 1), {le_rel} (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
                {inv_st_join} := by
              cases hcond : {h7_expr} with
              | true =>
                rw [hs4_x29, hs4_x5, hcond] at hs5_raw; simp only [↓reduceIte] at hs5_raw
                obtain ⟨s5, hs5, hs5_pc, hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
                refine ⟨5, s5, bi, by omega,
                  by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3,
                         stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
                  hs5_pc, by rw [hs5_code', hs4_code], by rw [hs5_mem', hs4_mem],
                  by rw [hs5_reg, hs4_x1], by rw [hs5_reg, hs4_x10], by rw [hs5_reg, hs4_x11],
                  by rw [hs5_reg, hs4_x7], by rw [hs5_reg, hs4_x6], by rw [hs5_reg, hs4_x5],
                  by rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, ?_⟩
                · intro j hj
                  by_cases hjk : j < k
                  · exact hinv_le j hjk
                  · have hjeq : j = k := by omega
                    subst hjeq; exact {skip_true_le}
                · {skip_true_st_proof}
              | false =>
                rw [hs4_x29, hs4_x5, hcond] at hs5_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_raw
                obtain ⟨s5, hs5, hs5_pc, hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
                have hs5_code : s5.code = loadWords CODE_BASE candidateWords := by rw [hs5_code', hs4_code]
                have hs5_mem : s5.mem = initMemWords IN_BASE xs := by rw [hs5_mem', hs4_mem]
                obtain ⟨s6, hs6, hs6_pc', hs6_code', hs6_mem', hs6_cost, hs6_reg⟩ :=
                  mk_step_reg (by decide) (step_ADDI s5 .x5 .x29 0#12 (by rw [hs5_code, hs5_pc]; exact hcode8))
                have hs6_pc : s6.pc = CODE_BASE + 36#64 := by rw [hs6_pc', hs5_pc]; rfl
                have hs6_code : s6.code = loadWords CODE_BASE candidateWords := by rw [hs6_code', hs5_code]
                have hs6_mem : s6.mem = initMemWords IN_BASE xs := by rw [hs6_mem', hs5_mem]
                obtain ⟨s7, hs7, hs7_pc', hs7_code', hs7_mem', hs7_cost, hs7_reg⟩ :=
                  mk_step_reg (by decide) (step_ADDI s6 .x6 .x7 0#12 (by rw [hs6_code, hs6_pc]; exact hcode9))
                have hs7_pc : s7.pc = CODE_BASE + 40#64 := by rw [hs7_pc', hs6_pc]; rfl
                have hs7_code : s7.code = loadWords CODE_BASE candidateWords := by rw [hs7_code', hs6_code]
                have hs7_mem : s7.mem = initMemWords IN_BASE xs := by rw [hs7_mem', hs6_mem]
                have hs7_x1 : s7.getReg .x1 = HALT_ADDR := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x1]
                have hs7_x10 : s7.getReg .x10 = IN_BASE := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x10]
                have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x11]
                have hs7_x7 : s7.getReg .x7 = BitVec.ofNat 64 k := by simp [hs7_reg, hs6_reg, hs5_reg, hs4_x7]
                have hs7_x6 : s7.getReg .x6 = BitVec.ofNat 64 k := by simp only [hs7_reg, hs6_reg, hs5_reg, reduceCtorEq, ↓reduceIte, hs4_x7, add_zero_imm]
                have hs7_x5 : s7.getReg .x5 = xs[k]'hk_lt := by simp only [hs7_reg, hs6_reg, hs5_reg, reduceCtorEq, ↓reduceIte, hs4_x29, add_zero_imm]
{upd_tail}
            obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
                    hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
            obtain ⟨s_inc, hs_inc, hs_inc_pc', hs_inc_code', hs_inc_mem', hs_inc_cost, hs_inc_reg⟩ :=
              mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 1#12 (by rw [hsk_code, hsk_pc]; exact hcode10))
            have hs_inc_pc : s_inc.pc = CODE_BASE + 44#64 := by rw [hs_inc_pc', hsk_pc]; rfl
            have hs_inc_code : s_inc.code = loadWords CODE_BASE candidateWords := by rw [hs_inc_code', hsk_code]
            have hs_inc_mem : s_inc.mem = initMemWords IN_BASE xs := by rw [hs_inc_mem', hsk_mem]
            have hs_inc_x7 : s_inc.getReg .x7 = BitVec.ofNat 64 (k + 1) := by
              rw [hs_inc_reg]; simp only [↓reduceIte]; rw [hsk_x7]; exact bv64_add_one k (by omega)
            have hs_jmp_raw := step_JAL s_inc .x0 (BitVec.ofNat 21 (2097152 - 32))
              (by rw [hs_inc_code, hs_inc_pc]; exact hcode11) (by decide) (by rw [hs_inc_pc]; rfl)
            simp only [MachineState.setReg_x0] at hs_jmp_raw
            obtain ⟨s_jmp, hs_jmp, hs_jmp_pc', hs_jmp_code', hs_jmp_mem', hs_jmp_cost, hs_jmp_reg⟩ := mk_step_pc hs_jmp_raw
            have hs_jmp_pc : s_jmp.pc = CODE_BASE + 12#64 := by rw [hs_jmp_pc', hs_inc_pc]; rfl
            have hrun_iter : stepN (st_mid + 2) s = some s_jmp :=
              stepN_trans hrun_mid (by rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_jmp hs_jmp, stepN_zero])
            have hcost_jmp : s_jmp.cost.le (s.cost + {{ alu := 5, mem := 1, branch := 3, mulDiv := 0 }}) := by
              rw [hs_jmp_cost, hs_inc_cost]; obtain ⟨ha, hm, hb, hd⟩ := hsk_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
            obtain ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩ :=
              ih s_jmp (k + 1) bi1 (by omega) (by rw [hs_jmp_code', hs_inc_code]) (by rw [hs_jmp_mem', hs_inc_mem]) hs_jmp_pc
                (by simp [hs_jmp_reg, hs_inc_reg, hsk_x1]) (by simp [hs_jmp_reg, hs_inc_reg, hsk_x10])
                (by simp [hs_jmp_reg, hs_inc_reg, hsk_x11]) (by rw [hs_jmp_reg, hs_inc_x7]) hbi1
                (by simp [hs_jmp_reg, hs_inc_reg, hsk_x6]) (by simp [hs_jmp_reg, hs_inc_reg, hsk_x5]) hinv1_le hinv1_st
            refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
              hend_pc, hend_code, hend_x1, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
            obtain ⟨ha1, hm1, hb1, hd1⟩ := hcost_jmp; obtain ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
        let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [] }}
        obtain ⟨p1, hp0, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
          mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
            (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
        have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
        obtain ⟨p2, hp1, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI p1 .x6 .x0 0#12 (by rw [hp1_code, hp1_pc]; exact hcode1))
        have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
        have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
        obtain ⟨p3, hp2, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI p2 .x7 .x0 1#12 (by rw [hp2_code, hp2_pc]; exact hcode2))
        have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
        have hrun_pro : stepN 3 s0 = some p3 := by
          rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1, stepN_cons 0 p2 p3 hp2, stepN_zero]
        have hp3_cost' : p3.cost = {{ alu := 2, mem := 1, branch := 0, mulDiv := 0 }} := by
          rw [hp3_cost, hp2_cost, hp1_cost]; rfl
        have hp3_x5 : p3.getReg .x5 = xs[0]'(by omega) := by
          simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte, s0, initPureState_mem, initPureState_x10, add_zero_imm]
          have hfl : ([xs] : List (List Word)).flatten = xs := by simp
          have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
          rw [hfl, h0']; exact readDword_initPureMem xs 0 (by omega) hmax
        obtain ⟨st_l, s_done, hrun_l, hdone_pc, hdone_code, hdone_x1, hdone_cost, bi', hbi', hdone_x6, hdone_le, hdone_st⟩ :=
          hloop (xs.length - 1) p3 1 0 (by omega)
            (by rw [hp3_code', hp2_code]) (by rw [hp3_mem', hp2_mem', hp1_mem']; simp [s0]) hp3_pc
            (by simp [hp3_reg, hp2_reg, hp1_reg, s0])
            (by simp [hp3_reg, hp2_reg, hp1_reg, s0])
            (by simp [hp3_reg, hp2_reg, hp1_reg, s0, pureMetaArgs])
            (by rw [hp3_reg]; rfl) (by omega) (by simp only [hp3_reg, hp2_reg, reduceCtorEq, ↓reduceIte]; rfl)
            hp3_x5 (fun j hj => by cases j with | zero => exact ule_refl _ | succ _ => omega) {pro_st_base}
        obtain ⟨e1, he1, he1_pc', he1_code', _, he1_cost, he1_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI s_done .x10 .x6 0#12 (by rw [hdone_code, hdone_pc]; exact hcode12))
        have he1_pc : e1.pc = CODE_BASE + 52#64 := by rw [he1_pc', hdone_pc]; rfl
        have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [he1_reg]; simp [hdone_x1]
        have he2_raw := step_JALR e1 .x0 .x1 0#12 (by rw [he1_code', hdone_code, he1_pc]; exact hcode13) (by rw [he1_x1]; rfl)
        simp only [MachineState.setReg_x0] at he2_raw
        obtain ⟨s_fin, he2, he2_pc', _, _, he2_cost, he2_reg⟩ := mk_step_pc he2_raw
        have hrun_epi : stepN 2 s_done = some s_fin := by
          rw [stepN_cons 1 s_done e1 he1, stepN_cons 0 e1 s_fin he2, stepN_zero]
        have hto : (s_fin.getReg .x10).toNat = bi' := by
          have hx10 : s_fin.getReg .x10 = BitVec.ofNat 64 bi' := by simp only [he2_reg, he1_reg, ↓reduceIte, hdone_x6, add_zero_imm]
          rw [hx10]; exact bv64_toNat_ofNat_lt bi' (by omega)
        have hb : (s_fin.getReg .x10).toNat < xs.length := by rw [hto]; exact hbi'
        have hle : ∀ (j : Nat) (hj : j < xs.length), {le_rel} (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj) :=
          fun j hj => by simpa only [hto] using hdone_le j hj
        have hst : {res_st_ty} := fun j hj hlt => by rw [hto] at hlt; simpa only [hto] using hdone_st j hj hlt
        refine ⟨(3 + st_l) + 2, s_fin, stepN_trans (stepN_trans hrun_pro hrun_l) hrun_epi, by rw [he2_pc', he1_x1]; rfl, ?_, ?_⟩
        · rw [he2_cost, he1_cost]; rw [hp3_cost'] at hdone_cost
          obtain ⟨ha, hm, hb', hd⟩ := hdone_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
            CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb' hd ⊢ <;> omega
{denote_wrap}
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, False, "lt_len")}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 3, 4, 5: CmpOp helpers + contains / firstIndex / countPred
# ---------------------------------------------------------------------------

NEG_CMP_MAP = {"eq": "ne", "ne": "eq", "lt": "ge", "le": "gt", "gt": "le", "ge": "lt"}


def cmp_branch_spec(op: str, off: int, negate: bool = False) -> Tuple[int, str, str, str, str]:
    eff = NEG_CMP_MAP[op] if negate else op
    imm_lean = f"{off}#13"
    if eff == "eq":
        return (BEQ(29, 12, off), "step_BEQ", f".BEQ .x29 .x12 {imm_lean}", ".x29 .x12", "(x == y)")
    elif eff == "ne":
        return (BNE(29, 12, off), "step_BNE", f".BNE .x29 .x12 {imm_lean}", ".x29 .x12", "(x != y)")
    elif eff == "lt":
        return (BLTU(29, 12, off), "step_BLTU", f".BLTU .x29 .x12 {imm_lean}", ".x29 .x12", "(BitVec.ult x y)")
    elif eff == "le":
        return (BGEU(12, 29, off), "step_BGEU", f".BGEU .x12 .x29 {imm_lean}", ".x12 .x29", "(!BitVec.ult y x)")
    elif eff == "gt":
        return (BLTU(12, 29, off), "step_BLTU", f".BLTU .x12 .x29 {imm_lean}", ".x12 .x29", "(BitVec.ult y x)")
    elif eff == "ge":
        return (BGEU(29, 12, off), "step_BGEU", f".BGEU .x29 .x12 {imm_lean}", ".x29 .x12", "(!BitVec.ult x y)")
    raise RuntimeError(f"unknown CmpOp: {op}")


def compile_contains_stdlib(spec: ParsedSpec, stdlib: str) -> Tuple[List[int], CostBound, str]:
    op = spec.task_param
    assert op is not None
    w3, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 20, negate=False)
    words = [
        SLLI(11, 11, 3), ADD(11, 10, 11), LD(29, 10, 0), w3,
        ADDI(10, 10, 8), BLTU(10, 11, -12), ADDI(10, 0, 0), JALR(0, 1, 0),
        ADDI(10, 0, 1), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(1, 3, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    cond_eq_proof = "rfl" if op in ("eq", "ne", "lt", "le", "gt") else f"dsimp only [evalCmp]; exact {stdlib}.not_ult_eq_ule y x"

    sol = f"""import Wrela.Constitution.Bridge
import {stdlib}

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open {stdlib}

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl

private theorem cmp_cond_eq (x y : Word) : {cond_xy} = evalCmp .{op} x y := by
  {cond_eq_proof}

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
          have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = {{ arrays := [xs], scalars := [arg] }} := by cases inp; simp_all
          rw [hinp]
          obtain ⟨p2, hpro, hp2_pc, hp2_cd, hp2_m, hp2_x1, hp2_x10, hp2_x11, hp2_x12, hp2_c⟩ :=
            {stdlib}.pure_ptr_prologue candidateWords {{ arrays := [xs], scalars := [arg] }} xs rfl hmax rfl rfl
          let Inv : Nat → MachineState → Prop := fun k s =>
            s.code = loadWords CODE_BASE candidateWords ∧ s.mem = initMemWords IN_BASE xs ∧
            s.pc = CODE_BASE + 8#64 ∧ s.getReg .x1 = HALT_ADDR ∧
            s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧ s.getReg .x12 = arg
          let bad : Nat → Prop := fun k => ∃ hk : k < xs.length, evalCmp .{op} (xs[k]'hk) arg = true
          have hiter : ∀ k (hk : k < xs.length) s, Inv k s →
              (bad k ∧ ∃ st s', stepN st s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) ∧
                s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
                s'.cost.le (s.cost + {{ alu := 1, mem := 1, branch := 2, mulDiv := 0 }})) ∨
              (¬ bad k ∧ ∃ st s', stepN st s = some s' ∧
                s'.cost.le (s.cost + {{ alu := 1, mem := 1, branch := 2, mulDiv := 0 }}) ∧
                (k + 1 < xs.length → Inv (k + 1) s') ∧
                (k + 1 = xs.length → s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) ∧
                  s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR)) := by
            intro k hk s ⟨hsc, hsm, hpc, hx1, hx10, hx11, hx12⟩
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
              (step_LD s .x29 .x10 0#12 (fetch_at_code candidateWords s 2 _ hsc hpc rfl (by decide))
                (by rw [hx10, add_zero_imm]; exact inBase_valid k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
            have hx29 : s1.getReg .x29 = xs[k]'hk := by
              rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk hmax
            have hx12_1 : s1.getReg .x12 = arg := by simp [hr1, hx12]
            have hs2r := {step_thm} s1 {rs_lean} 20#13 (fetch_at_code candidateWords s1 3 _ hcd1 hp1 rfl (by decide))
              (by decide) (fun _ => by rw [hp1]; rfl)
            have ht : s1.pc + BitVec.signExtend 64 20#13 = CODE_BASE + 32#64 := by rw [hp1]; rfl
            have hf : s1.pc + 4#64 = CODE_BASE + 16#64 := by rw [hp1]; rfl
            rw [ht, hf, hx29, hx12_1, cmp_cond_eq] at hs2r
            cases hcond : evalCmp .{op} (xs[k]'hk) arg with
            | true =>
              rw [hcond] at hs2r; simp only [↓reduceIte] at hs2r
              obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hs2r
              exact Or.inl ⟨⟨hk, hcond⟩, 2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                hp2', by rw [hcd2', hcd1], by simp [hr2, hr1, hx1],
                by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
            | false =>
              rw [hcond] at hs2r; simp only [Bool.false_eq_true, ↓reduceIte] at hs2r
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2r
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                (step_ADDI s2 .x10 .x10 8#12 (fetch_at_code candidateWords s2 4 _ hcd2 hp2' rfl (by decide)))
              have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2']; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]; exact ptr_add8 k (by omega)
              have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr3, hr2, hr1, hx11]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
                (step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12))
                  (fetch_at_code candidateWords s3 5 _ hcd3 hp3 rfl (by decide)) (by decide) (fun _ => by rw [hp3]; rfl))
              have hult : BitVec.ult (s3.getReg .x10) (s3.getReg .x11) = decide (k + 1 < xs.length) := by
                rw [hx10_3, hx11_3]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
              refine Or.inr ⟨fun ⟨_, h⟩ => by rw [hcond] at h; exact Bool.noConfusion h, 4, s4,
                by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
                by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp,
                fun hlt => ⟨by rw [hcd4', hcd3], by rw [hm4', hm3', hm2', hm1', hsm],
                  by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl,
                  by simp [hr4, hr3, hr2, hr1, hx1], by rw [hr4, hx10_3], by rw [hr4, hx11_3], by simp [hr4, hr3, hr2, hx12_1]⟩,
                fun heq => ⟨by rw [hp4', hult, decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hp3]; rfl,
                  by rw [hcd4', hcd3], by simp [hr4, hr3, hr2, hr1, hx1]⟩⟩
          obtain ⟨stl, sf, hrl, hpf, hcf, hres⟩ :=
            {stdlib}.scan_early_exit candidateWords xs.length Inv bad 6 8 0#12 1#12
              {{ alu := 1, mem := 1, branch := 2, mulDiv := 0 }} rfl rfl (by decide) rfl rfl (by decide)
              hiter xs.length 0 (by omega) h1len p2 ⟨hp2_cd, hp2_m, hp2_pc, hp2_x1, hp2_x10, hp2_x11, by simpa using hp2_x12⟩
          refine ⟨2 + stl, sf, stepN_trans hpro hrl, hpf, ?_, rfl, ?_⟩
          · rw [hp2_c] at hcf; obtain ⟨ha, hm, hb, hd⟩ := hcf
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound,
              {stdlib}.ceilDiv_one, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hres with ⟨hx10, j, _, hjlt, _, hmatch⟩ | ⟨hx10, hall⟩
            · have hx : sf.getReg .x10 = 1#64 := hx10
              rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun _ => ⟨j, Nat.zero_le _, by rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hjlt, ?_⟩, fun _ => rfl⟩
                simp only [EvalEnv.pushBVar, List.getD_cons_zero]
                rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
                exact hmatch
            · have hx : sf.getReg .x10 = 0#64 := hx10
              rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun h => absurd h (by decide), fun ⟨j, _, hjlt, hmatch⟩ => ?_⟩
                rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                simp only [EvalEnv.pushBVar, List.getD_cons_zero] at hmatch
                rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some] at hmatch
                exact absurd ⟨hjlt, hmatch⟩ (hall j (Nat.zero_le _) hjlt)
{pure_linear_budget(spec, use_symexec_ceil=True)}{pure_nonvacuous_1arr(spec, True, "le_one")}"""
    return words, cost, sol


def compile_contains_standalone(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    op = spec.task_param
    assert op is not None
    w3, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 20, negate=False)
    words = [
        SLLI(11, 11, 3), ADD(11, 10, 11), LD(29, 10, 0), w3,
        ADDI(10, 10, 8), BLTU(10, 11, -12), ADDI(10, 0, 0), JALR(0, 1, 0),
        ADDI(10, 0, 1), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(1, 3, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    cond_eq_proof = "rfl" if op in ("eq", "ne", "lt", "le", "gt") else "dsimp only [evalCmp]; exact not_ult_eq_ule y x"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{CMP_BRIDGE_LEMMA}
private theorem cmp_cond_eq (x y : Word) : {cond_xy} = evalCmp .{op} x y := by
  {cond_eq_proof}

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
          have hb0 := hbounds 0 (by decide) (by simp [ha])
          simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = {{ arrays := [xs], scalars := [arg] }} := by cases inp; simp_all
          rw [hinp]
          have hcode0 := fetch_at 0 _ (.SLLI .x11 .x11 3#6) rfl rfl (by decide)
          have hcode1 := fetch_at 1 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
          have hcode2 := fetch_at 2 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
          have hcode3 := fetch_at 3 _ ({instr_lean}) rfl rfl (by decide)
          have hcode4 := fetch_at 4 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
          have hcode5 := fetch_at 5 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
          have hcode6 := fetch_at 6 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
          have hcode7 := fetch_at 7 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hcode8 := fetch_at 8 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
          have hcode9 := fetch_at 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
              (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE candidateWords →
              s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 8#64 →
              s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
              s.getReg .x12 = arg →
              (∀ (j : Nat) (hj : j < k), evalCmp .{op} (xs[j]'(by omega)) arg = false) →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = HALT_ADDR ∧
                s'.cost.le (s.cost + {{ alu := rem + 1, mem := rem, branch := 2 * rem + 1, mulDiv := 0 }}) ∧
                ((s'.getReg .x10 = 1#64 ∧ ∃ j, ∃ hj : j < xs.length, evalCmp .{op} (xs[j]'hj) arg = true) ∨
                 (s'.getReg .x10 = 0#64 ∧ ∀ j (hj : j < xs.length), evalCmp .{op} (xs[j]'hj) arg = false)) := by
            intro rem
            induction rem with
            | zero => intro _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k hsum _ hsc hsm hpc hx1 hx10 hx11 hx12 hprev
              have hk_lt : k < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode2)
                  (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
                rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
              have hx12_1 : s1.getReg .x12 = arg := by simp [hr1, hx12]
              have hs2_raw := {step_thm} s1 {rs_lean} 20#13 (by rw [hcd1, hp1]; exact hcode3) (by decide) (fun _ => by rw [hp1]; rfl)
              have hs2_t : s1.pc + BitVec.signExtend 64 20#13 = CODE_BASE + 32#64 := by rw [hp1]; rfl
              have hs2_f : s1.pc + 4#64 = CODE_BASE + 16#64 := by rw [hp1]; rfl
              rw [hs2_t, hs2_f, hx29, hx12_1, cmp_cond_eq] at hs2_raw
              cases hcond : evalCmp .{op} (xs[k]'hk_lt) arg with
              | true =>
                rw [hcond] at hs2_raw; simp only [↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hs2_raw
                have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
                obtain ⟨s3, hs3, hp3', hcd3', _, hco3, hr3⟩ := mk_step_reg (by decide)
                  (step_ADDI s2 .x10 .x0 1#12 (by rw [hcd2, hp2']; exact hcode8))
                have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2']; rfl
                have hx1_3 : s3.getReg .x1 = HALT_ADDR := by simp [hr3, hr2, hr1, hx1]
                have hs4r := step_JALR s3 .x0 .x1 0#12 (by rw [hcd3', hcd2, hp3]; exact hcode9) (by rw [hx1_3]; rfl)
                simp only [MachineState.setReg_x0] at hs4r
                obtain ⟨s4, hs4, hp4', _, _, hco4, hr4⟩ := mk_step_pc hs4r
                refine ⟨4, s4, by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
                  by rw [hp4', hx1_3]; rfl,
                  by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨by simp only [hr4, hr3, ↓reduceIte]; rfl, k, hk_lt, hcond⟩⟩
              | false =>
                rw [hcond] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
                obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                  (step_ADDI s2 .x10 .x10 8#12 (by rw [hcd2, hp2']; exact hcode4))
                have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2']; rfl
                have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
                have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                  rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]; exact ptr_add8 k (by omega)
                have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr3, hr2, hr1, hx11]
                obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
                  (step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12)) (by rw [hcd3, hp3]; exact hcode5)
                    (by decide) (fun _ => by rw [hp3]; rfl))
                have hult : BitVec.ult (s3.getReg .x10) (s3.getReg .x11) = decide (k + 1 < xs.length) := by
                  rw [hx10_3, hx11_3]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
                have hrun4 : stepN 4 s = some s4 := by
                  rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
                have hprev1 : ∀ (j : Nat) (hj : j < k + 1), evalCmp .{op} (xs[j]'(by omega)) arg = false := by
                  intro j hj
                  by_cases hjk : j < k
                  · exact hprev j hjk
                  · have hjeq : j = k := by omega
                    subst hjeq; exact hcond
                cases rem' with
                | zero =>
                  have hnl : ¬ (k + 1 < xs.length) := by omega
                  have hp4 : s4.pc = CODE_BASE + 24#64 := by
                    rw [hp4', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp3]; rfl
                  have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
                  obtain ⟨s5, hs5, hp5', hcd5', _, hco5, hr5⟩ := mk_step_reg (by decide)
                    (step_ADDI s4 .x10 .x0 0#12 (by rw [hcd4, hp4]; exact hcode6))
                  have hp5 : s5.pc = CODE_BASE + 28#64 := by rw [hp5', hp4]; rfl
                  have hx1_5 : s5.getReg .x1 = HALT_ADDR := by simp [hr5, hr4, hr3, hr2, hr1, hx1]
                  have hs6r := step_JALR s5 .x0 .x1 0#12 (by rw [hcd5', hcd4, hp5]; exact hcode7) (by rw [hx1_5]; rfl)
                  simp only [MachineState.setReg_x0] at hs6r
                  obtain ⟨s6, hs6, hp6', _, _, hco6, hr6⟩ := mk_step_pc hs6r
                  refine ⟨4 + 2, s6, stepN_trans hrun4 (by rw [stepN_cons 1 s4 s5 hs5, stepN_cons 0 s5 s6 hs6, stepN_zero]),
                    by rw [hp6', hx1_5]; rfl,
                    by rw [hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨by simp only [hr6, hr5, ↓reduceIte]; rfl, fun j hj => hprev1 j (by omega)⟩⟩
                | succ rem'' =>
                  have hlt : k + 1 < xs.length := by omega
                  obtain ⟨str, se, hrr, hpe, hce, hve⟩ :=
                    ih s4 (k + 1) (by omega) (by omega) (by rw [hcd4', hcd3]) (by rw [hm4', hm3', hm2', hm1', hsm])
                      (by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl)
                      (by simp [hr4, hr3, hr2, hr1, hx1]) (by rw [hr4, hx10_3]) (by rw [hr4, hx11_3])
                      (by simp [hr4, hr3, hr2, hx12_1]) hprev1
                  refine ⟨4 + str, se, stepN_trans hrun4 hrr, hpe, ?_, hve⟩
                  rw [hco4, hco3, hco2, hco1] at hce
                  obtain ⟨ha, hm, hb, hd⟩ := hce
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [arg] }}
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_SLLI s0 .x11 .x11 3#6 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
          have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_ADD p1 .x11 .x10 .x11 (by rw [hcd1, hp1]; exact hcode1))
          have hp2_x11 : p2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
            rw [hr2]; simp only [↓reduceIte]
            rw [hr1]; simp only [reduceCtorEq, ↓reduceIte]
            rw [hr1]; simp only [↓reduceIte]
            have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
            have hx10 : s0.getReg .x10 = IN_BASE := rfl
            rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
          have hrun_pro : stepN 2 s0 = some p2 := by rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero]
          have hp2_c : p2.cost = {{ alu := 2, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco2, hco1]; rfl
          obtain ⟨stl, sf, hrl, hpf, hcf, hres⟩ :=
            hloop xs.length p2 0 (by omega) h1len (by rw [hcd2', hcd1]) (by rw [hm2', hm1']; simp [s0])
              (by rw [hp2', hp1]; rfl) (by simp [hr2, hr1, s0]) (by simp [hr2, hr1, s0]) hp2_x11
              (by simp [hr2, hr1, s0, pureMetaArgs]) (fun j hj => by omega)
          refine ⟨2 + stl, sf, stepN_trans hrun_pro hrl, hpf, ?_, rfl, ?_⟩
          · rw [hp2_c] at hcf; obtain ⟨ha, hm, hb, hd⟩ := hcf
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hres with ⟨hx, j, hjlt, hmatch⟩ | ⟨hx, hall⟩
            · rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun _ => ⟨j, Nat.zero_le _, by rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hjlt, ?_⟩, fun _ => rfl⟩
                simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero]
                rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
                exact hmatch
            · rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun h => absurd h (by decide), fun ⟨j, _, hjlt, hmatch⟩ => ?_⟩
                rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero] at hmatch
                rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some] at hmatch
                change evalCmp .{op} (xs[j]'hjlt) arg = true at hmatch
                rw [hall j hjlt] at hmatch; exact Bool.noConfusion hmatch
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, True, "le_one")}"""
    return words, cost, sol


def _neg_cmp_lemma(op: str) -> str:
    neg = NEG_CMP_MAP[op]
    if op == "eq":
        proof = "rfl"
    elif op == "ne":
        proof = "simp [evalCmp, bne]"
    elif op == "lt":
        proof = "dsimp only [evalCmp]; exact (not_ult_eq_ule y x).symm"
    elif op == "le":
        proof = "dsimp only [evalCmp]; exact (Bool.not_not _).symm"
    elif op == "gt":
        proof = "rfl"
    else:
        proof = "dsimp only [evalCmp]; rw [← not_ult_eq_ule y x, Bool.not_not]"
    return f"""
private theorem evalCmp_neg (x y : Word) : evalCmp .{neg} x y = !(evalCmp .{op} x y) := by
  {proof}
"""


def compile_first_index(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    op = spec.task_param
    assert op is not None
    w4, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 12, negate=False)
    words = [
        ADDI(5, 10, 0), SLLI(6, 11, 3), ADD(6, 10, 6), LD(29, 5, 0), w4,
        ADDI(5, 5, 8), BLTU(5, 6, -12), SUB(10, 5, 10), SRLI(10, 10, 3), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(1, 5, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    cond_eq_proof = "rfl" if op in ("eq", "ne", "lt", "le", "gt") else "dsimp only [evalCmp]; exact not_ult_eq_ule y x"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{CMP_BRIDGE_LEMMA}{_neg_cmp_lemma(op)}
private theorem cmp_cond_eq (x y : Word) : {cond_xy} = evalCmp .{op} x y := by
  {cond_eq_proof}

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
          have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = {{ arrays := [xs], scalars := [arg] }} := by cases inp; simp_all
          rw [hinp]
          have hcode0 := fetch_at 0 _ (.ADDI .x5  .x10 0#12) rfl rfl (by decide)
          have hcode1 := fetch_at 1 _ (.SLLI .x6  .x11 3#6)  rfl rfl (by decide)
          have hcode2 := fetch_at 2 _ (.ADD  .x6  .x10 .x6)  rfl rfl (by decide)
          have hcode3 := fetch_at 3 _ (.LD   .x29 .x5  0#12) rfl rfl (by decide)
          have hcode4 := fetch_at 4 _ ({instr_lean}) rfl rfl (by decide)
          have hcode5 := fetch_at 5 _ (.ADDI .x5  .x5  8#12) rfl rfl (by decide)
          have hcode6 := fetch_at 6 _ (.BLTU .x5  .x6  (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
          have hcode7 := fetch_at 7 _ (.SUB  .x10 .x5  .x10) rfl rfl (by decide)
          have hcode8 := fetch_at 8 _ (.SRLI .x10 .x10 3#6)  rfl rfl (by decide)
          have hcode9 := fetch_at 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hepi : ∀ (s : MachineState) (idx : Nat),
              s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 28#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
              s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * idx) → idx ≤ xs.length →
              ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧ s'.getReg .x10 = BitVec.ofNat 64 idx ∧
                s'.cost = s.cost + {{ alu := 2, mem := 0, branch := 1, mulDiv := 0 }} := by
            intro s idx hsc hpc hx1 hx10 hx5 hidx
            obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_SUB s .x10 .x5 .x10 (by rw [hsc, hpc]; exact hcode7))
            have hp1 : s1.pc = CODE_BASE + 32#64 := by rw [hp1', hpc]; rfl
            obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact hcode8))
            have hp2 : s2.pc = CODE_BASE + 36#64 := by rw [hp2', hp1]; rfl
            have hx1' : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
            have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact hcode9) (by rw [hx1']; rfl)
            simp only [MachineState.setReg_x0] at hs3r
            obtain ⟨s3, hs3, hp3', _, _, hco3, hr3⟩ := mk_step_pc hs3r
            refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
              by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
            rw [hr3, hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [↓reduceIte, hx5, hx10]
            exact epilogue_index_of_ptr idx (by omega)
          have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
              (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE candidateWords → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 12#64 → s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE →
              s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) → s.getReg .x12 = arg →
              (∀ (j : Nat) (hj : j < k), evalCmp .{op} (xs[j]'(by omega)) arg = false) →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 28#64 ∧
                s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x10 = IN_BASE ∧
                s'.cost.le (s.cost + {{ alu := rem, mem := rem, branch := 2 * rem, mulDiv := 0 }}) ∧
                ∃ idx, idx ≤ xs.length ∧ s'.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * idx) ∧
                  ((∃ h : idx < xs.length, evalCmp .{op} (xs[idx]'h) arg = true ∧
                    ∀ (j : Nat) (hj : j < xs.length), j < idx → evalCmp .{op} (xs[j]'hj) arg = false) ∨
                   (idx = xs.length ∧ ∀ (j : Nat) (hj : j < xs.length), evalCmp .{op} (xs[j]'hj) arg = false)) := by
            intro rem; induction rem with
            | zero => intro _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k hsum _ hsc hsm hpc hx1 hx10 hx5 hx6 hx12 hprev
              have hk_lt : k < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x5 0#12 (by rw [hsc, hpc]; exact hcode3) (by rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
                rw [hr1]; simp only [↓reduceIte, hsm, hx5, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
              have hx12_1 : s1.getReg .x12 = arg := by simp [hr1, hx12]
              have hs2_raw := {step_thm} s1 {rs_lean} 12#13 (by rw [hcd1, hp1]; exact hcode4) (by decide) (fun _ => by rw [hp1]; rfl)
              have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 28#64 := by rw [hp1]; rfl
              have hs2_f : s1.pc + 4#64 = CODE_BASE + 20#64 := by rw [hp1]; rfl
              rw [hs2_t, hs2_f, hx29, hx12_1, cmp_cond_eq] at hs2_raw
              cases hcond : evalCmp .{op} (xs[k]'hk_lt) arg with
              | true =>
                rw [hcond] at hs2_raw; simp only [↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hs2_raw
                refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                  hp2', by rw [hcd2', hcd1], by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx10],
                  by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  k, by omega, by simp [hr2, hr1, hx5], Or.inl ⟨hk_lt, hcond, fun j _ hlt => hprev j hlt⟩⟩
              | false =>
                rw [hcond] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
                obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                  (step_ADDI s2 .x5 .x5 8#12 (by rw [hcd2, hp2']; exact hcode5))
                have hp3 : s3.pc = CODE_BASE + 24#64 := by rw [hp3', hp2']; rfl
                have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
                have hx5_3 : s3.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                  rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx5]; exact ptr_add8 k (by omega)
                have hx6_3 : s3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr3, hr2, hr1, hx6]
                obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
                  (step_BLTU s3 .x5 .x6 (BitVec.ofNat 13 (8192 - 12)) (by rw [hcd3, hp3]; exact hcode6)
                    (by decide) (fun _ => by rw [hp3]; rfl))
                have hult : BitVec.ult (s3.getReg .x5) (s3.getReg .x6) = decide (k + 1 < xs.length) := by
                  rw [hx5_3, hx6_3]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
                have hrun4 : stepN 4 s = some s4 := by
                  rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero]
                have hprev1 : ∀ (j : Nat) (hj : j < k + 1), evalCmp .{op} (xs[j]'(by omega)) arg = false := by
                  intro j hj
                  by_cases hjk : j < k
                  · exact hprev j hjk
                  · have hjeq : j = k := by omega
                    subst hjeq; exact hcond
                cases rem' with
                | zero =>
                  have hnl : ¬ (k + 1 < xs.length) := by omega
                  refine ⟨4, s4, hrun4,
                    by rw [hp4', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp3]; rfl,
                    by rw [hcd4', hcd3], by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hr2, hr1, hx10],
                    by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    k + 1, by omega, by rw [hr4, hx5_3], Or.inr ⟨by omega, fun j hj => hprev1 j (by omega)⟩⟩
                | succ rem'' =>
                  have hlt : k + 1 < xs.length := by omega
                  obtain ⟨str, se, hrr, hpe, hce, hx1e, hx10e, hcoe, idx, hidx, hx5e, hpr⟩ :=
                    ih s4 (k + 1) (by omega) (by omega) (by rw [hcd4', hcd3]) (by rw [hm4', hm3', hm2', hm1', hsm])
                      (by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl)
                      (by simp [hr4, hr3, hr2, hr1, hx1]) (by simp [hr4, hr3, hr2, hr1, hx10])
                      (by rw [hr4, hx5_3]) (by rw [hr4, hx6_3]) (by simp [hr4, hr3, hr2, hx12_1]) hprev1
                  refine ⟨4 + str, se, stepN_trans hrun4 hrr, hpe, hce, hx1e, hx10e, ?_, idx, hidx, hx5e, hpr⟩
                  rw [hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [arg] }}
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
          have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_SLLI p1 .x6 .x11 3#6 (by rw [hcd1, hp1]; exact hcode1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
            (step_ADD p2 .x6 .x10 .x6 (by rw [hcd2, hp2]; exact hcode2))
          have hp3_x6 : p3.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
            rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]
            have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
            have hx10 : s0.getReg .x10 = IN_BASE := rfl
            rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
          have hrun_pro : stepN 3 s0 = some p3 := by
            rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
          have hp3_c : p3.cost = {{ alu := 3, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco3, hco2, hco1]; rfl
          obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, idx, hidx, hx5d, hpr⟩ :=
            hloop xs.length p3 0 (by omega) h1len (by rw [hcd3', hcd2]) (by rw [hm3', hm2', hm1']; simp [s0])
              (by rw [hp3', hp2]; rfl) (by simp [hr3, hr2, hr1, s0]) (by simp [hr3, hr2, hr1, s0])
              (by simp [hr3, hr2, hr1, s0]) hp3_x6 (by simp [hr3, hr2, hr1, s0, pureMetaArgs]) (fun j hj => by omega)
          obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi sd idx hcd hpd hx1d hx10d hx5d hidx
          refine ⟨(3 + stl) + 3, sf, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf, ?_, rfl, ?_⟩
          · rw [hcf]; rw [hp3_c] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            have hto : (sf.getReg .x10).toNat = idx := by rw [hx10f]; exact bv64_toNat_ofNat_lt idx (by omega)
            simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, EvalEnv.ofPure, List.getD_cons_zero]
            rcases hpr with ⟨hlt, hmatch, hbef⟩ | ⟨heq, hall⟩
            · left
              refine ⟨⟨by dsimp only [evalCmp]; unfold BitVec.ult; rw [hto, bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hlt, ?_⟩, ?_⟩
              · rw [hto, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact hmatch
              · intro j _ hjlt; rw [hto] at hjlt
                simp only [EvalEnv.pushBVar, List.getD_cons_zero]
                rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
                    evalCmp_neg, hbef j (by omega) hjlt]; rfl
            · right
              refine ⟨by dsimp only [evalCmp]; rw [hx10f, heq, beq_self_eq_true], fun j _ hjlt => ?_⟩
              rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
              simp only [EvalEnv.pushBVar, List.getD_cons_zero]
              rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some,
                  evalCmp_neg, hall j hjlt]; rfl
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, True, "first_index")}"""
    return words, cost, sol


def compile_count_pred(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    op = spec.task_param
    assert op is not None
    w4, step_thm, instr_lean, rs_lean, cond_xy = cmp_branch_spec(op, 8, negate=True)
    words = [
        ADDI(5, 0, 0), SLLI(11, 11, 3), ADD(11, 10, 11), LD(29, 10, 0), w4,
        ADDI(5, 5, 1), ADDI(10, 10, 8), BLTU(10, 11, -16), ADDI(10, 5, 0), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(2, 4, 1, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    if op == "eq": neg_proof = "rfl"
    elif op == "ne": neg_proof = "simp [evalCmp, bne]"
    elif op == "lt": neg_proof = "rfl"
    elif op == "le": neg_proof = "dsimp only [evalCmp]; exact (Bool.not_not _).symm"
    elif op == "gt": neg_proof = "rfl"
    else: neg_proof = "dsimp only [evalCmp]; rw [← not_ult_eq_ule y x, Bool.not_not]"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{CMP_BRIDGE_LEMMA}
private theorem not_cmp_cond_eq (x y : Word) : {cond_xy} = !(evalCmp .{op} x y) := by
  {neg_proof}

private theorem bv64_add_one_nat (c : Nat) :
    BitVec.ofNat 64 c + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (c + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
          have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = {{ arrays := [xs], scalars := [arg] }} := by cases inp; simp_all
          rw [hinp]
          have hcode0 := fetch_at 0 _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
          have hcode1 := fetch_at 1 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
          have hcode2 := fetch_at 2 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
          have hcode3 := fetch_at 3 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
          have hcode4 := fetch_at 4 _ ({instr_lean}) rfl rfl (by decide)
          have hcode5 := fetch_at 5 _ (.ADDI .x5  .x5  1#12) rfl rfl (by decide)
          have hcode6 := fetch_at 6 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
          have hcode7 := fetch_at 7 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
          have hcode8 := fetch_at 8 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
          have hcode9 := fetch_at 9 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          let f : Word → Bool := fun v => evalCmp .{op} (xs.getD v.toNat 0#64) arg
          have hloop : ∀ (rem : Nat) (s : MachineState) (k acc : Nat)
              (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE candidateWords → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 12#64 → s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
              s.getReg .x12 = arg → s.getReg .x5 = BitVec.ofNat 64 acc →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 32#64 ∧
                s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
                s'.getReg .x5 = BitVec.ofNat 64 (countRangeAux rem k acc f) ∧
                s'.cost.le (s.cost + {{ alu := 2 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }}) := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k acc hsum _ hsc hsm hpc hx1 hx10 hx11 hx12 hx5
              have hk_lt : k < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode3) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
                rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
              have hx12_1 : s1.getReg .x12 = arg := by simp [hr1, hx12]
              have hs2_raw := {step_thm} s1 {rs_lean} 8#13 (by rw [hcd1, hp1]; exact hcode4) (by decide) (fun _ => by rw [hp1]; rfl)
              have hs2_t : s1.pc + BitVec.signExtend 64 8#13 = CODE_BASE + 24#64 := by rw [hp1]; rfl
              have hs2_f : s1.pc + 4#64 = CODE_BASE + 20#64 := by rw [hp1]; rfl
              rw [hs2_t, hs2_f, hx29, hx12_1, not_cmp_cond_eq] at hs2_raw
              have hfk : f (BitVec.ofNat 64 k) = evalCmp .{op} (xs[k]'hk_lt) arg := by
                simp only [f, bv64_toNat_ofNat_lt k (by omega), List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hk_lt, Option.getD_some]
              let acc1 := if f (BitVec.ofNat 64 k) then acc + 1 else acc
              have hjoin : ∃ (stm : Nat) (sk : MachineState),
                  stepN stm s = some sk ∧ sk.pc = CODE_BASE + 24#64 ∧ sk.code = loadWords CODE_BASE candidateWords ∧
                  sk.mem = initMemWords IN_BASE xs ∧ sk.getReg .x1 = HALT_ADDR ∧
                  sk.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                  sk.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                  sk.getReg .x12 = arg ∧ sk.getReg .x5 = BitVec.ofNat 64 acc1 ∧
                  sk.cost.le (s.cost + {{ alu := 1, mem := 1, branch := 1, mulDiv := 0 }}) := by
                cases hcond : evalCmp .{op} (xs[k]'hk_lt) arg with
                | false =>
                  rw [hcond] at hs2_raw; simp only [Bool.not_false, ↓reduceIte] at hs2_raw
                  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                  refine ⟨2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                    hp2', by rw [hcd2', hcd1], by rw [hm2', hm1', hsm], by simp [hr2, hr1, hx1],
                    by simp [hr2, hr1, hx10], by simp [hr2, hr1, hx11], by simp [hr2, hx12_1],
                    by simp [hr2, hr1, hx5, acc1, hfk, hcond],
                    by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
                | true =>
                  rw [hcond] at hs2_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs2_raw
                  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                  have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
                  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                    (step_ADDI s2 .x5 .x5 1#12 (by rw [hcd2, hp2']; exact hcode5))
                  refine ⟨3, s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
                    by rw [hp3', hp2']; rfl, by rw [hcd3', hcd2], by rw [hm3', hm2', hm1', hsm],
                    by simp [hr3, hr2, hr1, hx1], by simp [hr3, hr2, hr1, hx10], by simp [hr3, hr2, hr1, hx11],
                    by simp [hr3, hr2, hx12_1], ?_, by rw [hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
                  rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx5, acc1, hfk, hcond, ↓reduceIte]
                  exact bv64_add_one_nat acc
              obtain ⟨stm, sk, hrm, hskp, hskc, hskm, hsk1, hsk10, hsk11, hsk12, hsk5, hskco⟩ := hjoin
              obtain ⟨si, hsi, hpi', hcdi', hmi', hcoi, hri⟩ := mk_step_reg (by decide)
                (step_ADDI sk .x10 .x10 8#12 (by rw [hskc, hskp]; exact hcode6))
              have hpi : si.pc = CODE_BASE + 28#64 := by rw [hpi', hskp]; rfl
              have hcdi : si.code = loadWords CODE_BASE candidateWords := by rw [hcdi', hskc]
              have hx10i : si.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [hri]; simp only [↓reduceIte, hsk10]; exact ptr_add8 k (by omega)
              have hx11i : si.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hri, hsk11]
              obtain ⟨sb, hsb, hpb', hcdb', hmb', hcob, hrb⟩ := mk_step_pc
                (step_BLTU si .x10 .x11 (BitVec.ofNat 13 (8192 - 16)) (by rw [hcdi, hpi]; exact hcode7)
                  (by decide) (fun _ => by rw [hpi]; rfl))
              have hult : BitVec.ult (si.getReg .x10) (si.getReg .x11) = decide (k + 1 < xs.length) := by
                rw [hx10i, hx11i]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
              have hrun_it : stepN (stm + 2) s = some sb :=
                stepN_trans hrm (by rw [stepN_cons 1 sk si hsi, stepN_cons 0 si sb hsb, stepN_zero])
              have hc_br : sb.cost.le (s.cost + {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }}) := by
                rw [hcob, hcoi]; obtain ⟨ha, hm, hb, hd⟩ := hskco; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
              cases rem' with
              | zero =>
                have hnl : ¬ (k + 1 < xs.length) := by omega
                refine ⟨stm + 2, sb, hrun_it,
                  by rw [hpb', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hpi]; rfl,
                  by rw [hcdb', hcdi], by simp [hrb, hri, hsk1], by simp [hrb, hri, hsk5, countRangeAux, acc1],
                  by obtain ⟨ha, hm, hb, hd⟩ := hc_br; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega⟩
              | succ rem'' =>
                have hlt : k + 1 < xs.length := by omega
                obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hcoe⟩ :=
                  ih sb (k + 1) acc1 (by omega) (by omega) (by rw [hcdb', hcdi]) (by rw [hmb', hmi', hskm])
                    (by rw [hpb', hult, decide_eq_true hlt]; simp only [↓reduceIte, hpi]; rfl)
                    (by simp [hrb, hri, hsk1]) (by rw [hrb, hx10i]) (by rw [hrb, hx11i])
                    (by simp [hrb, hri, hsk12]) (by simp [hrb, hri, hsk5])
                refine ⟨(stm + 2) + str, se, stepN_trans hrun_it hrr, hpe, hce, hx1e, hx5e, ?_⟩
                obtain ⟨ha1, hm1, hb1, hd1⟩ := hc_br; obtain ⟨ha2, hm2, hb2, hd2⟩ := hcoe
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
          let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [arg] }}
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
          have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_SLLI p1 .x11 .x11 3#6 (by rw [hcd1, hp1]; exact hcode1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
            (step_ADD p2 .x11 .x10 .x11 (by rw [hcd2, hp2]; exact hcode2))
          have hp3_x11 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
            rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]
            have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
            have hx10 : s0.getReg .x10 = IN_BASE := rfl
            rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
          have hrun_pro : stepN 3 s0 = some p3 := by
            rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
          have hp3_c : p3.cost = {{ alu := 3, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco3, hco2, hco1]; rfl
          obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hcod⟩ :=
            hloop xs.length p3 0 0 (by omega) h1len (by rw [hcd3', hcd2]) (by rw [hm3', hm2', hm1']; simp [s0])
              (by rw [hp3', hp2]; rfl) (by simp [hr3, hr2, hr1, s0]) (by simp [hr3, hr2, hr1, s0]) hp3_x11
              (by simp [hr3, hr2, hr1, s0, pureMetaArgs]) (by simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
          obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r⟩ := mk_step_reg (by decide)
            (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hcode8))
          have he1_pc : e1.pc = CODE_BASE + 36#64 := by rw [he1_pc', hpd]; rfl
          have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [he1_r]; simp [hx1d]
          have he2r := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd', hcd, he1_pc]; exact hcode9) (by rw [he1_x1]; rfl)
          simp only [MachineState.setReg_x0] at he2r
          obtain ⟨sf, he2, he2_pc', _, _, he2_c, he2_r⟩ := mk_step_pc he2r
          refine ⟨(3 + stl) + 2, sf, stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 sf he2, stepN_zero]),
            by rw [he2_pc', he1_x1]; rfl, ?_, rfl, ?_⟩
          · rw [he2_c, he1_c]; rw [hp3_c] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            have hx10 : sf.getReg .x10 = BitVec.ofNat 64 (countRangeAux xs.length 0 0 f) := by
              simp only [he2_r, he1_r, ↓reduceIte, hx5d, add_zero_imm]
            simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalPredBool, evalCmp,
              EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, hx10, bv64_toNat_ofNat_lt xs.length hmax]
            change (BitVec.ofNat 64 (countRangeAux xs.length 0 0 f) == BitVec.ofNat 64 (countRangeAux (xs.length - 0) 0 0 f)) = true
            simp
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, True, "eq_expr")}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 6: sumMod64
# ---------------------------------------------------------------------------

def compile_sum_mod64(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    words = [
        ADDI(5, 0, 0), SLLI(11, 11, 3), ADD(11, 10, 11), LD(29, 10, 0),
        ADD(5, 5, 29), ADDI(10, 10, 8), BLTU(10, 11, -12), ADDI(10, 5, 0), JALR(0, 1, 0),
    ]
    cost = CostBound.linear(2, 4, 1, 0, 1, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}
theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
        have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = {{ arrays := [xs], scalars := [] }} := by cases inp; simp_all
        rw [hinp]
        have hcode0 := fetch_at 0 _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
        have hcode1 := fetch_at 1 _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
        have hcode2 := fetch_at 2 _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
        have hcode3 := fetch_at 3 _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
        have hcode4 := fetch_at 4 _ (.ADD  .x5  .x5  .x29) rfl rfl (by decide)
        have hcode5 := fetch_at 5 _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
        have hcode6 := fetch_at 6 _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 12))) rfl rfl (by decide)
        have hcode7 := fetch_at 7 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
        have hcode8 := fetch_at 8 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        let f : Word → Word := fun v => xs.getD v.toNat 0#64
        have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (acc : Word)
            (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
            s.code = loadWords CODE_BASE candidateWords → s.mem = initMemWords IN_BASE xs →
            s.pc = CODE_BASE + 12#64 → s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) → s.getReg .x5 = acc →
            ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 28#64 ∧
              s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
              s'.getReg .x5 = sumRangeAux rem k acc f ∧
              s'.cost.le (s.cost + {{ alu := 2 * rem, mem := rem, branch := rem, mulDiv := 0 }}) := by
          intro rem; induction rem with
          | zero => intro _ _ _ _ h1r; omega
          | succ rem' ih =>
            intro s k acc hsum _ hsc hsm hpc hx1 hx10 hx11 hx5
            have hk_lt : k < xs.length := by omega
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
              (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode3) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 16#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
            have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
              rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
            obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
              (step_ADD s1 .x5 .x5 .x29 (by rw [hcd1, hp1]; exact hcode4))
            have hp2 : s2.pc = CODE_BASE + 20#64 := by rw [hp2', hp1]; rfl
            have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
            have hx5_2 : s2.getReg .x5 = acc + f (BitVec.ofNat 64 k) := by
              rw [hr2]; simp only [↓reduceIte, hx29]
              have hx5_1 : s1.getReg .x5 = acc := by simp [hr1, hx5]
              rw [hx5_1]; simp only [f, bv64_toNat_ofNat_lt k (by omega), List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hk_lt, Option.getD_some]
            obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
              (step_ADDI s2 .x10 .x10 8#12 (by rw [hcd2, hp2]; exact hcode5))
            have hp3 : s3.pc = CODE_BASE + 24#64 := by rw [hp3', hp2]; rfl
            have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
            have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
              rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]; exact ptr_add8 k (by omega)
            have hx11_3 : s3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr3, hr2, hr1, hx11]
            obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_pc
              (step_BLTU s3 .x10 .x11 (BitVec.ofNat 13 (8192 - 12)) (by rw [hcd3, hp3]; exact hcode6)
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
                by rw [hcd4', hcd3], by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hx5_2, sumRangeAux],
                by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
            | succ rem'' =>
              have hlt : k + 1 < xs.length := by omega
              obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hcoe⟩ :=
                ih s4 (k + 1) (acc + f (BitVec.ofNat 64 k)) (by omega) (by omega)
                  (by rw [hcd4', hcd3]) (by rw [hm4', hm3', hm2', hm1', hsm])
                  (by rw [hp4', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp3]; rfl)
                  (by simp [hr4, hr3, hr2, hr1, hx1]) (by rw [hr4, hx10_3]) (by rw [hr4, hx11_3]) (by simp [hr4, hr3, hx5_2])
              refine ⟨4 + str, se, stepN_trans hrun4 hrr, hpe, hce, hx1e, hx5e, ?_⟩
              rw [hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
        let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [] }}
        obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
          (step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
        have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
        have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
        obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
          (step_SLLI p1 .x11 .x11 3#6 (by rw [hcd1, hp1]; exact hcode1))
        have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
        have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
          (step_ADD p2 .x11 .x10 .x11 (by rw [hcd2, hp2]; exact hcode2))
        have hp3_x11 : p3.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]
          have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
          have hx10 : s0.getReg .x10 = IN_BASE := rfl
          rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
        have hrun_pro : stepN 3 s0 = some p3 := by
          rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1s, stepN_cons 0 p2 p3 hp2s, stepN_zero]
        have hp3_c : p3.cost = {{ alu := 3, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco3, hco2, hco1]; rfl
        obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hcod⟩ :=
          hloop xs.length p3 0 0#64 (by omega) h1len (by rw [hcd3', hcd2]) (by rw [hm3', hm2', hm1']; simp [s0])
            (by rw [hp3', hp2]; rfl) (by simp [hr3, hr2, hr1, s0]) (by simp [hr3, hr2, hr1, s0]) hp3_x11
            (by simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
        obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r⟩ := mk_step_reg (by decide)
          (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hcode7))
        have he1_pc : e1.pc = CODE_BASE + 32#64 := by rw [he1_pc', hpd]; rfl
        have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [he1_r]; simp [hx1d]
        have he2r := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd', hcd, he1_pc]; exact hcode8) (by rw [he1_x1]; rfl)
        simp only [MachineState.setReg_x0] at he2r
        obtain ⟨sf, he2, he2_pc', _, _, he2_c, he2_r⟩ := mk_step_pc he2r
        refine ⟨(3 + stl) + 2, sf, stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 sf he2, stepN_zero]),
          by rw [he2_pc', he1_x1]; rfl, ?_, rfl, ?_⟩
        · rw [he2_c, he1_c]; rw [hp3_c] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
            CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
        · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
          have hx10 : sf.getReg .x10 = sumRangeAux xs.length 0 0#64 f := by
            simp only [he2_r, he1_r, ↓reduceIte, hx5d, add_zero_imm]
          simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp,
            EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, hx10, bv64_toNat_ofNat_lt xs.length hmax]
          change (sumRangeAux xs.length 0 0#64 f == sumRangeAux (xs.length - 0) 0 0#64 f) = true
          simp
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, False, "eq_expr")}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 7: is_sorted (v2 pure open-world; standalone + --stdlib WrelaSymExec)
# ---------------------------------------------------------------------------

def _is_sorted_words() -> List[int]:
    return [
        SLLI(11, 11, 3),    # 0  (pc+0):  byte_len = 8 * n
        ADD(11, 10, 11),    # 1  (pc+4):  end = IN_BASE + 8 * n
        LD(5, 10, 0),       # 2  (pc+8):  prev = xs[0]
        ADDI(10, 10, 8),    # 3  (pc+12): ptr = IN_BASE + 8
        BGEU(10, 11, 24),   # 4  (pc+16): if ptr >= end goto ret_sorted (pc+40, w10)
        LD(29, 10, 0),      # 5  (pc+20): cur = xs[k]
        BLTU(29, 5, 24),    # 6  (pc+24): if cur < prev goto ret_unsorted (pc+48, w12)
        ADDI(5, 29, 0),     # 7  (pc+28): prev = cur
        ADDI(10, 10, 8),    # 8  (pc+32): ptr += 8
        BLTU(10, 11, -16),  # 9  (pc+36): if ptr < end goto loop (pc+20, w5)
        ADDI(10, 0, 1),     # 10 (pc+40): a0 = 1 (sorted)
        JALR(0, 1, 0),      # 11 (pc+44): ret
        ADDI(10, 0, 0),     # 12 (pc+48): a0 = 0 (unsorted)
        JALR(0, 1, 0),      # 13 (pc+52): ret
    ]


def compile_is_sorted_stdlib(spec: ParsedSpec, stdlib: str) -> Tuple[List[int], CostBound, str]:
    words = _is_sorted_words()
    cost = CostBound.linear(2, 2, 1, 0, 2, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge
import {stdlib}

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open {stdlib}

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
        have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = {{ arrays := [xs], scalars := [] }} := by cases inp; simp_all
        rw [hinp]
        obtain ⟨p2, hpro, hp2_pc, hp2_cd, hp2_m, hp2_x1, hp2_x10, hp2_x11, _, hp2_c⟩ :=
          {stdlib}.pure_ptr_prologue candidateWords {{ arrays := [xs], scalars := [] }} xs rfl hmax rfl rfl
        obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
          (step_LD p2 .x5 .x10 0#12 (fetch_at_code candidateWords p2 2 _ hp2_cd hp2_pc rfl (by decide))
            (by rw [hp2_x10, add_zero_imm]; exact inBase_valid 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2_pc]; rfl
        have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hp2_cd]
        have hx5_3 : p3.getReg .x5 = xs[0]'(by omega) := by
          rw [hr3]; simp only [↓reduceIte, hp2_m, hp2_x10, add_zero_imm]; exact readDword_initPureMem xs 0 (by omega) hmax
        obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
          (step_ADDI p3 .x10 .x10 8#12 (fetch_at_code candidateWords p3 3 _ hcd3 hp3 rfl (by decide)))
        have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
        have hcd4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
        have hx10_4 : p4.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
          rw [hr4]; simp only [↓reduceIte]; simp only [hr3, reduceCtorEq, ↓reduceIte, hp2_x10]; exact ptr_add8 0 (by unfold MAX_ARRAY_LEN; omega)
        have hx11_4 : p4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr4, hr3, hp2_x11]
        obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc
          (step_BGEU p4 .x10 .x11 24#13 (fetch_at_code candidateWords p4 4 _ hcd4 hp4 rfl (by decide))
            (by decide) (fun _ => by rw [hp4]; rfl))
        have hrun5 : stepN 5 (initPureState candidateWords {{ arrays := [xs], scalars := [] }}) = some p5 :=
          stepN_trans hpro (by rw [stepN_cons 2 p2 p3 hp2s, stepN_cons 1 p3 p4 hp3s, stepN_cons 0 p4 p5 hp4s, stepN_zero])
        have hp5_c : p5.cost = {{ alu := 3, mem := 1, branch := 1, mulDiv := 0 }} := by rw [hco5, hco4, hco3, hp2_c]; rfl
        have hult5 : BitVec.ult (p4.getReg .x10) (p4.getReg .x11) = decide (1 < xs.length) := by
          rw [hx10_4, hx11_4]; exact ptr_ult_iff 1 xs.length (by unfold MAX_ARRAY_LEN; omega) hmax
        by_cases h1lt : 1 < xs.length
        · let Inv : Nat → MachineState → Prop := fun k s =>
            1 ≤ k ∧ s.code = loadWords CODE_BASE candidateWords ∧ s.mem = initMemWords IN_BASE xs ∧
            s.pc = CODE_BASE + 20#64 ∧ s.getReg .x1 = HALT_ADDR ∧
            s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
            ∃ hk : k - 1 < xs.length, s.getReg .x5 = xs[k - 1]'hk
          let bad : Nat → Prop := fun k => ∃ (h1 : 1 ≤ k) (hk : k < xs.length), BitVec.ult (xs[k]'hk) (xs[k - 1]'(by omega)) = true
          have hiter : ∀ k (hk : k < xs.length) s, Inv k s →
              (bad k ∧ ∃ st s', stepN st s = some s' ∧ s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) ∧
                s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
                s'.cost.le (s.cost + {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }})) ∨
              (¬ bad k ∧ ∃ st s', stepN st s = some s' ∧
                s'.cost.le (s.cost + {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }}) ∧
                (k + 1 < xs.length → Inv (k + 1) s') ∧
                (k + 1 = xs.length → s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) ∧
                  s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR)) := by
            intro k hk s ⟨hk1, hsc, hsm, hpc, hx1, hx10, hx11, hk1lt, hx5⟩
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
              (step_LD s .x29 .x10 0#12 (fetch_at_code candidateWords s 5 _ hsc hpc rfl (by decide))
                (by rw [hx10, add_zero_imm]; exact inBase_valid k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 24#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
            have hx29 : s1.getReg .x29 = xs[k]'hk := by
              rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk hmax
            have hx5_1 : s1.getReg .x5 = xs[k - 1]'hk1lt := by simp [hr1, hx5]
            have hs2r := step_BLTU s1 .x29 .x5 24#13 (fetch_at_code candidateWords s1 6 _ hcd1 hp1 rfl (by decide))
              (by decide) (fun _ => by rw [hp1]; rfl)
            have ht : s1.pc + BitVec.signExtend 64 24#13 = CODE_BASE + 48#64 := by rw [hp1]; rfl
            have hf : s1.pc + 4#64 = CODE_BASE + 28#64 := by rw [hp1]; rfl
            rw [ht, hf, hx29, hx5_1] at hs2r
            cases hcond : BitVec.ult (xs[k]'hk) (xs[k - 1]'hk1lt) with
            | true =>
              rw [hcond] at hs2r; simp only [↓reduceIte] at hs2r
              obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hs2r
              exact Or.inl ⟨⟨hk1, hk, hcond⟩, 2, s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                hp2', by rw [hcd2', hcd1], by simp [hr2, hr1, hx1], by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
            | false =>
              rw [hcond] at hs2r; simp only [Bool.false_eq_true, ↓reduceIte] at hs2r
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2r
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                (step_ADDI s2 .x5 .x29 0#12 (fetch_at_code candidateWords s2 7 _ hcd2 hp2' rfl (by decide)))
              have hp3 : s3.pc = CODE_BASE + 32#64 := by rw [hp3', hp2']; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
                (step_ADDI s3 .x10 .x10 8#12 (fetch_at_code candidateWords s3 8 _ hcd3 hp3 rfl (by decide)))
              have hp4 : s4.pc = CODE_BASE + 36#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
              have hx10_4' : s4.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [hr4]; simp only [↓reduceIte]; simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]; exact ptr_add8 k (by omega)
              have hx11_4' : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr4, hr3, hr2, hr1, hx11]
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc
                (step_BLTU s4 .x10 .x11 (BitVec.ofNat 13 (8192 - 16))
                  (fetch_at_code candidateWords s4 9 _ hcd4 hp4 rfl (by decide)) (by decide) (fun _ => by rw [hp4]; rfl))
              have hult : BitVec.ult (s4.getReg .x10) (s4.getReg .x11) = decide (k + 1 < xs.length) := by
                rw [hx10_4', hx11_4']; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
              refine Or.inr ⟨fun ⟨_, _, h⟩ => by rw [hcond] at h; exact Bool.noConfusion h, 5, s5,
                by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
                by rw [hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp,
                fun hlt => ⟨by omega, by rw [hcd5', hcd4], by rw [hm5', hm4', hm3', hm2', hm1', hsm],
                  by rw [hp5', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp4]; rfl,
                  by simp [hr5, hr4, hr3, hr2, hr1, hx1], by rw [hr5, hx10_4'], by rw [hr5, hx11_4'],
                  ⟨hk, by simp [hr5, hr4, hr3, hr2, hx29]⟩⟩,
                fun heq => ⟨by rw [hp5', hult, decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte, hp4]; rfl,
                  by rw [hcd5', hcd4], by simp [hr5, hr4, hr3, hr2, hr1, hx1]⟩⟩
          obtain ⟨stl, sf, hrl, hpf, hcf, hres⟩ :=
            {stdlib}.scan_early_exit candidateWords xs.length Inv bad 10 12 1#12 0#12
              {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }} rfl rfl (by decide) rfl rfl (by decide)
              hiter (xs.length - 1) 1 (by omega) (by omega) p5
              ⟨Nat.le_refl _, by rw [hcd5', hcd4], by rw [hm5', hm4', hm3', hp2_m],
               by rw [hp5', hult5, decide_eq_true h1lt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp4]; rfl,
               by simp [hr5, hr4, hr3, hp2_x1], by rw [hr5, hx10_4], by rw [hr5, hx11_4],
               ⟨by omega, by simp [hr5, hr4, hx5_3]⟩⟩
          refine ⟨5 + stl, sf, stepN_trans hrun5 hrl, hpf, ?_, rfl, ?_⟩
          · rw [hp5_c] at hcf; obtain ⟨ha, hm, hb, hd⟩ := hcf
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound,
              {stdlib}.ceilDiv_one, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hres with ⟨hx10, k, hk1, hklt, _, _, hviol⟩ | ⟨hx10, hall⟩
            · have hx : sf.getReg .x10 = 0#64 := hx10
              rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun h => absurd h (by decide), fun hsort => ?_⟩
                have hle := hsort (k - 1) (Nat.zero_le _) (by rw [bv64_toNat_ofNat_lt xs.length hmax]; omega)
                  k (by simp only [EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt (k - 1) (by omega)]; omega)
                  (by simp only [EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hklt)
                simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero, List.getD_cons_succ] at hle
                rw [bv64_toNat_ofNat_lt (k - 1) (by omega), bv64_toNat_ofNat_lt k (by omega),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some] at hle
                simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at hle hviol; omega
            · have hx : sf.getReg .x10 = 1#64 := hx10
              rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun _ i _ hilt j hij hjlt => ?_, fun _ => rfl⟩
                rw [bv64_toNat_ofNat_lt xs.length hmax] at hilt
                simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero, List.getD_cons_succ] at hij hjlt ⊢
                rw [bv64_toNat_ofNat_lt i (by omega)] at hij
                rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                rw [bv64_toNat_ofNat_lt i (by omega), bv64_toNat_ofNat_lt j (by omega),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
                exact {stdlib}.adj_le_imp_sorted xs (fun k hk1 hklt =>
                  {stdlib}.ule_of_not_ult (by
                    cases h : BitVec.ult (xs[k]'hklt) (xs[k - 1]'(by omega)) with
                    | false => rfl
                    | true => exact absurd ⟨hk1, hklt, h⟩ (hall k hk1 hklt))) i j hilt hjlt hij
        · have hlen1 : xs.length = 1 := by omega
          obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := {stdlib}.ret_const_epi candidateWords 10 1#12 p5
            (by rw [hcd5', hcd4]) (by rw [hp5', hult5, decide_eq_false h1lt]; simp only [Bool.not_false, ↓reduceIte, hp4]; rfl)
            (by simp [hr5, hr4, hr3, hp2_x1]) rfl rfl (by decide)
          refine ⟨5 + 2, sf, stepN_trans hrun5 hre, hpf,
            by rw [hcf, hp5_c]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, {stdlib}.ceilDiv_one, hlen1],
            rfl, ?_⟩
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          have hx : sf.getReg .x10 = 1#64 := hx10f
          rcases hp with rfl | rfl
          · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
          · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
            refine ⟨fun _ i _ hilt j hij hjlt => ?_, fun _ => rfl⟩
            rw [bv64_toNat_ofNat_lt xs.length hmax] at hilt
            simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero] at hij hjlt ⊢
            rw [bv64_toNat_ofNat_lt i (by omega)] at hij; rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
            have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0; subst hj0; exact {stdlib}.ule_refl _
{pure_linear_budget(spec, use_symexec_ceil=True)}{pure_nonvacuous_1arr(spec, False, "le_one")}"""
    return words, cost, sol


def compile_is_sorted_standalone(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    words = _is_sorted_words()
    cost = CostBound.linear(2, 2, 1, 0, 2, 0, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{ORDER_HELPERS}
private theorem adj_le_imp_sorted (xs : List Word)
    (hadj : ∀ (k : Nat) (_hk : 1 ≤ k) (hlt : k < xs.length), BitVec.ule (xs[k - 1]'(by omega)) (xs[k]'hlt) = true) :
    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → BitVec.ule (xs[i]'hi) (xs[j]'hj) = true := by
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact ule_refl _
  | succ d ih =>
    have hstep := hadj (i + d + 1) (by omega) hj
    have hsub : i + d + 1 - 1 = i + d := by omega
    simp only [hsub] at hstep
    exact ule_trans (ih (by omega) (by omega)) hstep

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
        have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = {{ arrays := [xs], scalars := [] }} := by cases inp; simp_all
        rw [hinp]
        have hcode0  := fetch_at 0  _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
        have hcode1  := fetch_at 1  _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
        have hcode2  := fetch_at 2  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
        have hcode3  := fetch_at 3  _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
        have hcode4  := fetch_at 4  _ (.BGEU .x10 .x11 24#13) rfl rfl (by decide)
        have hcode5  := fetch_at 5  _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
        have hcode6  := fetch_at 6  _ (.BLTU .x29 .x5  24#13) rfl rfl (by decide)
        have hcode7  := fetch_at 7  _ (.ADDI .x5  .x29 0#12) rfl rfl (by decide)
        have hcode8  := fetch_at 8  _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
        have hcode9  := fetch_at 9  _ (.BLTU .x10 .x11 (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
        have hcode10 := fetch_at 10 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
        have hcode11 := fetch_at 11 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        have hcode12 := fetch_at 12 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
        have hcode13 := fetch_at 13 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        have hepi1 : ∀ s : MachineState, s.code = loadWords CODE_BASE candidateWords →
            s.pc = CODE_BASE + 40#64 → s.getReg .x1 = HALT_ADDR →
            ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = 1#64 ∧
              sf.cost = s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
          intro s hsc hpc hx1
          obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hcode10))
          have hp1 : s1.pc = CODE_BASE + 44#64 := by rw [hp1', hpc]; rfl
          have hx1' : s1.getReg .x1 = HALT_ADDR := by rw [hr1]; simp [hx1]
          have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hsc, hp1]; exact hcode11) (by rw [hx1']; rfl)
          simp only [MachineState.setReg_x0] at hs2r
          obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
          exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
            by rw [hp2', hx1']; rfl, by simp only [hr2, hr1, ↓reduceIte]; rfl, by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩
        have hepi0 : ∀ s : MachineState, s.code = loadWords CODE_BASE candidateWords →
            s.pc = CODE_BASE + 48#64 → s.getReg .x1 = HALT_ADDR →
            ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = 0#64 ∧
              sf.cost = s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
          intro s hsc hpc hx1
          obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x0 0#12 (by rw [hsc, hpc]; exact hcode12))
          have hp1 : s1.pc = CODE_BASE + 52#64 := by rw [hp1', hpc]; rfl
          have hx1' : s1.getReg .x1 = HALT_ADDR := by rw [hr1]; simp [hx1]
          have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hsc, hp1]; exact hcode13) (by rw [hx1']; rfl)
          simp only [MachineState.setReg_x0] at hs2r
          obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
          exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
            by rw [hp2', hx1']; rfl, by simp only [hr2, hr1, ↓reduceIte]; rfl, by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩
        have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat)
            (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem) (_hk1 : 1 ≤ k),
            s.code = loadWords CODE_BASE candidateWords → s.mem = initMemWords IN_BASE xs →
            s.pc = CODE_BASE + 20#64 → s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
            s.getReg .x5 = xs[k - 1]'(by omega) →
            (∀ (j : Nat) (_hj1 : 1 ≤ j) (hj : j < k), BitVec.ule (xs[j - 1]'(by omega)) (xs[j]'(by omega)) = true) →
            ∃ steps sf, stepN steps s = some sf ∧ sf.pc = HALT_ADDR ∧
              sf.cost.le (s.cost + {{ alu := 2 * rem + 1, mem := rem, branch := 2 * rem + 1, mulDiv := 0 }}) ∧
              ((sf.getReg .x10 = 0#64 ∧ ∃ j, ∃ (_ : 1 ≤ j) (hj : j < xs.length), BitVec.ult (xs[j]'hj) (xs[j - 1]'(by omega)) = true) ∨
               (sf.getReg .x10 = 1#64 ∧ ∀ (j : Nat) (_ : 1 ≤ j) (hj : j < xs.length), BitVec.ule (xs[j - 1]'(by omega)) (xs[j]'hj) = true)) := by
          intro rem; induction rem with
          | zero => intro _ _ _ h1r; omega
          | succ rem' ih =>
            intro s k hsum _ hk1 hsc hsm hpc hx1 hx10 hx11 hx5 hprev
            have hk_lt : k < xs.length := by omega
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
              (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode5) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 24#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
            have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
              rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]; exact readDword_initPureMem xs k hk_lt hmax
            have hx5_1 : s1.getReg .x5 = xs[k - 1]'(by omega) := by simp [hr1, hx5]
            have hs2r := step_BLTU s1 .x29 .x5 24#13 (by rw [hcd1, hp1]; exact hcode6) (by decide) (fun _ => by rw [hp1]; rfl)
            have ht : s1.pc + BitVec.signExtend 64 24#13 = CODE_BASE + 48#64 := by rw [hp1]; rfl
            have hf : s1.pc + 4#64 = CODE_BASE + 28#64 := by rw [hp1]; rfl
            rw [ht, hf, hx29, hx5_1] at hs2r
            cases hcond : BitVec.ult (xs[k]'hk_lt) (xs[k - 1]'(by omega)) with
            | true =>
              rw [hcond] at hs2r; simp only [↓reduceIte] at hs2r
              obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ := mk_step_pc hs2r
              obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi0 s2 (by rw [hcd2', hcd1]) hp2' (by simp [hr2, hr1, hx1])
              refine ⟨2 + 2, sf, stepN_trans (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]) hre,
                hpf, by rw [hcf, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                Or.inl ⟨hx10f, k, hk1, hk_lt, hcond⟩⟩
            | false =>
              rw [hcond] at hs2r; simp only [Bool.false_eq_true, ↓reduceIte] at hs2r
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2r
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact hcode7))
              have hp3 : s3.pc = CODE_BASE + 32#64 := by rw [hp3', hp2']; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
                (step_ADDI s3 .x10 .x10 8#12 (by rw [hcd3, hp3]; exact hcode8))
              have hp4 : s4.pc = CODE_BASE + 36#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
              have hx10_4' : s4.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [hr4]; simp only [↓reduceIte]; simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]; exact ptr_add8 k (by omega)
              have hx11_4' : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr4, hr3, hr2, hr1, hx11]
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc
                (step_BLTU s4 .x10 .x11 (BitVec.ofNat 13 (8192 - 16)) (by rw [hcd4, hp4]; exact hcode9)
                  (by decide) (fun _ => by rw [hp4]; rfl))
              have hult : BitVec.ult (s4.getReg .x10) (s4.getReg .x11) = decide (k + 1 < xs.length) := by
                rw [hx10_4', hx11_4']; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
              have hrun5 : stepN 5 s = some s5 := by
                rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
              have hprev1 : ∀ (j : Nat) (_ : 1 ≤ j) (hj : j < k + 1), BitVec.ule (xs[j - 1]'(by omega)) (xs[j]'(by omega)) = true := by
                intro j hj1 hj; by_cases hjk : j < k; exact hprev j hj1 hjk
                have hjeq : j = k := by omega
                subst hjeq; exact ule_of_not_ult hcond
              cases rem' with
              | zero =>
                have hnl : ¬ (k + 1 < xs.length) := by omega
                obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi1 s5 (by rw [hcd5', hcd4])
                  (by rw [hp5', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp4]; rfl)
                  (by simp [hr5, hr4, hr3, hr2, hr1, hx1])
                refine ⟨5 + 2, sf, stepN_trans hrun5 hre, hpf,
                  by rw [hcf, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inr ⟨hx10f, fun j hj1 hj => hprev1 j hj1 (by omega)⟩⟩
              | succ rem'' =>
                have hlt : k + 1 < xs.length := by omega
                obtain ⟨str, sf, hrr, hpf, hcf, hrf⟩ :=
                  ih s5 (k + 1) (by omega) (by omega) (by omega) (by rw [hcd5', hcd4]) (by rw [hm5', hm4', hm3', hm2', hm1', hsm])
                    (by rw [hp5', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp4]; rfl)
                    (by simp [hr5, hr4, hr3, hr2, hr1, hx1]) (by rw [hr5, hx10_4']) (by rw [hr5, hx11_4'])
                    (by simp [hr5, hr4, hr3, hr2, hx29]) hprev1
                refine ⟨5 + str, sf, stepN_trans hrun5 hrr, hpf, ?_, hrf⟩
                rw [hco5, hco4, hco3, hco2, hco1] at hcf; obtain ⟨ha, hm, hb, hd⟩ := hcf
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
        let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [] }}
        obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
          (step_SLLI s0 .x11 .x11 3#6 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
        have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
        have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
        obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
          (step_ADD p1 .x11 .x10 .x11 (by rw [hcd1, hp1]; exact hcode1))
        have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
        have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        have hp2_x10 : p2.getReg .x10 = IN_BASE := by simp [hr2, hr1, s0]
        have hp2_x11 : p2.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          rw [hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [reduceCtorEq, ↓reduceIte]; rw [hr1]; simp only [↓reduceIte]
          have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
          have hx10 : s0.getReg .x10 = IN_BASE := rfl
          rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
        obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
          (step_LD p2 .x5 .x10 0#12 (by rw [hcd2, hp2]; exact hcode2)
            (by rw [hp2_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
        have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
        have hx5_3 : p3.getReg .x5 = xs[0]'(by omega) := by
          rw [hr3]; simp only [↓reduceIte, hm2', hm1', hp2_x10, add_zero_imm, s0, initPureState_mem]
          have hfl : ([xs] : List (List Word)).flatten = xs := by simp
          have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
          rw [hfl, h0']; exact readDword_initPureMem xs 0 (by omega) hmax
        obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
          (step_ADDI p3 .x10 .x10 8#12 (by rw [hcd3, hp3]; exact hcode3))
        have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
        have hcd4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
        have hx10_4 : p4.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by
          rw [hr4]; simp only [↓reduceIte]; simp only [hr3, reduceCtorEq, ↓reduceIte, hp2_x10]
          have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
          rw [h0']; exact ptr_add8 0 (by unfold MAX_ARRAY_LEN; omega)
        have hx11_4 : p4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by simp [hr4, hr3, hp2_x11]
        obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc
          (step_BGEU p4 .x10 .x11 24#13 (by rw [hcd4, hp4]; exact hcode4) (by decide) (fun _ => by rw [hp4]; rfl))
        have hrun5 : stepN 5 s0 = some p5 := by
          rw [stepN_cons 4 s0 p1 hp0, stepN_cons 3 p1 p2 hp1s, stepN_cons 2 p2 p3 hp2s,
              stepN_cons 1 p3 p4 hp3s, stepN_cons 0 p4 p5 hp4s, stepN_zero]
        have hp5_c : p5.cost = {{ alu := 3, mem := 1, branch := 1, mulDiv := 0 }} := by rw [hco5, hco4, hco3, hco2, hco1]; rfl
        have hult5 : BitVec.ult (p4.getReg .x10) (p4.getReg .x11) = decide (1 < xs.length) := by
          rw [hx10_4, hx11_4]; exact ptr_ult_iff 1 xs.length (by unfold MAX_ARRAY_LEN; omega) hmax
        by_cases h1lt : 1 < xs.length
        · obtain ⟨stl, sf, hrl, hpf, hcf, hres⟩ :=
            hloop (xs.length - 1) p5 1 (by omega) (by omega) (by omega)
              (by rw [hcd5', hcd4]) (by rw [hm5', hm4', hm3', hm2', hm1']; simp [s0])
              (by rw [hp5', hult5, decide_eq_true h1lt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp4]; rfl)
              (by simp [hr5, hr4, hr3, hr2, hr1, s0]) (by rw [hr5, hx10_4]) (by rw [hr5, hx11_4])
              (by simp [hr5, hr4, hx5_3]) (fun j hj1 hj => by omega)
          refine ⟨5 + stl, sf, stepN_trans hrun5 hrl, hpf, ?_, rfl, ?_⟩
          · rw [hp5_c] at hcf; obtain ⟨ha, hm, hb, hd⟩ := hcf
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hres with ⟨hx, k, hk1, hklt, hviol⟩ | ⟨hx, hall⟩
            · rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun h => absurd h (by decide), fun hsort => ?_⟩
                have hle := hsort (k - 1) (Nat.zero_le _) (by rw [bv64_toNat_ofNat_lt xs.length hmax]; omega)
                  k (by simp only [EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt (k - 1) (by omega)]; omega)
                  (by simp only [EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hklt)
                simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero, List.getD_cons_succ] at hle
                rw [bv64_toNat_ofNat_lt (k - 1) (by omega), bv64_toNat_ofNat_lt k (by omega),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some] at hle
                simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at hle hviol; omega
            · rcases hp with rfl | rfl
              · simp [hx, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx]
                refine ⟨fun _ i _ hilt j hij hjlt => ?_, fun _ => rfl⟩
                rw [bv64_toNat_ofNat_lt xs.length hmax] at hilt
                simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero, List.getD_cons_succ] at hij hjlt ⊢
                rw [bv64_toNat_ofNat_lt i (by omega)] at hij; rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                rw [bv64_toNat_ofNat_lt i (by omega), bv64_toNat_ofNat_lt j (by omega),
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
                exact adj_le_imp_sorted xs hall i j hilt hjlt hij
        · have hlen1 : xs.length = 1 := by omega
          obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi1 p5 (by rw [hcd5', hcd4])
            (by rw [hp5', hult5, decide_eq_false h1lt]; simp only [Bool.not_false, ↓reduceIte, hp4]; rfl)
            (by simp [hr5, hr4, hr3, hr2, hr1, s0])
          refine ⟨5 + 2, sf, stepN_trans hrun5 hre, hpf,
            by rw [hcf, hp5_c]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, hlen1],
            rfl, ?_⟩
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp [hx10f, evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
          · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, hx10f]
            refine ⟨fun _ i _ hilt j hij hjlt => ?_, fun _ => rfl⟩
            rw [bv64_toNat_ofNat_lt xs.length hmax] at hilt
            simp only [EvalEnv.pushBVar, evalExpr, List.getD_cons_zero] at hij hjlt ⊢
            rw [bv64_toNat_ofNat_lt i (by omega)] at hij; rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
            have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0; subst hj0; exact ule_refl _
{pure_linear_budget(spec)}{pure_nonvacuous_1arr(spec, False, "le_one")}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 8: binary_search (v2 genuine O(log n) RV64I binary search!)
# ---------------------------------------------------------------------------

def compile_binary_search(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    words = [
        ADDI(5, 0, 0),      # 0  (pc+0):  lo = 0
        ADDI(6, 11, 0),     # 1  (pc+4):  hi = n
        # loop (pc+8, w2): 0 <= lo < hi <= n
        ADD(7, 5, 6),       # 2  (pc+8):  s = lo + hi
        SRLI(7, 7, 1),      # 3  (pc+12): mid = (lo + hi) >> 1
        SLLI(28, 7, 3),     # 4  (pc+16): off = mid * 8
        ADD(28, 10, 28),    # 5  (pc+20): addr = IN_BASE + off
        LD(29, 28, 0),      # 6  (pc+24): val = xs[mid]
        BEQ(29, 12, 32),    # 7  (pc+28): if val == target goto found (pc+60, w15)
        BLTU(29, 12, 12),   # 8  (pc+32): if val < target goto go_right (pc+44, w11)
        ADDI(6, 7, 0),      # 9  (pc+36): hi = mid
        JAL(0, 8),          # 10 (pc+40): goto check (pc+48, w12)
        ADDI(5, 7, 1),      # 11 (pc+44): lo = mid + 1
        BLTU(5, 6, -40),    # 12 (pc+48): if lo < hi goto loop (pc+8, w2)
        ADDI(10, 11, 0),    # 13 (pc+52): a0 = n (not_found)
        JALR(0, 1, 0),      # 14 (pc+56): ret
        ADDI(10, 7, 0),     # 15 (pc+60): a0 = mid (found)
        JALR(0, 1, 0),      # 16 (pc+64): ret
    ]
    # Sublinear O(log n) CostBound: alu=5*log2(n)+8, mem=1*log2(n)+1, branch=4*log2(n)+5, mulDiv=0
    # Total = 10*log2(n)+14 <= 16*log2(n)+32 for all 1 <= n <= 1024!
    cost = CostBound(
        alu=AxisBound(lin_num=0, lin_den=1, log_mul=5, quad_mul=0, const_val=8),
        mem=AxisBound(lin_num=0, lin_den=1, log_mul=1, quad_mul=0, const_val=1),
        branch=AxisBound(lin_num=0, lin_den=1, log_mul=4, quad_mul=0, const_val=5),
        mul_div=AxisBound(lin_num=0, lin_den=1, log_mul=0, quad_mul=0, const_val=0),
    )
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}
private theorem nat_log2_div2 (d : Nat) (h : 2 ≤ d) : Nat.log2 d = Nat.log2 (d / 2) + 1 := by
  rw [Nat.log2_def]; simp [h]

private theorem nat_log2_zero_eq_one (d : Nat) (h1 : 1 ≤ d) (h0 : Nat.log2 d = 0) : d = 1 := by
  by_cases h2 : 2 ≤ d
  · have := nat_log2_div2 d h2; omega
  · omega

private theorem nat_log2_mono {{a b : Nat}} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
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

private theorem bv64_add_one_lt (m : Nat) (hm : m + 1 < 2 ^ 64) :
    BitVec.ofNat 64 m + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (m + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, h1,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ult_ofNat (a b : Nat) (ha : a ≤ MAX_ARRAY_LEN) (hb : b ≤ MAX_ARRAY_LEN) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult; rw [bv64_toNat_ofNat_lt a ha, bv64_toNat_ofNat_lt b hb]

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
          have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have h1len : 1 ≤ xs.length := by omega
          have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = {{ arrays := [xs], scalars := [target] }} := by cases inp; simp_all
          rw [hinp]
          have hsorted : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≤ j → (xs[i]'hi).toNat ≤ (xs[j]'hj).toNat := by
            intro i j hi hj hij
            have hr0 := hreqs _ (List.mem_cons_self ..)
            rw [hinp] at hr0
            have hle := hr0 i (Nat.zero_le _) (by simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hi)
              j (by simp only [evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt i (by omega)]; exact hij)
              (by simp only [evalExpr, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hj)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, List.getD_cons_succ] at hle
            rw [bv64_toNat_ofNat_lt i (by omega), bv64_toNat_ofNat_lt j (by omega),
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hle
            simp only [BitVec.ule, decide_eq_true_eq] at hle; exact hle
          have hcode0  := fetch_at 0  _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
          have hcode1  := fetch_at 1  _ (.ADDI .x6  .x11 0#12) rfl rfl (by decide)
          have hcode2  := fetch_at 2  _ (.ADD  .x7  .x5  .x6)  rfl rfl (by decide)
          have hcode3  := fetch_at 3  _ (.SRLI .x7  .x7  1#6)  rfl rfl (by decide)
          have hcode4  := fetch_at 4  _ (.SLLI .x28 .x7  3#6)  rfl rfl (by decide)
          have hcode5  := fetch_at 5  _ (.ADD  .x28 .x10 .x28) rfl rfl (by decide)
          have hcode6  := fetch_at 6  _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
          have hcode7  := fetch_at 7  _ (.BEQ  .x29 .x12 32#13) rfl rfl (by decide)
          have hcode8  := fetch_at 8  _ (.BLTU .x29 .x12 12#13) rfl rfl (by decide)
          have hcode9  := fetch_at 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
          have hcode10 := fetch_at 10 _ (.JAL  .x0  8#21)      rfl rfl (by decide)
          have hcode11 := fetch_at 11 _ (.ADDI .x5  .x7  1#12) rfl rfl (by decide)
          have hcode12 := fetch_at 12 _ (.BLTU .x5  .x6  (BitVec.ofNat 13 (8192 - 40))) rfl rfl (by decide)
          have hcode13 := fetch_at 13 _ (.ADDI .x10 .x11 0#12) rfl rfl (by decide)
          have hcode14 := fetch_at 14 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hcode15 := fetch_at 15 _ (.ADDI .x10 .x7  0#12) rfl rfl (by decide)
          have hcode16 := fetch_at 16 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          have hfound : ∀ (s : MachineState) (mid : Nat),
              s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 60#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x7 = BitVec.ofNat 64 mid →
              ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = BitVec.ofNat 64 mid ∧
                sf.cost = s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
            intro s mid hsc hpc hx1 hx7
            obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x7 0#12 (by rw [hsc, hpc]; exact hcode15))
            have hp1 : s1.pc = CODE_BASE + 64#64 := by rw [hp1', hpc]; rfl
            have hx1' : s1.getReg .x1 = HALT_ADDR := by rw [hr1]; simp [hx1]
            have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hsc, hp1]; exact hcode16) (by rw [hx1']; rfl)
            simp only [MachineState.setReg_x0] at hs2r
            obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
            exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
              by rw [hp2', hx1']; rfl, by simp only [hr2, hr1, ↓reduceIte, hx7, add_zero_imm],
              by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩
          have hnotfound : ∀ (s : MachineState),
              s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 52#64 →
              s.getReg .x1 = HALT_ADDR → s.getReg .x11 = BitVec.ofNat 64 xs.length →
              ∃ sf, stepN 2 s = some sf ∧ sf.pc = HALT_ADDR ∧ sf.getReg .x10 = BitVec.ofNat 64 xs.length ∧
                sf.cost = s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
            intro s hsc hpc hx1 hx11
            obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide) (step_ADDI s .x10 .x11 0#12 (by rw [hsc, hpc]; exact hcode13))
            have hp1 : s1.pc = CODE_BASE + 56#64 := by rw [hp1', hpc]; rfl
            have hx1' : s1.getReg .x1 = HALT_ADDR := by rw [hr1]; simp [hx1]
            have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hsc, hp1]; exact hcode14) (by rw [hx1']; rfl)
            simp only [MachineState.setReg_x0] at hs2r
            obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
            exact ⟨s2, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
              by rw [hp2', hx1']; rfl, by simp only [hr2, hr1, ↓reduceIte, hx11, add_zero_imm],
              by rw [hco2, hco1, CostVec.add_assoc]; rfl⟩
          -- Induction on logarithmic fuel `f` with `Nat.log2 (hi - lo) ≤ f`!
          have hloop : ∀ (f : Nat) (s : MachineState) (lo hi : Nat),
              lo < hi → hi ≤ xs.length → Nat.log2 (hi - lo) ≤ f →
              s.code = loadWords CODE_BASE candidateWords → s.mem = initMemWords IN_BASE xs →
              s.pc = CODE_BASE + 8#64 → s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 xs.length →
              s.getReg .x12 = target → s.getReg .x5 = BitVec.ofNat 64 lo → s.getReg .x6 = BitVec.ofNat 64 hi →
              (∀ j (hj : j < xs.length), j < lo → (xs[j]'hj).toNat < target.toNat) →
              (∀ j (hj : j < xs.length), hi ≤ j → target.toNat < (xs[j]'hj).toNat) →
              ∃ steps sf, stepN steps s = some sf ∧ sf.pc = HALT_ADDR ∧
                sf.cost.le (s.cost + {{ alu := 5 * f + 6, mem := f + 1, branch := 4 * f + 5, mulDiv := 0 }}) ∧
                ((∃ idx, ∃ hidx : idx < xs.length, sf.getReg .x10 = BitVec.ofNat 64 idx ∧ xs[idx]'hidx = target) ∨
                 (sf.getReg .x10 = BitVec.ofNat 64 xs.length ∧ ∀ j (hj : j < xs.length), xs[j]'hj ≠ target)) := by
            intro f; induction f with
            | zero =>
              intro s lo hi hlt hhi hlog hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6 hleft hright
              have hlen1 : hi - lo = 1 := nat_log2_zero_eq_one (hi - lo) (by omega) (by omega)
              have hmid : (lo + hi) / 2 = lo := by omega
              have hlo_lt : lo < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide) (step_ADD s .x7 .x5 .x6 (by rw [hsc, hpc]; exact hcode2))
              have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_SRLI s1 .x7 .x7 1#6 (by rw [hcd1, hp1]; exact hcode3))
              have hp2 : s2.pc = CODE_BASE + 16#64 := by rw [hp2', hp1]; rfl
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 lo := by
                rw [hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [↓reduceIte, hx5, hx6]
                have hsh : (1#6 : BitVec 6).toNat = 1 := rfl
                rw [hsh, bv64_mid_calc lo hi (by unfold MAX_ARRAY_LEN at hmax; omega), hmid]
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI s2 .x28 .x7 3#6 (by rw [hcd2, hp2]; exact hcode4))
              have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2]; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADD s3 .x28 .x10 .x28 (by rw [hcd3, hp3]; exact hcode5))
              have hp4 : s4.pc = CODE_BASE + 24#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
              have hx28_4 : s4.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * lo) := by
                rw [hr4]; simp only [↓reduceIte]; simp only [hr3, reduceCtorEq, ↓reduceIte, hx7_2]
                simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]
                exact congrArg (IN_BASE + ·) (sll3_mul8 lo (by omega))
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide)
                (step_LD s4 .x29 .x28 0#12 (by rw [hcd4, hp4]; exact hcode6) (by rw [hx28_4, add_zero_imm]; exact inBase_valid_dword lo (by omega)))
              have hp5 : s5.pc = CODE_BASE + 28#64 := by rw [hp5', hp4]; rfl
              have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
              have hx29_5 : s5.getReg .x29 = xs[lo]'hlo_lt := by
                rw [hr5]; simp only [↓reduceIte, hm4', hm3', hm2', hm1', hsm, hx28_4, add_zero_imm]
                exact readDword_initPureMem xs lo hlo_lt hmax
              have hx12_5 : s5.getReg .x12 = target := by simp [hr5, hr4, hr3, hr2, hr1, hx12]
              have hrun5 : stepN 5 s = some s5 := by
                rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
              have hs6r := step_BEQ s5 .x29 .x12 32#13 (by rw [hcd5, hp5]; exact hcode7) (by decide) (fun _ => by rw [hp5]; rfl)
              by_cases heq : xs[lo]'hlo_lt = target
              · have hbt : (s5.getReg .x29 == s5.getReg .x12) = true := by rw [hx29_5, hx12_5, heq]; simp
                rw [hbt] at hs6r; simp only [↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ := mk_step_pc hs6r
                obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hfound s6 lo (by rw [hcd6', hcd5]) (by rw [hp6', hp5]; rfl)
                  (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1]) (by simp [hr6, hr5, hr4, hr3, hx7_2])
                refine ⟨5 + 1 + 2, sf, stepN_trans (stepN_trans hrun5 (by rw [stepN_one]; exact hs6)) hrf, hpf,
                  by rw [hcf, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨lo, hlo_lt, hx10f, heq⟩⟩
              · have hbf : (s5.getReg .x29 == s5.getReg .x12) = false := by rw [hx29_5, hx12_5]; simp [heq]
                rw [hbf] at hs6r; simp only [Bool.false_eq_true, ↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ := mk_step_pc hs6r
                have hp6 : s6.pc = CODE_BASE + 32#64 := by rw [hp6', hp5]; rfl
                have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
                have hs7r := step_BLTU s6 .x29 .x12 12#13 (by rw [hcd6, hp6]; exact hcode8) (by decide) (fun _ => by rw [hp6]; rfl)
                have hno_any : ∀ j (hj : j < xs.length), xs[j]'hj ≠ target := by
                  intro j hj hj_eq
                  by_cases hjl : j < lo
                  · have := hleft j hj hjl; rw [hj_eq] at this; omega
                  · by_cases hjg : hi ≤ j
                    · have := hright j hj hjg; rw [hj_eq] at this; omega
                    · have : j = lo := by omega
                      subst this; exact heq hj_eq
                cases hlt_t : BitVec.ult (xs[lo]'hlo_lt) target with
                | true =>
                  rw [hr6, hr6, hx29_5, hx12_5, hlt_t] at hs7r; simp only [↓reduceIte] at hs7r
                  obtain ⟨s7, hs7, hp7', hcd7', _, hco7, hr7⟩ := mk_step_pc hs7r
                  have hp7 : s7.pc = CODE_BASE + 44#64 := by rw [hp7', hp6]; rfl
                  have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
                  obtain ⟨s8, hs8, hp8', hcd8', _, hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x5 .x7 1#12 (by rw [hcd7, hp7]; exact hcode11))
                  have hp8 : s8.pc = CODE_BASE + 48#64 := by rw [hp8', hp7]; rfl
                  have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
                  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 hi := by
                    rw [hr8]; simp only [↓reduceIte]; simp only [hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hx7_2]
                    have heq1 : lo + 1 = hi := by omega
                    rw [← heq1]; exact bv64_add_one_lt lo (by unfold MAX_ARRAY_LEN at hmax; omega)
                  have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 hi := by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6]
                  have hs9r := step_BLTU s8 .x5 .x6 (BitVec.ofNat 13 (8192 - 40)) (by rw [hcd8, hp8]; exact hcode12) (by decide) (fun _ => by rw [hp8]; rfl)
                  rw [hx5_8, hx6_8, bv64_ult_ofNat hi hi (by omega) (by omega)] at hs9r; simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hs9r
                  obtain ⟨s9, hs9, hp9', hcd9', _, hco9, hr9⟩ := mk_step_pc hs9r
                  obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hnotfound s9 (by rw [hcd9', hcd8]) (by rw [hp9', hp8]; rfl)
                    (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1]) (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                  refine ⟨5 + 4 + 2, sf, stepN_trans (stepN_trans hrun5 (by rw [stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero])) hrf,
                    hpf, by rw [hcf, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨hx10f, hno_any⟩⟩
                | false =>
                  rw [hr6, hr6, hx29_5, hx12_5, hlt_t] at hs7r; simp only [Bool.false_eq_true, ↓reduceIte] at hs7r
                  obtain ⟨s7, hs7, hp7', hcd7', _, hco7, hr7⟩ := mk_step_pc hs7r
                  have hp7 : s7.pc = CODE_BASE + 36#64 := by rw [hp7', hp6]; rfl
                  have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
                  obtain ⟨s8, hs8, hp8', hcd8', _, hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x6 .x7 0#12 (by rw [hcd7, hp7]; exact hcode9))
                  have hp8 : s8.pc = CODE_BASE + 40#64 := by rw [hp8', hp7]; rfl
                  have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
                  have hs9r := step_JAL s8 .x0 8#21 (by rw [hcd8, hp8]; exact hcode10) (by decide) (by rw [hp8]; rfl)
                  simp only [MachineState.setReg_x0] at hs9r
                  obtain ⟨s9, hs9, hp9', hcd9', _, hco9, hr9⟩ := mk_step_pc hs9r
                  have hp9 : s9.pc = CODE_BASE + 48#64 := by rw [hp9', hp8]; rfl
                  have hcd9 : s9.code = loadWords CODE_BASE candidateWords := by rw [hcd9', hcd8]
                  have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 lo := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5]
                  have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 lo := by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hx7_2, add_zero_imm]
                  have hs10r := step_BLTU s9 .x5 .x6 (BitVec.ofNat 13 (8192 - 40)) (by rw [hcd9, hp9]; exact hcode12) (by decide) (fun _ => by rw [hp9]; rfl)
                  rw [hx5_9, hx6_9, bv64_ult_ofNat lo lo (by omega) (by omega)] at hs10r; simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at hs10r
                  obtain ⟨s10, hs10, hp10', hcd10', _, hco10, hr10⟩ := mk_step_pc hs10r
                  obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hnotfound s10 (by rw [hcd10', hcd9]) (by rw [hp10', hp9]; rfl)
                    (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1]) (by simp [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11])
                  refine ⟨5 + 5 + 2, sf, stepN_trans (stepN_trans hrun5 (by rw [stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])) hrf,
                    hpf, by rw [hcf, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                    Or.inr ⟨hx10f, hno_any⟩⟩
            | succ f' ih =>
              intro s lo hi hlt hhi hlog hsc hsm hpc hx1 hx10 hx11 hx12 hx5 hx6 hleft hright
              let mid := (lo + hi) / 2
              have hmid_ge : lo ≤ mid := by omega
              have hmid_lt : mid < hi := by omega
              have hmid_xs : mid < xs.length := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide) (step_ADD s .x7 .x5 .x6 (by rw [hsc, hpc]; exact hcode2))
              have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_SRLI s1 .x7 .x7 1#6 (by rw [hcd1, hp1]; exact hcode3))
              have hp2 : s2.pc = CODE_BASE + 16#64 := by rw [hp2', hp1]; rfl
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              have hx7_2 : s2.getReg .x7 = BitVec.ofNat 64 mid := by
                rw [hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [↓reduceIte, hx5, hx6]
                have hsh : (1#6 : BitVec 6).toNat = 1 := rfl
                rw [hsh]; exact bv64_mid_calc lo hi (by unfold MAX_ARRAY_LEN at hmax; omega)
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI s2 .x28 .x7 3#6 (by rw [hcd2, hp2]; exact hcode4))
              have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2]; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADD s3 .x28 .x10 .x28 (by rw [hcd3, hp3]; exact hcode5))
              have hp4 : s4.pc = CODE_BASE + 24#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
              have hx28_4 : s4.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * mid) := by
                rw [hr4]; simp only [↓reduceIte]; simp only [hr3, reduceCtorEq, ↓reduceIte, hx7_2]
                simp only [hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]
                exact congrArg (IN_BASE + ·) (sll3_mul8 mid (by omega))
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide)
                (step_LD s4 .x29 .x28 0#12 (by rw [hcd4, hp4]; exact hcode6) (by rw [hx28_4, add_zero_imm]; exact inBase_valid_dword mid (by omega)))
              have hp5 : s5.pc = CODE_BASE + 28#64 := by rw [hp5', hp4]; rfl
              have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
              have hm5 : s5.mem = initMemWords IN_BASE xs := by rw [hm5', hm4', hm3', hm2', hm1', hsm]
              have hx29_5 : s5.getReg .x29 = xs[mid]'hmid_xs := by
                rw [hr5]; simp only [↓reduceIte, hm4', hm3', hm2', hm1', hsm, hx28_4, add_zero_imm]
                exact readDword_initPureMem xs mid hmid_xs hmax
              have hx12_5 : s5.getReg .x12 = target := by simp [hr5, hr4, hr3, hr2, hr1, hx12]
              have hrun5 : stepN 5 s = some s5 := by
                rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
              have hs6r := step_BEQ s5 .x29 .x12 32#13 (by rw [hcd5, hp5]; exact hcode7) (by decide) (fun _ => by rw [hp5]; rfl)
              by_cases heq : xs[mid]'hmid_xs = target
              · have hbt : (s5.getReg .x29 == s5.getReg .x12) = true := by rw [hx29_5, hx12_5, heq]; simp
                rw [hbt] at hs6r; simp only [↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ := mk_step_pc hs6r
                obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hfound s6 mid (by rw [hcd6', hcd5]) (by rw [hp6', hp5]; rfl)
                  (by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx1]) (by simp [hr6, hr5, hr4, hr3, hx7_2])
                refine ⟨5 + 1 + 2, sf, stepN_trans (stepN_trans hrun5 (by rw [stepN_one]; exact hs6)) hrf, hpf,
                  by rw [hcf, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                  Or.inl ⟨mid, hmid_xs, hx10f, heq⟩⟩
              · have hbf : (s5.getReg .x29 == s5.getReg .x12) = false := by rw [hx29_5, hx12_5]; simp [heq]
                rw [hbf] at hs6r; simp only [Bool.false_eq_true, ↓reduceIte] at hs6r
                obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_pc hs6r
                have hp6 : s6.pc = CODE_BASE + 32#64 := by rw [hp6', hp5]; rfl
                have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
                have hs7r := step_BLTU s6 .x29 .x12 12#13 (by rw [hcd6, hp6]; exact hcode8) (by decide) (fun _ => by rw [hp6]; rfl)
                -- Join both branches (`go_left` / `go_right`) at pc+48 (check) with new interval `[lo1, hi1)`!
                have hjoin : ∃ (stj : Nat) (sj : MachineState) (lo1 hi1 : Nat),
                    stepN stj s = some sj ∧ sj.pc = CODE_BASE + 48#64 ∧
                    sj.code = loadWords CODE_BASE candidateWords ∧ sj.mem = initMemWords IN_BASE xs ∧
                    sj.getReg .x1 = HALT_ADDR ∧ sj.getReg .x10 = IN_BASE ∧
                    sj.getReg .x11 = BitVec.ofNat 64 xs.length ∧ sj.getReg .x12 = target ∧
                    lo1 ≤ hi1 ∧ hi1 ≤ xs.length ∧ hi1 - lo1 ≤ (hi - lo) / 2 ∧
                    sj.getReg .x5 = BitVec.ofNat 64 lo1 ∧ sj.getReg .x6 = BitVec.ofNat 64 hi1 ∧
                    sj.cost.le (s.cost + {{ alu := 5, mem := 1, branch := 3, mulDiv := 0 }}) ∧
                    (∀ j (hj : j < xs.length), j < lo1 → (xs[j]'hj).toNat < target.toNat) ∧
                    (∀ j (hj : j < xs.length), hi1 ≤ j → target.toNat < (xs[j]'hj).toNat) := by
                  cases hlt_t : BitVec.ult (xs[mid]'hmid_xs) target with
                  | true =>
                    rw [hr6, hr6, hx29_5, hx12_5, hlt_t] at hs7r; simp only [↓reduceIte] at hs7r
                    obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc hs7r
                    have hp7 : s7.pc = CODE_BASE + 44#64 := by rw [hp7', hp6]; rfl
                    have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
                    obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x5 .x7 1#12 (by rw [hcd7, hp7]; exact hcode11))
                    have hvm_lt : (xs[mid]'hmid_xs).toNat < target.toNat := by simp only [BitVec.ult, decide_eq_true_eq] at hlt_t; exact hlt_t
                    refine ⟨5 + 3, s8, mid + 1, hi,
                      stepN_trans hrun5 (by rw [stepN_cons 2 s5 s6 hs6, stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]),
                      by rw [hp8', hp7]; rfl, by rw [hcd8', hcd7], by rw [hm8', hm7', hm6', hm5],
                      by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1], by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx10],
                      by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11], by simp [hr8, hr7, hr6, hx12_5],
                      by omega, hhi, by omega, ?_, by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx6],
                      by rw [hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      fun j hj hjm => by have := hsorted j mid hj hmid_xs (by omega); omega, hright⟩
                    rw [hr8]; simp only [↓reduceIte]; simp only [hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hx7_2]
                    exact bv64_add_one_lt mid (by unfold MAX_ARRAY_LEN at hmax; omega)
                  | false =>
                    rw [hr6, hr6, hx29_5, hx12_5, hlt_t] at hs7r; simp only [Bool.false_eq_true, ↓reduceIte] at hs7r
                    obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc hs7r
                    have hp7 : s7.pc = CODE_BASE + 36#64 := by rw [hp7', hp6]; rfl
                    have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
                    obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_reg (by decide) (step_ADDI s7 .x6 .x7 0#12 (by rw [hcd7, hp7]; exact hcode9))
                    have hp8 : s8.pc = CODE_BASE + 40#64 := by rw [hp8', hp7]; rfl
                    have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
                    have hs9r := step_JAL s8 .x0 8#21 (by rw [hcd8, hp8]; exact hcode10) (by decide) (by rw [hp8]; rfl)
                    simp only [MachineState.setReg_x0] at hs9r
                    obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ := mk_step_pc hs9r
                    have hvm_gt : target.toNat < (xs[mid]'hmid_xs).toNat := by
                      have hge : target.toNat ≤ (xs[mid]'hmid_xs).toNat := by simp only [BitVec.ult, decide_eq_false_iff_not] at hlt_t; omega
                      have hne : (xs[mid]'hmid_xs).toNat ≠ target.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
                      omega
                    refine ⟨5 + 4, s9, lo, mid,
                      stepN_trans hrun5 (by rw [stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]),
                      by rw [hp9', hp8]; rfl, by rw [hcd9', hcd8], by rw [hm9', hm8', hm7', hm6', hm5],
                      by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1], by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx10],
                      by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx11], by simp [hr9, hr8, hr7, hr6, hx12_5],
                      by omega, by omega, by omega,
                      by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx5],
                      by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hx7_2, add_zero_imm],
                      by rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega,
                      hleft, fun j hj hjm => by have := hsorted mid j hmid_xs hj hjm; omega⟩
                obtain ⟨stj, sj, lo1, hi1, hrj, hpj, hcdj, hmj, hx1j, hx10j, hx11j, hx12j, hle1, hhi1, hhalf, hx5j, hx6j, hcoj, hl1, hr1'⟩ := hjoin
                have hsbr_r := step_BLTU sj .x5 .x6 (BitVec.ofNat 13 (8192 - 40)) (by rw [hcdj, hpj]; exact hcode12) (by decide) (fun _ => by rw [hpj]; rfl)
                obtain ⟨sb, hsb, hpb', hcdb', hmb', hcob, hrb⟩ := mk_step_pc hsbr_r
                have hult_j : BitVec.ult (sj.getReg .x5) (sj.getReg .x6) = decide (lo1 < hi1) := by
                  rw [hx5j, hx6j]; exact bv64_ult_ofNat lo1 hi1 (by omega) (by omega)
                by_cases hcont : lo1 < hi1
                · have hge2 : 2 ≤ hi - lo := by omega
                  have hlog_div : Nat.log2 (hi - lo) = Nat.log2 ((hi - lo) / 2) + 1 := nat_log2_div2 (hi - lo) hge2
                  have hlog1 : Nat.log2 (hi1 - lo1) ≤ f' := by
                    have hm := nat_log2_mono hhalf; omega
                  obtain ⟨str, sf, hrr, hpf, hcf, hrf⟩ :=
                    ih sb lo1 hi1 hcont hhi1 hlog1 (by rw [hcdb', hcdj]) (by rw [hmb', hmj])
                      (by rw [hpb', hult_j, decide_eq_true hcont]; simp only [↓reduceIte, hpj]; rfl)
                      (by rw [hrb, hx1j]) (by rw [hrb, hx10j]) (by rw [hrb, hx11j]) (by rw [hrb, hx12j])
                      (by rw [hrb, hx5j]) (by rw [hrb, hx6j]) hl1 hr1'
                  refine ⟨(stj + 1) + str, sf, stepN_trans (stepN_trans hrj (by rw [stepN_one]; exact hsb)) hrr, hpf, ?_, hrf⟩
                  rw [hcob] at hcf; obtain ⟨ha1, hm1, hb1, hd1⟩ := hcoj; obtain ⟨ha2, hm2, hb2, hd2⟩ := hcf
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
                · obtain ⟨sf, hrf, hpf, hx10f, hcf⟩ := hnotfound sb (by rw [hcdb', hcdj])
                    (by rw [hpb', hult_j, decide_eq_false hcont]; simp only [Bool.false_eq_true, ↓reduceIte, hpj]; rfl)
                    (by rw [hrb, hx1j]) (by rw [hrb, hx11j])
                  refine ⟨(stj + 1) + 2, sf, stepN_trans (stepN_trans hrj (by rw [stepN_one]; exact hsb)) hrf, hpf, ?_,
                    Or.inr ⟨hx10f, fun j hj hj_eq => by
                      by_cases hjl : j < lo1
                      · have := hl1 j hj hjl; rw [hj_eq] at this; omega
                      · have := hr1' j hj (by omega); rw [hj_eq] at this; omega⟩⟩
                  rw [hcf, hcob]; obtain ⟨ha, hm, hb, hd⟩ := hcoj
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          let s0 := initPureState candidateWords {{ arrays := [xs], scalars := [target] }}
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
          have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_ADDI p1 .x6 .x11 0#12 (by rw [hcd1, hp1]; exact hcode1))
          have hrun_pro : stepN 2 s0 = some p2 := by rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero]
          have hp2_c : p2.cost = {{ alu := 2, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco2, hco1]; rfl
          obtain ⟨stl, sf, hrl, hpf, hcf, hres⟩ :=
            hloop (Nat.log2 xs.length) p2 0 xs.length (by omega) (Nat.le_refl _) (by simp)
              (by rw [hcd2', hcd1]) (by rw [hm2', hm1']; simp [s0]) (by rw [hp2', hp1]; rfl)
              (by simp [hr2, hr1, s0]) (by simp [hr2, hr1, s0]) (by simp [hr2, hr1, s0, pureMetaArgs])
              (by simp [hr2, hr1, s0, pureMetaArgs]) (by simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
              (by rw [hr2]; simp only [↓reduceIte]; simp [hr1, s0, pureMetaArgs, add_zero_imm])
              (fun _ _ h => by omega) (fun _ hj h => by omega)
          refine ⟨2 + stl, sf, stepN_trans hrun_pro hrl, hpf, ?_, rfl, ?_⟩
          · rw [hp2_c] at hcf; obtain ⟨ha, hm, hb, hd⟩ := hcf
            have hnl : natLog2 xs.length = Nat.log2 xs.length := by
              unfold natLog2; have hne : (xs.length == 0) = false := beq_false_of_ne (by omega); simp [hne]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, hnl,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hres with ⟨idx, hidx, hx10, hmatch⟩ | ⟨hx10, hnone⟩
            · have hto : (sf.getReg .x10).toNat = idx := by rw [hx10]; exact bv64_toNat_ofNat_lt idx (by omega)
              rcases hp with rfl | rfl | rfl
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
                unfold BitVec.ule; rw [hto, bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true (by omega)
              · intro _
                simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
                rw [hto, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hmatch]; simp
              · intro heq
                simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at heq
                have h := congrArg BitVec.toNat (eq_of_beq heq); rw [hto, bv64_toNat_ofNat_lt xs.length hmax] at h; omega
            · have hto : (sf.getReg .x10).toNat = xs.length := by rw [hx10]; exact bv64_toNat_ofNat_lt xs.length hmax
              rcases hp with rfl | rfl | rfl
              · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
                unfold BitVec.ule; rw [hto, bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true (Nat.le_refl _)
              · intro hlt
                simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at hlt
                unfold BitVec.ult at hlt; rw [hto, bv64_toNat_ofNat_lt xs.length hmax] at hlt; simp at hlt
              · intro _ j _ hjlt
                simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hjlt
                rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
                simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]
                rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
                simp [bne_iff_ne, hnone j hjlt]

theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, ceilDiv_one]
  generalize natLog2 n = L
  omega
{pure_nonvacuous_1arr(spec, True, "le_len")}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 9: dot_product (v2 multi-array RV64IM with MUL!)
# ---------------------------------------------------------------------------

def compile_dot_product(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    words = [
        ADDI(5, 0, 0),      # 0  (pc+0):  acc = 0
        SLLI(6, 11, 3),     # 1  (pc+4):  byte_len = n * 8
        ADD(7, 10, 6),      # 2  (pc+8):  ptr_b = IN_BASE + 8 * n
        ADDI(28, 7, 0),     # 3  (pc+12): end_a = IN_BASE + 8 * n
        LD(29, 10, 0),      # 4  (pc+16): va = *ptr_a
        LD(30, 7, 0),       # 5  (pc+20): vb = *ptr_b
        MUL(29, 29, 30),    # 6  (pc+24): prod = va * vb
        ADD(5, 5, 29),      # 7  (pc+28): acc += prod
        ADDI(10, 10, 8),    # 8  (pc+32): ptr_a += 8
        ADDI(7, 7, 8),      # 9  (pc+36): ptr_b += 8
        BLTU(10, 28, -24),  # 10 (pc+40): if ptr_a < end_a goto loop (pc+16, w4)
        ADDI(10, 5, 0),     # 11 (pc+44): a0 = acc
        JALR(0, 1, 0),      # 12 (pc+48): ret
    ]
    cost = CostBound.linear(3, 5, 2, 0, 1, 1, 1, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}
theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed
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
          have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
          have hb1 := hbounds 1 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_succ, List.getElem_cons_zero] at hb1
          have h1len : 1 ≤ a.length := by omega
          have hsum_ab : a.length + b.length ≤ MAX_ARRAY_LEN := by simp [ha] at hsumLen; omega
          have hmax_a : a.length ≤ MAX_ARRAY_LEN := by omega
          have hinp : inp = {{ arrays := [a, b], scalars := [] }} := by cases inp; simp_all
          rw [hinp]
          have hreq0 := hreqs _ (List.mem_cons_self ..)
          rw [hinp] at hreq0
          simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero, List.getD_cons_succ] at hreq0
          have hab_len : a.length = b.length := by
            have h := congrArg BitVec.toNat (eq_of_beq hreq0)
            rw [bv64_toNat_ofNat_lt a.length hmax_a, bv64_toNat_ofNat_lt b.length (by omega)] at h; exact h
          have hcode0  := fetch_at 0  _ (.ADDI .x5  .x0  0#12) rfl rfl (by decide)
          have hcode1  := fetch_at 1  _ (.SLLI .x6  .x11 3#6)  rfl rfl (by decide)
          have hcode2  := fetch_at 2  _ (.ADD  .x7  .x10 .x6)  rfl rfl (by decide)
          have hcode3  := fetch_at 3  _ (.ADDI .x28 .x7  0#12) rfl rfl (by decide)
          have hcode4  := fetch_at 4  _ (.LD   .x29 .x10 0#12) rfl rfl (by decide)
          have hcode5  := fetch_at 5  _ (.LD   .x30 .x7  0#12) rfl rfl (by decide)
          have hcode6  := fetch_at 6  _ (.MUL  .x29 .x29 .x30) rfl rfl (by decide)
          have hcode7  := fetch_at 7  _ (.ADD  .x5  .x5  .x29) rfl rfl (by decide)
          have hcode8  := fetch_at 8  _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
          have hcode9  := fetch_at 9  _ (.ADDI .x7  .x7  8#12) rfl rfl (by decide)
          have hcode10 := fetch_at 10 _ (.BLTU .x10 .x28 (BitVec.ofNat 13 (8192 - 24))) rfl rfl (by decide)
          have hcode11 := fetch_at 11 _ (.ADDI .x10 .x5  0#12) rfl rfl (by decide)
          have hcode12 := fetch_at 12 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
          let f : Word → Word := fun v => a.getD v.toNat 0#64 * b.getD v.toNat 0#64
          have hloop : ∀ (rem : Nat) (s : MachineState) (k : Nat) (acc : Word)
              (_hsum : k + rem = a.length) (_h1r : 1 ≤ rem),
              s.code = loadWords CODE_BASE candidateWords → s.mem = initMemWords IN_BASE (a ++ b) →
              s.pc = CODE_BASE + 16#64 → s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) →
              s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) →
              s.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * a.length) → s.getReg .x5 = acc →
              ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 44#64 ∧
                s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
                s'.getReg .x5 = sumRangeAux rem k acc f ∧
                s'.cost.le (s.cost + {{ alu := 3 * rem, mem := 2 * rem, branch := rem, mulDiv := rem }}) := by
            intro rem; induction rem with
            | zero => intro _ _ _ _ h1r; omega
            | succ rem' ih =>
              intro s k acc hsum _ hsc hsm hpc hx1 hx10 hx7 hx28 hx5
              have hk_lt : k < a.length := by omega
              have hbk_lt : k < b.length := by omega
              have hab_lt : a.length + k < (a ++ b).length := by simp; omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
                (step_LD s .x29 .x10 0#12 (by rw [hsc, hpc]; exact hcode4) (by rw [hx10, add_zero_imm]; exact inBase_valid_dword k (by omega)))
              have hp1 : s1.pc = CODE_BASE + 20#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              have hx29_1 : s1.getReg .x29 = a[k]'hk_lt := by
                rw [hr1]; simp only [↓reduceIte, hsm, hx10, add_zero_imm]
                rw [readDword_initPureMem (a ++ b) k (by simp; omega) (by simp; exact hsum_ab), List.getElem_append_left hk_lt]
              have hx7_1 : s1.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by simp [hr1, hx7]
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
                (step_LD s1 .x30 .x7 0#12 (by rw [hcd1, hp1]; exact hcode5) (by rw [hx7_1, add_zero_imm]; exact inBase_valid_dword (a.length + k) (by omega)))
              have hp2 : s2.pc = CODE_BASE + 24#64 := by rw [hp2', hp1]; rfl
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              have hx30_2 : s2.getReg .x30 = b[k]'hbk_lt := by
                rw [hr2]; simp only [↓reduceIte, hm1', hsm, hx7_1, add_zero_imm]
                rw [readDword_initPureMem (a ++ b) (a.length + k) hab_lt (by simp; exact hsum_ab),
                    List.getElem_append_right (Nat.le_add_right _ _)]
                simp
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
                (step_MUL s2 .x29 .x29 .x30 (by rw [hcd2, hp2]; exact hcode6))
              have hp3 : s3.pc = CODE_BASE + 28#64 := by rw [hp3', hp2]; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              have hx29_3 : s3.getReg .x29 = f (BitVec.ofNat 64 k) := by
                rw [hr3]; simp only [↓reduceIte, hx30_2]
                have hx29_2 : s2.getReg .x29 = a[k]'hk_lt := by simp [hr2, hx29_1]
                rw [hx29_2]; simp only [f, bv64_toNat_ofNat_lt k (by omega), List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem hbk_lt, Option.getD_some]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
                (step_ADD s3 .x5 .x5 .x29 (by rw [hcd3, hp3]; exact hcode7))
              have hp4 : s4.pc = CODE_BASE + 32#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
              have hx5_4 : s4.getReg .x5 = acc + f (BitVec.ofNat 64 k) := by
                rw [hr4]; simp only [↓reduceIte, hx29_3]; simp [hr3, hr2, hr1, hx5]
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide)
                (step_ADDI s4 .x10 .x10 8#12 (by rw [hcd4, hp4]; exact hcode8))
              have hp5 : s5.pc = CODE_BASE + 36#64 := by rw [hp5', hp4]; rfl
              have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
              have hx10_5 : s5.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
                rw [hr5]; simp only [↓reduceIte]; simp only [hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, hx10]; exact ptr_add8 k (by omega)
              obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_reg (by decide)
                (step_ADDI s5 .x7 .x7 8#12 (by rw [hcd5, hp5]; exact hcode9))
              have hp6 : s6.pc = CODE_BASE + 40#64 := by rw [hp6', hp5]; rfl
              have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
              have hx7_6 : s6.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + (k + 1))) := by
                rw [hr6]; simp only [↓reduceIte]; simp only [hr5, hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, hx7]
                have hadd := ptr_add8 (a.length + k) (by omega)
                simpa [Nat.add_assoc] using hadd
              have hx10_6 : s6.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by simp [hr6, hx10_5]
              have hx28_6 : s6.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * a.length) := by simp [hr6, hr5, hr4, hr3, hr2, hr1, hx28]
              obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc
                (step_BLTU s6 .x10 .x28 (BitVec.ofNat 13 (8192 - 24)) (by rw [hcd6, hp6]; exact hcode10)
                  (by decide) (fun _ => by rw [hp6]; rfl))
              have hult : BitVec.ult (s6.getReg .x10) (s6.getReg .x28) = decide (k + 1 < a.length) := by
                rw [hx10_6, hx28_6]; exact ptr_ult_iff (k + 1) a.length (by omega) hmax_a
              have hrun7 : stepN 7 s = some s7 := by
                rw [stepN_cons 6 s s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3, stepN_cons 3 s3 s4 hs4,
                    stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]
              cases rem' with
              | zero =>
                have hnl : ¬ (k + 1 < a.length) := by omega
                refine ⟨7, s7, hrun7,
                  by rw [hp7', hult, decide_eq_false hnl]; simp only [Bool.false_eq_true, ↓reduceIte, hp6]; rfl,
                  by rw [hcd7', hcd6], by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                  by simp [hr7, hr6, hr5, hx5_4, sumRangeAux],
                  by rw [hco7, hco6, hco5, hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
              | succ rem'' =>
                have hlt : k + 1 < a.length := by omega
                obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hcoe⟩ :=
                  ih s7 (k + 1) (acc + f (BitVec.ofNat 64 k)) (by omega) (by omega)
                    (by rw [hcd7', hcd6]) (by rw [hm7', hm6', hm5', hm4', hm3', hm2', hm1', hsm])
                    (by rw [hp7', hult, decide_eq_true hlt]; simp only [↓reduceIte, hp6]; rfl)
                    (by simp [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1]) (by rw [hr7, hx10_6]) (by rw [hr7, hx7_6])
                    (by rw [hr7, hx28_6]) (by simp [hr7, hr6, hr5, hx5_4])
                refine ⟨7 + str, se, stepN_trans hrun7 hrr, hpe, hce, hx1e, hx5e, ?_⟩
                rw [hco7, hco6, hco5, hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          let s0 := initPureState candidateWords {{ arrays := [a, b], scalars := [] }}
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
            (step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
          have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide)
            (step_SLLI p1 .x6 .x11 3#6 (by rw [hcd1, hp1]; exact hcode1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide)
            (step_ADD p2 .x7 .x10 .x6 (by rw [hcd2, hp2]; exact hcode2))
          have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
          have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
          have hp3_x7 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * a.length) := by
            rw [hr3]; simp only [↓reduceIte]; simp only [hr2, hr1, reduceCtorEq, ↓reduceIte]
            have hx11 : s0.getReg .x11 = BitVec.ofNat 64 a.length := by simp [s0, pureMetaArgs]
            have hx10 : s0.getReg .x10 = IN_BASE := rfl
            rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 a.length hmax_a)
          obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide)
            (step_ADDI p3 .x28 .x7 0#12 (by rw [hcd3, hp3]; exact hcode3))
          have hrun_pro : stepN 4 s0 = some p4 := by
            rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1s, stepN_cons 1 p2 p3 hp2s, stepN_cons 0 p3 p4 hp3s, stepN_zero]
          have hp4_c : p4.cost = {{ alu := 4, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hco4, hco3, hco2, hco1]; rfl
          obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hcod⟩ :=
            hloop a.length p4 0 0#64 (by omega) h1len (by rw [hcd4', hcd3]) (by rw [hm4', hm3', hm2', hm1']; simp [s0])
              (by rw [hp4', hp3]; rfl) (by simp [hr4, hr3, hr2, hr1, s0]) (by simp [hr4, hr3, hr2, hr1, s0])
              (by simp [hr4, hp3_x7]) (by rw [hr4]; simp only [↓reduceIte, hp3_x7, add_zero_imm])
              (by simp only [hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]; rfl)
          obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r⟩ := mk_step_reg (by decide)
            (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hcode11))
          have he1_pc : e1.pc = CODE_BASE + 48#64 := by rw [he1_pc', hpd]; rfl
          have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [he1_r]; simp [hx1d]
          have he2r := step_JALR e1 .x0 .x1 0#12 (by rw [he1_cd', hcd, he1_pc]; exact hcode12) (by rw [he1_x1]; rfl)
          simp only [MachineState.setReg_x0] at he2r
          obtain ⟨sf, he2, he2_pc', _, _, he2_c, he2_r⟩ := mk_step_pc he2r
          refine ⟨(4 + stl) + 2, sf, stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 sf he2, stepN_zero]),
            by rw [he2_pc', he1_x1]; rfl, ?_, rfl, ?_⟩
          · rw [he2_c, he1_c]; rw [hp4_c] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [pureInputSize, List.foldl_cons, List.foldl_nil, hab_len, Nat.max_self,
              CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
              CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            have hx10 : sf.getReg .x10 = sumRangeAux a.length 0 0#64 f := by
              simp only [he2_r, he1_r, ↓reduceIte, hx5d, add_zero_imm]
            simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, evalArith,
              EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero, List.getD_cons_succ, hx10,
              bv64_toNat_ofNat_lt a.length hmax_a]
            change (sumRangeAux a.length 0 0#64 f == sumRangeAux (a.length - 0) 0 0#64 f) = true
            simp
{pure_linear_budget(spec)}
theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} := by
  apply Wrela.Semantics.pureSpecNonVacuous_of_witness _
    {{ arrays := [List.replicate {spec.min_len} 0#64, List.replicate {spec.min_len} 0#64], scalars := [] }}
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi _
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_replicate, MAX_ARRAY_LEN]; omega)
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      simp [evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
  · intro inp _
    let rhs := match ({spec.lowered_lean}) with
      | .pure d => match d.ensures with
        | (.cmp .eq _ r) :: _ => evalExpr (EvalEnv.ofPure inp []) r
        | _ => 0#64
      | _ => 0#64
    refine ⟨[rhs + 1#64], rfl, fun hens => ?_⟩
    have h1 := hens.2 _ (List.mem_cons_self ..)
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero] at h1
    have heq : rhs + 1#64 = rhs := eq_of_beq h1
    have h1n := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add] at h1n
    have hv1 : (1#64 : Word).toNat = 1 := rfl
    rw [hv1] at h1n
    have hlt := rhs.isLt
    omega
"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Machine helpers (v2 ABI: x12 = effect_count, machineDomain, NonVacuous)
# ---------------------------------------------------------------------------

def machine_inner_def(spec: ParsedSpec) -> str:
    s = spec.lowered_lean.strip()
    assert s.startswith("(Wrela.Semantics.WrelaSpec.machine ") and s.endswith(")")
    return s[len("(Wrela.Semantics.WrelaSpec.machine "):-1].strip()


def machine_budget_thm(spec: ParsedSpec) -> str:
    return f"""
theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget {spec.lowered_lean} candidateCostBound := by
  change WithinBudget (.machine specD) candidateCostBound
  refine ⟨by decide, by decide, ?_⟩
  simp only [specD, CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, machineStateLen, candidateCostBound, ceilDiv]
  decide
"""


# ---------------------------------------------------------------------------
# Family 10: seats (v2 stateful machine, 59 words, x12 = 0)
# ---------------------------------------------------------------------------

def _seats_nonvacuous_lean(lowered_lean: str, cap: int) -> str:
    """Emit a fast zero-sorry proof of hardened `Wrela.Constitution.NonVacuous`
    (`machineSpecNonVacuousInit` with `ReachableFromInit`) for `seats` (`cap ∈ [1..64]`)."""
    return f"""
private def seatsLowMask : Nat → Word
  | 0     => 0#64
  | k + 1 => seatsLowMask k ||| (1#64 <<< k)

private theorem bit1_getLsbD_pos (n : Nat) (hn : 1 ≤ n) :
    (1#64 : Word).getLsbD n = false := by
  have hpow : 2 ≤ 2 ^ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : (1 % 2 ^ 64) / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
  rw [h1]; rfl

private theorem seatsLowMask_getLsbD (k j : Nat) (hj : j < 64) :
    (seatsLowMask k).getLsbD j = decide (j < k) := by
  induction k with
  | zero => simp [seatsLowMask]
  | succ k ih =>
    simp only [seatsLowMask, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
    by_cases hlt : j < k
    · have h1 : j < k + 1 := by omega
      simp [hlt, h1]
    · by_cases heq : j = k
      · subst heq; simp
      · have hnot : ¬ (j < k + 1) := by omega
        by_cases hge : k ≤ j
        · have hpos : 1 ≤ j - k := by omega
          simp [hlt, hnot, hge, bit1_getLsbD_pos (j - k) hpos]
        · omega

private theorem seats_reserve_step (k : Nat) (hk : k < {cap}) :
    machineAcceptStepRel specD [seatsLowMask k] 0#64 (0#64, 0#64, 0#64)
      [seatsLowMask (k + 1)] (BitVec.ofNat 64 k) [] := by
  refine ⟨seats_domain_one _, Nat.zero_le _, ?_⟩
  simp only [specD, denoteMachineValid, lookupHandler, List.find?_cons, beq_self_eq_true, denoteHandlerStep]
  left
  refine ⟨(fun _ hp => by cases hp), Nat.zero_le _, BitVec.ofNat 64 k,
    ⟨⟨?_, ?_, ?_⟩, ?_⟩, (fun _ hp => by cases hp), trivial, ?_, rfl, rfl⟩
  · simp [evalExpr, EvalEnv.ofMachine]
  · simp only [evalExpr, EvalEnv.ofMachine, BitVec.toNat_ofNat]
    omega
  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar,
      readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_zero,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, show (0 : Nat) < 1 by decide, ↓reduceIte]
    have hk64 : k < 64 := by omega
    have hkm : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    simp only [hkm, seatsLowMask_getLsbD k k hk64]
    simp [hk64]
  · intro j hj hpred
    simp only [BitVec.toNat_ofNat] at hj
    have hkm : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [hkm] at hj
    have hj64 : j < 64 := by omega
    have hjm : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
    have hpb := hpred.2.2
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar,
      readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_zero,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, show (0 : Nat) < 1 by decide, ↓reduceIte] at hpb
    simp only [hjm, seatsLowMask_getLsbD k j hj64, decide_eq_true hj, decide_eq_true hj64] at hpb
    exact hpb rfl
  · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr,
      EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset,
      List.getElem?_cons_zero, List.getD_cons_zero, List.set_cons_zero,
      BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, show (0 : Nat) < 1 by decide, ↓reduceIte]
    have hk64 : k < 64 := by omega
    have hkm : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    simp only [hkm, hk64, ↓reduceIte]
    rfl

private theorem seats_reach_lowMask (k : Nat) (hk : k ≤ {cap}) :
    ReachableFromInit specD [seatsLowMask k] := by
  induction k with
  | zero => exact ReachableFromInit.init (seats_domain_one 0#64)
  | succ k ih => exact ReachableFromInit.step (ih (by omega)) (seats_reserve_step k (by omega))

theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {lowered_lean} := by
  change NonVacuous (.machine specD)
  have hreach0 : ReachableFromInit specD [0#64] := seats_reach_lowMask 0 (by omega)
  have hreach1 : ReachableFromInit specD [1#64] := by
    simpa [seatsLowMask] using seats_reach_lowMask 1 (by omega)
  have hreachFull : ReachableFromInit specD [seatsLowMask {cap}] := seats_reach_lowMask {cap} (Nat.le_refl _)
  let out0 := denoteMachineDetStep specD [0#64] 0#64 0#64 0#64 0#64
  let outR0 := denoteMachineDetStep specD [seatsLowMask {cap}] 0#64 0#64 0#64 0#64
  let out1 := denoteMachineDetStep specD [1#64] 1#64 0#64 0#64 0#64
  let outR1 := denoteMachineDetStep specD [0#64] 1#64 0#64 0#64 0#64
  have hstep0 := denoteMachineDetStep_valid specD [0#64] 0#64 0#64 0#64 0#64
  have hstepR0 := denoteMachineDetStep_valid specD [seatsLowMask {cap}] 0#64 0#64 0#64 0#64
  have hstep1 := denoteMachineDetStep_valid specD [1#64] 1#64 0#64 0#64 0#64
  have hstepR1 := denoteMachineDetStep_valid specD [0#64] 1#64 0#64 0#64 0#64
  refine ⟨?_, seats_domain_one 0#64, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, fun h hh => ?_⟩
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨[0#64], 0#64, 0#64, 0#64, out0, seats_domain_one 0#64, hstep0, rfl⟩,
        fun _ => ⟨[seatsLowMask {cap}], 0#64, 0#64, 0#64, outR0, seats_domain_one _, hstepR0, rfl⟩,
        machineHandler_forbidden_of_accept specD _ [0#64] 0#64 0#64 0#64 out0 (seats_domain_one 0#64) hstep0 rfl⟩
    · exact ⟨⟨[1#64], 0#64, 0#64, 0#64, out1, seats_domain_one 1#64, hstep1, rfl⟩,
        fun _ => ⟨[0#64], 0#64, 0#64, 0#64, outR1, seats_domain_one 0#64, hstepR1, rfl⟩,
        machineHandler_forbidden_of_accept specD _ [1#64] 0#64 0#64 0#64 out1 (seats_domain_one 1#64) hstep1 rfl⟩
  · intro h hh
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨[0#64], 0#64, 0#64, 0#64, out0, hreach0, hstep0, rfl, seats_domain_one _, by decide⟩,
        fun _ => ⟨[seatsLowMask {cap}], 0#64, 0#64, 0#64, outR0, hreachFull, hstepR0, rfl, seats_domain_one _, by decide⟩⟩
    · exact ⟨⟨[1#64], 0#64, 0#64, 0#64, out1, hreach1, hstep1, rfl, seats_domain_one _, by decide⟩,
        fun _ => ⟨[0#64], 0#64, 0#64, 0#64, outR1, hreach0, hstepR1, rfl, seats_domain_one _, by decide⟩⟩
"""


def compile_seats(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    cap = int(spec.task_param)
    assert 1 <= cap <= 64
    words = [
        LD(5, 10, 0),       # 0  (pc+0):   taken = *IN_BASE
        BNE(12, 0, 148),    # 1  (pc+4):   if cmd != 0 goto chk_rel (pc+152, w38)
        # === reserve (cmd == 0) ===
        XORI(6, 5, -1),     # 2  (pc+8):   inv = ~~~taken
        BEQ(6, 0, 204),     # 3  (pc+12):  if inv == 0 goto reject (pc+216, w54)
        ADDI(11, 0, 0),     # 4  (pc+16):  s = 0
        # Stage 32 (words 5..8)
        SLLI(28, 6, 32),    # 5  (pc+20)
        BNE(28, 0, 12),     # 6  (pc+24) -> pc+36 (w9)
        SRLI(6, 6, 32),     # 7  (pc+28)
        ADDI(11, 11, 32),   # 8  (pc+32)
        # Stage 16 (words 9..12)
        SLLI(28, 6, 48),    # 9  (pc+36)
        BNE(28, 0, 12),     # 10 (pc+40) -> pc+52 (w13)
        SRLI(6, 6, 16),     # 11 (pc+44)
        ADDI(11, 11, 16),   # 12 (pc+48)
        # Stage 8 (words 13..16)
        SLLI(28, 6, 56),    # 13 (pc+52)
        BNE(28, 0, 12),     # 14 (pc+56) -> pc+68 (w17)
        SRLI(6, 6, 8),      # 15 (pc+60)
        ADDI(11, 11, 8),    # 16 (pc+64)
        # Stage 4 (words 17..20)
        SLLI(28, 6, 60),    # 17 (pc+68)
        BNE(28, 0, 12),     # 18 (pc+72) -> pc+84 (w21)
        SRLI(6, 6, 4),      # 19 (pc+76)
        ADDI(11, 11, 4),    # 20 (pc+80)
        # Stage 2 (words 21..24)
        SLLI(28, 6, 62),    # 21 (pc+84)
        BNE(28, 0, 12),     # 22 (pc+88) -> pc+100 (w25)
        SRLI(6, 6, 2),      # 23 (pc+92)
        ADDI(11, 11, 2),    # 24 (pc+96)
        # Stage 1 (words 25..28)
        SLLI(28, 6, 63),    # 25 (pc+100)
        BNE(28, 0, 12),     # 26 (pc+104) -> pc+116 (w29)
        SRLI(6, 6, 1),      # 27 (pc+108)
        ADDI(11, 11, 1),    # 28 (pc+112)
        # Check s < cap and commit
        ADDI(7, 0, cap),    # 29 (pc+116)
        BGEU(11, 7, 96),    # 30 (pc+120) -> pc+216 (w54, reject)
        ADDI(28, 0, 1),     # 31 (pc+124)
        SLL(28, 28, 11),    # 32 (pc+128)
        OR(5, 5, 28),       # 33 (pc+132)
        SD(16, 5, 0),       # 34 (pc+136)
        ADDI(10, 0, 0),     # 35 (pc+140)
        ADDI(12, 0, 0),     # 36 (pc+144): effect_count = 0
        JALR(0, 1, 0),      # 37 (pc+148)
        # === chk_rel (cmd == 1) (w38, pc+152) ===
        ADDI(7, 0, 1),      # 38 (pc+152)
        BNE(12, 7, 60),     # 39 (pc+156) -> pc+216 (w54, reject)
        ADDI(7, 0, cap),    # 40 (pc+160)
        BGEU(13, 7, 52),    # 41 (pc+164) -> pc+216 (w54, reject)
        SRL(28, 5, 13),     # 42 (pc+168)
        ANDI(28, 28, 1),    # 43 (pc+172)
        BEQ(28, 0, 40),     # 44 (pc+176) -> pc+216 (w54, reject)
        ADDI(28, 0, 1),     # 45 (pc+180)
        SLL(28, 28, 13),    # 46 (pc+184)
        XORI(28, 28, -1),   # 47 (pc+188)
        AND(5, 5, 28),      # 48 (pc+192)
        SD(16, 5, 0),       # 49 (pc+196)
        ADDI(10, 0, 0),     # 50 (pc+200)
        ADDI(11, 0, 0),     # 51 (pc+204)
        ADDI(12, 0, 0),     # 52 (pc+208): effect_count = 0
        JALR(0, 1, 0),      # 53 (pc+212)
        # === reject (w54, pc+216) ===
        SD(16, 5, 0),       # 54 (pc+216)
        ADDI(10, 0, 1),     # 55 (pc+220)
        ADDI(11, 0, 0),     # 56 (pc+224)
        ADDI(12, 0, 0),     # 57 (pc+228): effect_count = 0
        JALR(0, 1, 0),      # 58 (pc+232)
    ]
    cost = CostBound.linear(0, 26, 0, 2, 0, 10, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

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

private theorem getLsbD_iff_shr_and_one (w : Word) (k : Nat) :
    ((w >>> k) &&& BitVec.signExtend 64 1#12 == 0#64) = !w.getLsbD k := by
  have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
  rw [h1]
  cases hb : w.getLsbD k with
  | false =>
    have hz : (w >>> k) &&& 1#64 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      cases i with
      | zero => simp [hb]
      | succ i' =>
        have hbit1 : (1#64 : Word).getLsbD (i' + 1) = false := by
          rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
        simp [hbit1]
    rw [hz]; rfl
  | true =>
    have hne : (w >>> k) &&& 1#64 ≠ 0#64 := by
      intro hz
      have h0 := congrArg (fun v => v.getLsbD 0) hz
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at h0
      simp [hb] at h0
    simp [beq_false_of_ne hne]

private theorem popcountNatAux_le (w : Word) : ∀ n, popcountNatAux w n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by unfold popcountNatAux; have := popcountNatAux_le w k; split <;> omega

private theorem bv0_toNat : (0#64 : Word).toNat = 0 := rfl

private theorem seats_inv_ok (w : Word) :
    BitVec.ule (BitVec.ofNat 64 (popcountNat w)) 64#64 = true := by
  unfold BitVec.ule popcountNat
  have h := popcountNatAux_le w 64
  have h1 : (BitVec.ofNat 64 (popcountNatAux w 64)).toNat = popcountNatAux w 64 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (64#64 : Word).toNat = 64 := rfl
  rw [h1, h2]; exact decide_eq_true h

private def specD : MachineSpecDef := {machine_inner_def(spec)}

private theorem seats_domain_one (w : Word) :
    machineDomain specD [w] := by
  refine ⟨rfl, by decide, by decide, fun inv hinv => ?_⟩
  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hinv; subst hinv
  simp only [specD, evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero]
  exact seats_inv_ok w

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  change TotalCorrect (.machine specD) candidateWords candidateCostBound
  apply totalCorrectAtFrame_machine_of_noSeed (by decide) (by decide) (by decide) candidateWords_noSeed
  intro st cmd a0 a1 a2 hdom
  rcases hdom with ⟨hlen, _, _, _⟩
  simp only [specD, machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlen
  cases st with
  | nil => simp at hlen
  | cons taken rest =>
    cases rest with
    | cons _ _ => simp at hlen
    | nil =>
      have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
      have hcode1  := fetch_at 1  _ (.BNE  .x12 .x0  148#13) rfl rfl (by decide)
      have hcode2  := fetch_at 2  _ (.XORI .x6  .x5  0xfff#12) rfl rfl (by decide)
      have hcode3  := fetch_at 3  _ (.BEQ  .x6  .x0  204#13) rfl rfl (by decide)
      have hcode4  := fetch_at 4  _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
      have hcode5  := fetch_at 5  _ (.SLLI .x28 .x6  32#6) rfl rfl (by decide)
      have hcode6  := fetch_at 6  _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
      have hcode7  := fetch_at 7  _ (.SRLI .x6  .x6  32#6) rfl rfl (by decide)
      have hcode8  := fetch_at 8  _ (.ADDI .x11 .x11 32#12) rfl rfl (by decide)
      have hcode9  := fetch_at 9  _ (.SLLI .x28 .x6  48#6) rfl rfl (by decide)
      have hcode10 := fetch_at 10 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
      have hcode11 := fetch_at 11 _ (.SRLI .x6  .x6  16#6) rfl rfl (by decide)
      have hcode12 := fetch_at 12 _ (.ADDI .x11 .x11 16#12) rfl rfl (by decide)
      have hcode13 := fetch_at 13 _ (.SLLI .x28 .x6  56#6) rfl rfl (by decide)
      have hcode14 := fetch_at 14 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
      have hcode15 := fetch_at 15 _ (.SRLI .x6  .x6  8#6)  rfl rfl (by decide)
      have hcode16 := fetch_at 16 _ (.ADDI .x11 .x11 8#12) rfl rfl (by decide)
      have hcode17 := fetch_at 17 _ (.SLLI .x28 .x6  60#6) rfl rfl (by decide)
      have hcode18 := fetch_at 18 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
      have hcode19 := fetch_at 19 _ (.SRLI .x6  .x6  4#6)  rfl rfl (by decide)
      have hcode20 := fetch_at 20 _ (.ADDI .x11 .x11 4#12) rfl rfl (by decide)
      have hcode21 := fetch_at 21 _ (.SLLI .x28 .x6  62#6) rfl rfl (by decide)
      have hcode22 := fetch_at 22 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
      have hcode23 := fetch_at 23 _ (.SRLI .x6  .x6  2#6)  rfl rfl (by decide)
      have hcode24 := fetch_at 24 _ (.ADDI .x11 .x11 2#12) rfl rfl (by decide)
      have hcode25 := fetch_at 25 _ (.SLLI .x28 .x6  63#6) rfl rfl (by decide)
      have hcode26 := fetch_at 26 _ (.BNE  .x28 .x0  12#13) rfl rfl (by decide)
      have hcode27 := fetch_at 27 _ (.SRLI .x6  .x6  1#6)  rfl rfl (by decide)
      have hcode28 := fetch_at 28 _ (.ADDI .x11 .x11 1#12) rfl rfl (by decide)
      have hcode29 := fetch_at 29 _ (.ADDI .x7  .x0  {cap}#12) rfl rfl (by decide)
      have hcode30 := fetch_at 30 _ (.BGEU .x11 .x7  96#13) rfl rfl (by decide)
      have hcode31 := fetch_at 31 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
      have hcode32 := fetch_at 32 _ (.SLL  .x28 .x28 .x11) rfl rfl (by decide)
      have hcode33 := fetch_at 33 _ (.OR   .x5  .x5  .x28) rfl rfl (by decide)
      have hcode34 := fetch_at 34 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
      have hcode35 := fetch_at 35 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
      have hcode36 := fetch_at 36 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
      have hcode37 := fetch_at 37 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
      have hcode38 := fetch_at 38 _ (.ADDI .x7  .x0  1#12) rfl rfl (by decide)
      have hcode39 := fetch_at 39 _ (.BNE  .x12 .x7  60#13) rfl rfl (by decide)
      have hcode40 := fetch_at 40 _ (.ADDI .x7  .x0  {cap}#12) rfl rfl (by decide)
      have hcode41 := fetch_at 41 _ (.BGEU .x13 .x7  52#13) rfl rfl (by decide)
      have hcode42 := fetch_at 42 _ (.SRL  .x28 .x5  .x13) rfl rfl (by decide)
      have hcode43 := fetch_at 43 _ (.ANDI .x28 .x28 1#12) rfl rfl (by decide)
      have hcode44 := fetch_at 44 _ (.BEQ  .x28 .x0  40#13) rfl rfl (by decide)
      have hcode45 := fetch_at 45 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
      have hcode46 := fetch_at 46 _ (.SLL  .x28 .x28 .x13) rfl rfl (by decide)
      have hcode47 := fetch_at 47 _ (.XORI .x28 .x28 0xfff#12) rfl rfl (by decide)
      have hcode48 := fetch_at 48 _ (.AND  .x5  .x5  .x28) rfl rfl (by decide)
      have hcode49 := fetch_at 49 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
      have hcode50 := fetch_at 50 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
      have hcode51 := fetch_at 51 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
      have hcode52 := fetch_at 52 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
      have hcode53 := fetch_at 53 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
      have hcode54 := fetch_at 54 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
      have hcode55 := fetch_at 55 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
      have hcode56 := fetch_at 56 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
      have hcode57 := fetch_at 57 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
      have hcode58 := fetch_at 58 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
      have hrej : ∀ (s : MachineState),
          s.code = loadWords CODE_BASE candidateWords →
          s.pc = CODE_BASE + 216#64 →
          s.getReg .x1 = HALT_ADDR → s.getReg .x5 = taken → s.getReg .x16 = OUT_BASE →
          ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
            s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
            readOutWordsAt OUT_BASE s'.mem 1 = [taken] ∧
            s'.cost = s.cost + {{ alu := 3, mem := 1, branch := 1, mulDiv := 0 }} := by
        intro s hsc hpc hx1 hx5 hx16
        obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
          mk_step_mem (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hcode54) (by rw [hx16]; rfl))
        have hr1_pc : r1.pc = CODE_BASE + 220#64 := by rw [hr1_pc', hpc]; rfl
        have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hsc]
        obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r1 .x10 .x0 1#12 (by rw [hr1_code, hr1_pc]; exact hcode55))
        have hr2_pc : r2.pc = CODE_BASE + 224#64 := by rw [hr2_pc', hr1_pc]; rfl
        have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
        obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r2 .x11 .x0 0#12 (by rw [hr2_code, hr2_pc]; exact hcode56))
        have hr3_pc : r3.pc = CODE_BASE + 228#64 := by rw [hr3_pc', hr2_pc]; rfl
        have hr3_code : r3.code = loadWords CODE_BASE candidateWords := by rw [hr3_code', hr2_code]
        obtain ⟨r4, hr4, hr4_pc', hr4_code', hr4_mem', hr4_cost, hr4_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r3 .x12 .x0 0#12 (by rw [hr3_code, hr3_pc]; exact hcode57))
        have hr4_pc : r4.pc = CODE_BASE + 232#64 := by rw [hr4_pc', hr3_pc]; rfl
        have hr4_x1 : r4.getReg .x1 = HALT_ADDR := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hx1]
        have hr5_raw := step_JALR r4 .x0 .x1 0#12 (by rw [hr4_code', hr3_code, hr4_pc]; exact hcode58) (by rw [hr4_x1]; rfl)
        simp only [MachineState.setReg_x0] at hr5_raw
        obtain ⟨r5, hr5, hr5_pc', _, hr5_mem', hr5_cost, hr5_reg⟩ := mk_step_pc hr5_raw
        refine ⟨r5, by rw [stepN_cons 4 s r1 hr1, stepN_cons 3 r1 r2 hr2, stepN_cons 2 r2 r3 hr3, stepN_cons 1 r3 r4 hr4, stepN_cons 0 r4 r5 hr5, stepN_zero],
          by rw [hr5_pc', hr4_x1]; rfl,
          by simp only [hr5_reg, hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [hr5_reg, hr4_reg, hr3_reg, reduceCtorEq, ↓reduceIte]; rfl,
          by simp only [hr5_reg, hr4_reg, ↓reduceIte]; rfl, ?_, ?_⟩
        · change readOutWords r5.mem 1 = [taken]
          rw [readOutWords_one, hr5_mem', hr4_mem', hr3_mem', hr2_mem', hr1_mem', hx16, hx5]
          have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
          rw [h0, readDword_writeDword_same]
        · rw [hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
      have hctz_stage : ∀ (base_pc : Word) (k : Nat) (sh_hi sh_lo : BitVec 6) (imm_k : BitVec 12)
          (hk1 : 1 ≤ k) (hk64 : k < 64)
          (hhi : sh_hi.toNat = 64 - k) (hlo : sh_lo.toNat = k)
          (himm : (BitVec.signExtend 64 imm_k).toNat = k)
          (halign : isAlignedPC (base_pc + 4#64 + BitVec.signExtend 64 12#13) = true)
          (hskip_pc : base_pc + 4#64 + BitVec.signExtend 64 12#13 = base_pc + 16#64)
          (hfall_pc : base_pc + 4#64 + 4#64 + 4#64 + 4#64 = base_pc + 16#64)
          (s : MachineState) (pos : Nat) (inv : Word),
          s.code = loadWords CODE_BASE candidateWords →
          s.code base_pc = some (encode (.SLLI .x28 .x6 sh_hi)) →
          s.code (base_pc + 4#64) = some (encode (.BNE .x28 .x0 12#13)) →
          s.code (base_pc + 4#64 + 4#64) = some (encode (.SRLI .x6 .x6 sh_lo)) →
          s.code (base_pc + 4#64 + 4#64 + 4#64) = some (encode (.ADDI .x11 .x11 imm_k)) →
          s.pc = base_pc → s.getReg .x1 = HALT_ADDR → s.getReg .x5 = taken → s.getReg .x16 = OUT_BASE →
          pos + 2 * k ≤ 64 → s.getReg .x6 = inv >>> pos → s.getReg .x11 = BitVec.ofNat 64 pos →
          (∃ j : Nat, j < 2 * k ∧ inv.getLsbD (pos + j) = true) →
          (∀ j : Nat, j < pos → inv.getLsbD j = false) →
          ∃ st_n s' pos', stepN st_n s = some s' ∧
            s'.pc = base_pc + 16#64 ∧ s'.code = loadWords CODE_BASE candidateWords ∧
            s'.getReg .x1 = HALT_ADDR ∧ s'.getReg .x5 = taken ∧ s'.getReg .x16 = OUT_BASE ∧
            pos' + k ≤ 64 ∧ s'.getReg .x6 = inv >>> pos' ∧ s'.getReg .x11 = BitVec.ofNat 64 pos' ∧
            (∃ j : Nat, j < k ∧ inv.getLsbD (pos' + j) = true) ∧
            (∀ j : Nat, j < pos' → inv.getLsbD j = false) ∧
            s'.cost.le (s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }}) := by
        intro base_pc k sh_hi sh_lo imm_k hk1 hk64 hhi hlo himm halign hskip_pc hfall_pc
          s pos inv hsc hc0 hc1 hc2 hc3 hpc hx1 hx5 hx16 hbound hx6 hx11 hex hbef
        obtain ⟨s1, hs1, hs1_pc', hs1_code', _, hs1_cost, hs1_reg⟩ :=
          mk_step_reg (by decide) (step_SLLI s .x28 .x6 sh_hi (by rw [hpc]; exact hc0))
        have hs1_pc : s1.pc = base_pc + 4#64 := by rw [hs1_pc', hpc]
        have hs1_x28 : s1.getReg .x28 = (inv >>> pos) <<< (64 - k) := by rw [hs1_reg]; simp [hx6, hhi]
        have hs2_raw := step_BNE s1 .x28 .x0 12#13 (by rw [hs1_code', hs1_pc]; exact hc1) (by decide) (fun _ => by rw [hs1_pc]; exact halign)
        by_cases hz : (inv >>> pos) <<< (64 - k) = 0#64
        · have hne_f : (s1.getReg .x28 != s1.getReg .x0) = false := by rw [hs1_x28, hz]; rfl
          rw [hne_f] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
          obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ := mk_step_pc hs2_raw
          have hs2_pc : s2.pc = base_pc + 4#64 + 4#64 := by rw [hs2_pc', hs1_pc]
          obtain ⟨s3, hs3, hs3_pc', hs3_code', _, hs3_cost, hs3_reg⟩ :=
            mk_step_reg (by decide) (step_SRLI s2 .x6 .x6 sh_lo (by rw [hs2_code', hs1_code', hs2_pc]; exact hc2))
          have hs3_pc : s3.pc = base_pc + 4#64 + 4#64 + 4#64 := by rw [hs3_pc', hs2_pc]
          obtain ⟨s4, hs4, hs4_pc', hs4_code', _, hs4_cost, hs4_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI s3 .x11 .x11 imm_k (by rw [hs3_code', hs2_code', hs1_code', hs3_pc]; exact hc3))
          have hlow_zero : ∀ j : Nat, j < k → inv.getLsbD (pos + j) = false := by
            intro j hj
            have h := (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mp hz j hj
            rw [BitVec.getLsbD_ushiftRight] at h; exact h
          obtain ⟨j0, hj0_lt, hj0_t⟩ := hex
          have hj0_ge : k ≤ j0 := Classical.byContradiction fun hlt => by
            have hf := hlow_zero j0 (by omega); rw [hf] at hj0_t; exact Bool.noConfusion hj0_t
          refine ⟨4, s4, pos + k,
            by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
            by rw [hs4_pc', hs3_pc, hfall_pc], by rw [hs4_code', hs3_code', hs2_code', hs1_code', hsc],
            by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1], by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx5],
            by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16], by omega, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]; simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx6, hlo]
            exact ushiftRight_ushiftRight inv pos k
          · rw [hs4_reg]; simp only [↓reduceIte]; simp only [hs3_reg, hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx11]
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
          · rw [hs4_cost, hs3_cost, hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
        · have hne_t : (s1.getReg .x28 != s1.getReg .x0) = true := by
            rw [hs1_x28]; simp only [MachineState.getReg_x0, bne_iff_ne]; exact hz
          rw [hne_t] at hs2_raw; simp only [↓reduceIte] at hs2_raw
          obtain ⟨s2, hs2, hs2_pc', hs2_code', _, hs2_cost, hs2_reg⟩ := mk_step_pc hs2_raw
          have hex_lo : ∃ j : Nat, j < k ∧ inv.getLsbD (pos + j) = true :=
            Classical.byContradiction fun hno => hz <| (shiftLeft_eq_zero_iff (inv >>> pos) k hk1 hk64).mpr fun j hj => by
              rw [BitVec.getLsbD_ushiftRight]
              cases hv : inv.getLsbD (pos + j) with
              | false => rfl
              | true => exact False.elim (hno ⟨j, hj, hv⟩)
          refine ⟨2, s2, pos,
            by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
            by rw [hs2_pc', hs1_pc, hskip_pc], by rw [hs2_code', hs1_code', hsc],
            by simp [hs2_reg, hs1_reg, hx1], by simp [hs2_reg, hs1_reg, hx5], by simp [hs2_reg, hs1_reg, hx16],
            by omega, by simp [hs2_reg, hs1_reg, hx6], by simp [hs2_reg, hs1_reg, hx11], hex_lo, hbef, ?_⟩
          rw [hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
      let s0 := initMachineState candidateWords [taken] cmd a0 a1 a2
      obtain ⟨p1, hp0, hp1_pc', hp1_code', _, hp1_cost, hp1_reg⟩ :=
        mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hcode0) (by simp only [s0, initMachineState, initMachineStateAtFrame, initMachineRegsAt, standardFrame, MachineState.getReg]; rfl))
      have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
      have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
      have hp1_x5 : p1.getReg .x5 = taken := by
        rw [hp1_reg]; simp only [↓reduceIte, reduceCtorEq, s0, initMachineState, initMachineStateAtFrame, initMachineRegsAt, standardFrame, MachineState.getReg]
        have h0 : IN_BASE + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * 0) := rfl
        rw [h0, readDword_initPureMem [taken] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)]; rfl
      have hp1_x1 : p1.getReg .x1 = HALT_ADDR := by rw [hp1_reg]; rfl
      have hp1_x12 : p1.getReg .x12 = cmd := by rw [hp1_reg]; rfl
      have hp1_x13 : p1.getReg .x13 = a0 := by rw [hp1_reg]; rfl
      have hp1_x16 : p1.getReg .x16 = OUT_BASE := by rw [hp1_reg]; rfl
      have hp1_cmd_raw := step_BNE p1 .x12 .x0 148#13 (by rw [hp1_code, hp1_pc]; exact hcode1) (by decide) (fun _ => by rw [hp1_pc]; rfl)
      by_cases hcmd0 : cmd = 0#64
      · have hcmd0_n : cmd.toNat = 0 := by rw [hcmd0]; rfl
        have hne0 : (p1.getReg .x12 != p1.getReg .x0) = false := by rw [hp1_x12, hcmd0]; rfl
        rw [hne0] at hp1_cmd_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hp1_cmd_raw
        obtain ⟨p2, hp1_cmd, hp2_pc', hp2_code', _, hp2_cost, hp2_reg⟩ := mk_step_pc hp1_cmd_raw
        have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
        have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
        obtain ⟨p3, hp2, hp3_pc', hp3_code', _, hp3_cost, hp3_reg⟩ :=
          mk_step_reg (by decide) (step_XORI p2 .x6 .x5 0xfff#12 (by rw [hp2_code, hp2_pc]; exact hcode2))
        have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
        have hp3_code : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_code', hp2_code]
        have hp3_x6 : p3.getReg .x6 = ~~~taken := by rw [hp3_reg]; simp only [↓reduceIte]; rw [hp2_reg, hp1_x5]; exact xori_neg1 taken
        have hp3_raw := step_BEQ p3 .x6 .x0 204#13 (by rw [hp3_code, hp3_pc]; exact hcode3) (by decide) (fun _ => by rw [hp3_pc]; rfl)
        by_cases hinv0 : ~~~taken = 0#64
        · have heq0 : (p3.getReg .x6 == p3.getReg .x0) = true := by rw [hp3_x6, hinv0]; rfl
          rw [heq0] at hp3_raw; simp only [↓reduceIte] at hp3_raw
          obtain ⟨p4, hp3, hp4_pc', hp4_code', _, hp4_cost, hp4_reg⟩ := mk_step_pc hp3_raw
          obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
            hrej p4 (by rw [hp4_code', hp3_code]) (by rw [hp4_pc', hp3_pc]; rfl)
              (by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x1]) (by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x5])
              (by simp [hp4_reg, hp3_reg, hp2_reg, hp1_x16])
          refine ⟨4 + 5, s_fin,
            stepN_trans (show stepN 4 s0 = some p4 by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1_cmd, stepN_cons 1 p2 p3 hp2, stepN_cons 0 p3 p4 hp3, stepN_zero]) hrun_rej,
            hfin_pc, ?_, by rw [hfin_x12]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
          · rw [hfin_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
            right
            refine ⟨?_, rfl⟩
            rintro ⟨_, _, v, ⟨⟨_, hvlt, hpred⟩, _⟩, _⟩
            simp only [evalExpr] at hvlt
            have hvlt' : v.toNat < {cap} := hvlt
            have hbt := not_eq_zero_all_bits taken hinv0 v.toNat (by omega)
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero] at hpred
            have hvt : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            rw [hvt] at hpred
            have hv64 : v.toNat < 64 := by omega
            simp [hv64, hbt] at hpred
        · have heq0 : (p3.getReg .x6 == p3.getReg .x0) = false := by rw [hp3_x6]; simp [hinv0]
          rw [heq0] at hp3_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hp3_raw
          obtain ⟨p4, hp3, hp4_pc', hp4_code', _, hp4_cost, hp4_reg⟩ := mk_step_pc hp3_raw
          have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
          have hp4_code : p4.code = loadWords CODE_BASE candidateWords := by rw [hp4_code', hp3_code]
          obtain ⟨p5, hp4, hp5_pc', hp5_code', _, hp5_cost, hp5_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI p4 .x11 .x0 0#12 (by rw [hp4_code, hp4_pc]; exact hcode4))
          have hp5_pc : p5.pc = CODE_BASE + 20#64 := by rw [hp5_pc', hp4_pc]; rfl
          have hp5_code : p5.code = loadWords CODE_BASE candidateWords := by rw [hp5_code', hp4_code]
          have hrun_p5 : stepN 5 s0 = some p5 := by
            rw [stepN_cons 4 s0 p1 hp0, stepN_cons 3 p1 p2 hp1_cmd, stepN_cons 2 p2 p3 hp2, stepN_cons 1 p3 p4 hp3, stepN_cons 0 p4 p5 hp4, stepN_zero]
          have hp5_cost' : p5.cost = {{ alu := 2, mem := 1, branch := 2, mulDiv := 0 }} := by rw [hp5_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]; rfl
          have hex0 : ∃ j : Nat, j < 64 ∧ (~~~taken).getLsbD (0 + j) = true := by simpa using nonzero_exists_bit (~~~taken) hinv0
          obtain ⟨st1, q1, pos1, hq1_run, hq1_pc, hq1_code, hq1_x1, hq1_x5, hq1_x16, hq1_b, hq1_x6, hq1_x11, hq1_ex, hq1_bef, hq1_cost⟩ :=
            hctz_stage (CODE_BASE + 20#64) 32 32#6 32#6 32#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
              p5 0 (~~~taken) hp5_code (by rw [hp5_code]; exact hcode5) (by rw [hp5_code]; exact hcode6)
              (by rw [hp5_code]; exact hcode7) (by rw [hp5_code]; exact hcode8) hp5_pc
              (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x1]) (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x5])
              (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x16]) (by decide) (by simp [hp5_reg, hp4_reg, hp3_x6]) (by rw [hp5_reg]; rfl) hex0 (fun _ hj => by omega)
          obtain ⟨st2, q2, pos2, hq2_run, hq2_pc, hq2_code, hq2_x1, hq2_x5, hq2_x16, hq2_b, hq2_x6, hq2_x11, hq2_ex, hq2_bef, hq2_cost⟩ :=
            hctz_stage (CODE_BASE + 36#64) 16 48#6 16#6 16#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
              q1 pos1 (~~~taken) hq1_code (by rw [hq1_code]; exact hcode9) (by rw [hq1_code]; exact hcode10)
              (by rw [hq1_code]; exact hcode11) (by rw [hq1_code]; exact hcode12) (by rw [hq1_pc]; rfl) hq1_x1 hq1_x5 hq1_x16 hq1_b hq1_x6 hq1_x11 hq1_ex hq1_bef
          obtain ⟨st3, q3, pos3, hq3_run, hq3_pc, hq3_code, hq3_x1, hq3_x5, hq3_x16, hq3_b, hq3_x6, hq3_x11, hq3_ex, hq3_bef, hq3_cost⟩ :=
            hctz_stage (CODE_BASE + 52#64) 8 56#6 8#6 8#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
              q2 pos2 (~~~taken) hq2_code (by rw [hq2_code]; exact hcode13) (by rw [hq2_code]; exact hcode14)
              (by rw [hq2_code]; exact hcode15) (by rw [hq2_code]; exact hcode16) (by rw [hq2_pc]; rfl) hq2_x1 hq2_x5 hq2_x16 hq2_b hq2_x6 hq2_x11 hq2_ex hq2_bef
          obtain ⟨st4, q4, pos4, hq4_run, hq4_pc, hq4_code, hq4_x1, hq4_x5, hq4_x16, hq4_b, hq4_x6, hq4_x11, hq4_ex, hq4_bef, hq4_cost⟩ :=
            hctz_stage (CODE_BASE + 68#64) 4 60#6 4#6 4#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
              q3 pos3 (~~~taken) hq3_code (by rw [hq3_code]; exact hcode17) (by rw [hq3_code]; exact hcode18)
              (by rw [hq3_code]; exact hcode19) (by rw [hq3_code]; exact hcode20) (by rw [hq3_pc]; rfl) hq3_x1 hq3_x5 hq3_x16 hq3_b hq3_x6 hq3_x11 hq3_ex hq3_bef
          obtain ⟨st5, q5, pos5, hq5_run, hq5_pc, hq5_code, hq5_x1, hq5_x5, hq5_x16, hq5_b, hq5_x6, hq5_x11, hq5_ex, hq5_bef, hq5_cost⟩ :=
            hctz_stage (CODE_BASE + 84#64) 2 62#6 2#6 2#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
              q4 pos4 (~~~taken) hq4_code (by rw [hq4_code]; exact hcode21) (by rw [hq4_code]; exact hcode22)
              (by rw [hq4_code]; exact hcode23) (by rw [hq4_code]; exact hcode24) (by rw [hq4_pc]; rfl) hq4_x1 hq4_x5 hq4_x16 hq4_b hq4_x6 hq4_x11 hq4_ex hq4_bef
          obtain ⟨st6, q6, pos6, hq6_run, hq6_pc, hq6_code, hq6_x1, hq6_x5, hq6_x16, hq6_b, hq6_x6, hq6_x11, hq6_ex, hq6_bef, hq6_cost⟩ :=
            hctz_stage (CODE_BASE + 100#64) 1 63#6 1#6 1#12 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
              q5 pos5 (~~~taken) hq5_code (by rw [hq5_code]; exact hcode25) (by rw [hq5_code]; exact hcode26)
              (by rw [hq5_code]; exact hcode27) (by rw [hq5_code]; exact hcode28) (by rw [hq5_pc]; rfl) hq5_x1 hq5_x5 hq5_x16 hq5_b hq5_x6 hq5_x11 hq5_ex hq5_bef
          have hrun_ctz : stepN (5 + st1 + st2 + st3 + st4 + st5 + st6) s0 = some q6 :=
            stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hrun_p5 hq1_run) hq2_run) hq3_run) hq4_run) hq5_run) hq6_run
          have hq6_cost_tot : q6.cost.le {{ alu := 20, mem := 1, branch := 8, mulDiv := 0 }} := by
            rw [hp5_cost'] at hq1_cost
            obtain ⟨a1, m1, b1, d1⟩ := hq1_cost; obtain ⟨a2, m2, b2, d2⟩ := hq2_cost
            obtain ⟨a3, m3, b3, d3⟩ := hq3_cost; obtain ⟨a4, m4, b4, d4⟩ := hq4_cost
            obtain ⟨a5, m5, b5, d5⟩ := hq5_cost; obtain ⟨a6, m6, b6, d6⟩ := hq6_cost
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at a1 m1 b1 d1 a2 m2 b2 d2 a3 m3 b3 d3 a4 m4 b4 d4 a5 m5 b5 d5 a6 m6 b6 d6 ⊢ <;> omega
          have hpos6_lt64 : pos6 < 64 := by omega
          have hpos6_unset : taken.getLsbD pos6 = false := by
            obtain ⟨j0, hj0, hbit⟩ := hq6_ex
            have hj00 : j0 = 0 := by omega
            subst hj00
            rw [Nat.add_zero, BitVec.getLsbD_not] at hbit; simp [hpos6_lt64] at hbit; exact hbit
          have hpos6_min : ∀ k : Nat, k < pos6 → taken.getLsbD k = true := by
            intro k hk; have h := hq6_bef k hk; rw [BitVec.getLsbD_not] at h
            have hk64 : k < 64 := by omega
            simp [hk64] at h; exact h
          have hq6_pc' : q6.pc = CODE_BASE + 116#64 := by rw [hq6_pc]; rfl
          obtain ⟨c1, hr29, hc1_pc', hc1_code', _, hc1_cost, hc1_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI q6 .x7 .x0 {cap}#12 (by rw [hq6_code, hq6_pc']; exact hcode29))
          have hc1_pc : c1.pc = CODE_BASE + 120#64 := by rw [hc1_pc', hq6_pc']; rfl
          have hc1_code : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_code', hq6_code]
          have hc1_x7 : c1.getReg .x7 = BitVec.ofNat 64 {cap} := by rw [hc1_reg]; rfl
          have hc1_x11 : c1.getReg .x11 = BitVec.ofNat 64 pos6 := by rw [hc1_reg]; simp [hq6_x11]
          have hult_cap : BitVec.ult (c1.getReg .x11) (c1.getReg .x7) = decide (pos6 < {cap}) := by
            rw [hc1_x11, hc1_x7]; unfold BitVec.ult
            have h1 : (BitVec.ofNat 64 pos6).toNat = pos6 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have h2 : (BitVec.ofNat 64 {cap}).toNat = {cap} := rfl
            rw [h1, h2]
          have hr30_raw := step_BGEU c1 .x11 .x7 96#13 (by rw [hc1_code, hc1_pc]; exact hcode30) (by decide) (fun _ => by rw [hc1_pc]; rfl)
          by_cases hlt_cap : pos6 < {cap}
          · rw [hult_cap, decide_eq_true hlt_cap] at hr30_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr30_raw
            obtain ⟨c2, hr30, hc2_pc', hc2_code', _, hc2_cost, hc2_reg⟩ := mk_step_pc hr30_raw
            have hc2_pc : c2.pc = CODE_BASE + 124#64 := by rw [hc2_pc', hc1_pc]; rfl
            have hc2_code : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_code', hc1_code]
            obtain ⟨c3, hr31, hc3_pc', hc3_code', _, hc3_cost, hc3_reg⟩ :=
              mk_step_reg (by decide) (step_ADDI c2 .x28 .x0 1#12 (by rw [hc2_code, hc2_pc]; exact hcode31))
            have hc3_pc : c3.pc = CODE_BASE + 128#64 := by rw [hc3_pc', hc2_pc]; rfl
            have hc3_code : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_code', hc2_code]
            obtain ⟨c4, hr32, hc4_pc', hc4_code', _, hc4_cost, hc4_reg⟩ :=
              mk_step_reg (by decide) (step_SLL c3 .x28 .x28 .x11 (by rw [hc3_code, hc3_pc]; exact hcode32))
            have hc4_pc : c4.pc = CODE_BASE + 132#64 := by rw [hc4_pc', hc3_pc]; rfl
            have hc4_code : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_code', hc3_code]
            obtain ⟨c5, hr33, hc5_pc', hc5_code', _, hc5_cost, hc5_reg⟩ :=
              mk_step_reg (by decide) (step_OR c4 .x5 .x5 .x28 (by rw [hc4_code, hc4_pc]; exact hcode33))
            have hc5_pc : c5.pc = CODE_BASE + 136#64 := by rw [hc5_pc', hc4_pc]; rfl
            have hc5_code : c5.code = loadWords CODE_BASE candidateWords := by rw [hc5_code', hc4_code]
            have hc5_x16 : c5.getReg .x16 = OUT_BASE := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x16]
            have hc5_x5 : c5.getReg .x5 = taken ||| (1#64 <<< pos6) := by
              rw [hc5_reg]; simp only [↓reduceIte]
              have h4_x5 : c4.getReg .x5 = taken := by simp [hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x5]
              have h3_x28 : c3.getReg .x28 = 1#64 := by rw [hc3_reg]; rfl
              have h3_x11 : c3.getReg .x11 = BitVec.ofNat 64 pos6 := by simp [hc3_reg, hc2_reg, hc1_x11]
              have h4_x28 : c4.getReg .x28 = 1#64 <<< pos6 := by
                rw [hc4_reg]; simp only [↓reduceIte, h3_x28, h3_x11]
                have hmod : (BitVec.ofNat 64 pos6).toNat % 64 = pos6 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hmod]
              rw [h4_x5, h4_x28]
            obtain ⟨c6, hr34, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg⟩ :=
              mk_step_mem (step_SD c5 .x16 .x5 0#12 (by rw [hc5_code, hc5_pc]; exact hcode34) (by rw [hc5_x16]; rfl))
            have hc6_pc : c6.pc = CODE_BASE + 140#64 := by rw [hc6_pc', hc5_pc]; rfl
            have hc6_code : c6.code = loadWords CODE_BASE candidateWords := by rw [hc6_code', hc5_code]
            obtain ⟨c7, hr35, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
              mk_step_reg (by decide) (step_ADDI c6 .x10 .x0 0#12 (by rw [hc6_code, hc6_pc]; exact hcode35))
            have hc7_pc : c7.pc = CODE_BASE + 144#64 := by rw [hc7_pc', hc6_pc]; rfl
            have hc7_code : c7.code = loadWords CODE_BASE candidateWords := by rw [hc7_code', hc6_code]
            obtain ⟨c8, hr36, hc8_pc', hc8_code', hc8_mem', hc8_cost, hc8_reg⟩ :=
              mk_step_reg (by decide) (step_ADDI c7 .x12 .x0 0#12 (by rw [hc7_code, hc7_pc]; exact hcode36))
            have hc8_pc : c8.pc = CODE_BASE + 148#64 := by rw [hc8_pc', hc7_pc]; rfl
            have hc8_x1 : c8.getReg .x1 = HALT_ADDR := by simp [hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hq6_x1]
            have hr37_raw := step_JALR c8 .x0 .x1 0#12 (by rw [hc8_code', hc7_code, hc8_pc]; exact hcode37) (by rw [hc8_x1]; rfl)
            simp only [MachineState.setReg_x0] at hr37_raw
            obtain ⟨c9, hr37, hc9_pc', _, hc9_mem', hc9_cost, hc9_reg⟩ := mk_step_pc hr37_raw
            have hout_c9 : readOutWordsAt OUT_BASE c9.mem 1 = [taken ||| (1#64 <<< pos6)] := by
              change readOutWords c9.mem 1 = [taken ||| (1#64 <<< pos6)]
              rw [readOutWords_one, hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_x16, hc5_x5]
              have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
              rw [h0, readDword_writeDword_same]
            have hx12_c9 : c9.getReg .x12 = 0#64 := by simp only [hc9_reg, hc8_reg, ↓reduceIte]; rfl
            refine ⟨(5 + st1 + st2 + st3 + st4 + st5 + st6) + 9, c9,
              stepN_trans hrun_ctz (by rw [stepN_cons 8 q6 c1 hr29, stepN_cons 7 c1 c2 hr30, stepN_cons 6 c2 c3 hr31, stepN_cons 5 c3 c4 hr32, stepN_cons 4 c4 c5 hr33, stepN_cons 3 c5 c6 hr34, stepN_cons 2 c6 c7 hr35, stepN_cons 1 c7 c8 hr36, stepN_cons 0 c8 c9 hr37, stepN_zero]),
              by rw [hc9_pc', hc8_x1]; rfl, ?_, by rw [hx12_c9]; decide,
              by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hout_c9]; exact seats_domain_one _, ?_⟩
            · rw [hc9_cost, hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost]
              obtain ⟨ha, hm, hb, hd⟩ := hq6_cost_tot
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen] at ha hm hb hd ⊢ <;> omega
            · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_c9, hx12_c9]
              left
              have hpos_tn : (BitVec.ofNat 64 pos6).toNat = pos6 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              refine ⟨fun _ h => (by cases h), Nat.le_refl _, BitVec.ofNat 64 pos6, ?_, fun _ h => (by cases h),
                by simp only [hc9_reg, hc8_reg, hc7_reg, reduceCtorEq, ↓reduceIte]; rfl, ?_, rfl, ?_⟩
              · refine ⟨⟨Nat.zero_le _, by simp only [evalExpr, hpos_tn]; exact hlt_cap, ?_⟩, ?_⟩
                · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero, hpos_tn, hpos6_unset, Bool.and_false]
                  decide
                · intro k hk ⟨_, _, hkp⟩
                  simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero] at hkp
                  have hk_tn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                  have hk64 : k < 64 := by omega
                  rw [hk_tn, hpos6_min k (by omega)] at hkp; simp [hk64] at hkp
              · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, EvalEnv.ofMachine, EvalEnv.pushBVar,
                  readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_zero, hpos_tn, hpos6_lt64, ↓reduceIte]; rfl
              · simp only [evalExpr, EvalEnv.ofMachine, EvalEnv.pushBVar, List.getD_cons_zero]
                simp [hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_x11]
          · rw [hult_cap, decide_eq_false hlt_cap] at hr30_raw; simp only [Bool.not_false, ↓reduceIte] at hr30_raw
            obtain ⟨c2, hr30, hc2_pc', hc2_code', _, hc2_cost, hc2_reg⟩ := mk_step_pc hr30_raw
            obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
              hrej c2 (by rw [hc2_code', hc1_code]) (by rw [hc2_pc', hc1_pc]; rfl)
                (by simp [hc2_reg, hc1_reg, hq6_x1]) (by simp [hc2_reg, hc1_reg, hq6_x5]) (by simp [hc2_reg, hc1_reg, hq6_x16])
            refine ⟨(5 + st1 + st2 + st3 + st4 + st5 + st6) + 2 + 5, s_fin,
              stepN_trans (stepN_trans hrun_ctz (by rw [stepN_cons 1 q6 c1 hr29, stepN_cons 0 c1 c2 hr30, stepN_zero])) hrun_rej,
              hfin_pc, ?_, by rw [hfin_x12]; decide,
              by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
            · rw [hfin_cost, hc2_cost, hc1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hq6_cost_tot
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen] at ha hm hb hd ⊢ <;> omega
            · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
              right; refine ⟨?_, rfl⟩
              rintro ⟨_, _, v, ⟨⟨_, hvlt, hpred⟩, _⟩, _⟩
              simp only [evalExpr] at hvlt
              have hvlt' : v.toNat < {cap} := hvlt
              have hbt := hpos6_min v.toNat (by omega)
              simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero] at hpred
              have hvt : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
              have hv64 : v.toNat < 64 := by omega
              rw [hvt] at hpred; simp [hv64, hbt] at hpred
      · have hcmd0_n : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd0 (BitVec.eq_of_toNat_eq h.symm))
        have hne0 : (p1.getReg .x12 != p1.getReg .x0) = true := by rw [hp1_x12]; simp [bne_iff_ne, hcmd0]
        rw [hne0] at hp1_cmd_raw; simp only [↓reduceIte] at hp1_cmd_raw
        obtain ⟨r0, hp1_cmd, hr0_pc', hr0_code', _, hr0_cost, hr0_reg⟩ := mk_step_pc hp1_cmd_raw
        have hr0_pc : r0.pc = CODE_BASE + 152#64 := by rw [hr0_pc', hp1_pc]; rfl
        have hr0_code : r0.code = loadWords CODE_BASE candidateWords := by rw [hr0_code', hp1_code]
        obtain ⟨r1, hr38, hr1_pc', hr1_code', _, hr1_cost, hr1_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r0 .x7 .x0 1#12 (by rw [hr0_code, hr0_pc]; exact hcode38))
        have hr1_pc : r1.pc = CODE_BASE + 156#64 := by rw [hr1_pc', hr0_pc]; rfl
        have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hr0_code]
        have hr1_x7 : r1.getReg .x7 = 1#64 := by rw [hr1_reg]; rfl
        have hr1_x12 : r1.getReg .x12 = cmd := by simp [hr1_reg, hr0_reg, hp1_x12]
        have hr39_raw := step_BNE r1 .x12 .x7 60#13 (by rw [hr1_code, hr1_pc]; exact hcode39) (by decide) (fun _ => by rw [hr1_pc]; rfl)
        by_cases hcmd1 : cmd = 1#64
        · have hcmd1_n : cmd.toNat = 1 := by rw [hcmd1]; rfl
          have hne1 : (r1.getReg .x12 != r1.getReg .x7) = false := by rw [hr1_x12, hr1_x7, hcmd1]; rfl
          rw [hne1] at hr39_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hr39_raw
          obtain ⟨r2, hr39, hr2_pc', hr2_code', _, hr2_cost, hr2_reg⟩ := mk_step_pc hr39_raw
          have hr2_pc : r2.pc = CODE_BASE + 160#64 := by rw [hr2_pc', hr1_pc]; rfl
          have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
          obtain ⟨r3, hr40, hr3_pc', hr3_code', _, hr3_cost, hr3_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI r2 .x7 .x0 {cap}#12 (by rw [hr2_code, hr2_pc]; exact hcode40))
          have hr3_pc : r3.pc = CODE_BASE + 164#64 := by rw [hr3_pc', hr2_pc]; rfl
          have hr3_code : r3.code = loadWords CODE_BASE candidateWords := by rw [hr3_code', hr2_code]
          have hr3_x7 : r3.getReg .x7 = BitVec.ofNat 64 {cap} := by rw [hr3_reg]; rfl
          have hr3_x13 : r3.getReg .x13 = a0 := by simp [hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x13]
          have hult_a0 : BitVec.ult (r3.getReg .x13) (r3.getReg .x7) = decide (a0.toNat < {cap}) := by
            rw [hr3_x13, hr3_x7]; unfold BitVec.ult; have hc : (BitVec.ofNat 64 {cap}).toNat = {cap} := rfl; rw [hc]
          have hr41_raw := step_BGEU r3 .x13 .x7 52#13 (by rw [hr3_code, hr3_pc]; exact hcode41) (by decide) (fun _ => by rw [hr3_pc]; rfl)
          by_cases ha0_lt : a0.toNat < {cap}
          · rw [hult_a0, decide_eq_true ha0_lt] at hr41_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr41_raw
            obtain ⟨r4, hr41, hr4_pc', hr4_code', _, hr4_cost, hr4_reg⟩ := mk_step_pc hr41_raw
            have hr4_pc : r4.pc = CODE_BASE + 168#64 := by rw [hr4_pc', hr3_pc]; rfl
            have hr4_code : r4.code = loadWords CODE_BASE candidateWords := by rw [hr4_code', hr3_code]
            obtain ⟨r5, hr42, hr5_pc', hr5_code', _, hr5_cost, hr5_reg⟩ :=
              mk_step_reg (by decide) (step_SRL r4 .x28 .x5 .x13 (by rw [hr4_code, hr4_pc]; exact hcode42))
            have hr5_pc : r5.pc = CODE_BASE + 172#64 := by rw [hr5_pc', hr4_pc]; rfl
            have hr5_code : r5.code = loadWords CODE_BASE candidateWords := by rw [hr5_code', hr4_code]
            obtain ⟨r6, hr43, hr6_pc', hr6_code', _, hr6_cost, hr6_reg⟩ :=
              mk_step_reg (by decide) (step_ANDI r5 .x28 .x28 1#12 (by rw [hr5_code, hr5_pc]; exact hcode43))
            have hr6_pc : r6.pc = CODE_BASE + 176#64 := by rw [hr6_pc', hr5_pc]; rfl
            have hr6_code : r6.code = loadWords CODE_BASE candidateWords := by rw [hr6_code', hr5_code]
            have ha0_mod : a0.toNat % 64 = a0.toNat := Nat.mod_eq_of_lt (by omega)
            have hr6_x28 : r6.getReg .x28 = (taken >>> a0.toNat) &&& BitVec.signExtend 64 1#12 := by
              have hr4_x5 : r4.getReg .x5 = taken := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5]
              have hr4_x13 : r4.getReg .x13 = a0 := by rw [hr4_reg]; exact hr3_x13
              rw [hr6_reg]; simp only [↓reduceIte]; rw [hr5_reg]; simp only [↓reduceIte, hr4_x5, hr4_x13, ha0_mod]; rfl
            have hr44_raw := step_BEQ r6 .x28 .x0 40#13 (by rw [hr6_code, hr6_pc]; exact hcode44) (by decide) (fun _ => by rw [hr6_pc]; rfl)
            cases hbit : taken.getLsbD a0.toNat with
            | false =>
              have hbit_z : (r6.getReg .x28 == r6.getReg .x0) = true := by
                rw [hr6_x28, MachineState.getReg_x0, getLsbD_iff_shr_and_one, hbit]; rfl
              rw [hbit_z] at hr44_raw; simp only [↓reduceIte] at hr44_raw
              obtain ⟨r7, hr44, hr7_pc', hr7_code', _, hr7_cost, hr7_reg⟩ := mk_step_pc hr44_raw
              obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
                hrej r7 (by rw [hr7_code', hr6_code]) (by rw [hr7_pc', hr6_pc]; rfl)
                  (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1])
                  (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5])
                  (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16])
              refine ⟨9 + 5, s_fin,
                stepN_trans (show stepN 9 s0 = some r7 by rw [stepN_cons 8 s0 p1 hp0, stepN_cons 7 p1 r0 hp1_cmd, stepN_cons 6 r0 r1 hr38, stepN_cons 5 r1 r2 hr39, stepN_cons 4 r2 r3 hr40, stepN_cons 3 r3 r4 hr41, stepN_cons 2 r4 r5 hr42, stepN_cons 1 r5 r6 hr43, stepN_cons 0 r6 r7 hr44, stepN_zero]) hrun_rej,
                hfin_pc, ?_, by rw [hfin_x12]; decide,
                by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
              · rw [hfin_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, denoteHandlerStep, standardFrame,
                  machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
                right; refine ⟨?_, rfl⟩
                rintro ⟨hreq, _, _⟩
                have h2 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero, hbit, Bool.and_false] at h2
                exact absurd h2 (by decide)
            | true =>
              have hbit_nz : (r6.getReg .x28 == r6.getReg .x0) = false := by
                rw [hr6_x28, MachineState.getReg_x0, getLsbD_iff_shr_and_one, hbit]; rfl
              rw [hbit_nz] at hr44_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hr44_raw
              obtain ⟨r7, hr44, hr7_pc', hr7_code', _, hr7_cost, hr7_reg⟩ := mk_step_pc hr44_raw
              have hr7_pc : r7.pc = CODE_BASE + 180#64 := by rw [hr7_pc', hr6_pc]; rfl
              have hr7_code : r7.code = loadWords CODE_BASE candidateWords := by rw [hr7_code', hr6_code]
              obtain ⟨r8, hr45, hr8_pc', hr8_code', _, hr8_cost, hr8_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r7 .x28 .x0 1#12 (by rw [hr7_code, hr7_pc]; exact hcode45))
              have hr8_pc : r8.pc = CODE_BASE + 184#64 := by rw [hr8_pc', hr7_pc]; rfl
              have hr8_code : r8.code = loadWords CODE_BASE candidateWords := by rw [hr8_code', hr7_code]
              obtain ⟨r9, hr46, hr9_pc', hr9_code', _, hr9_cost, hr9_reg⟩ :=
                mk_step_reg (by decide) (step_SLL r8 .x28 .x28 .x13 (by rw [hr8_code, hr8_pc]; exact hcode46))
              have hr9_pc : r9.pc = CODE_BASE + 188#64 := by rw [hr9_pc', hr8_pc]; rfl
              have hr9_code : r9.code = loadWords CODE_BASE candidateWords := by rw [hr9_code', hr8_code]
              obtain ⟨r10, hr47, hr10_pc', hr10_code', _, hr10_cost, hr10_reg⟩ :=
                mk_step_reg (by decide) (step_XORI r9 .x28 .x28 0xfff#12 (by rw [hr9_code, hr9_pc]; exact hcode47))
              have hr10_pc : r10.pc = CODE_BASE + 192#64 := by rw [hr10_pc', hr9_pc]; rfl
              have hr10_code : r10.code = loadWords CODE_BASE candidateWords := by rw [hr10_code', hr9_code]
              obtain ⟨r11, hr48, hr11_pc', hr11_code', _, hr11_cost, hr11_reg⟩ :=
                mk_step_reg (by decide) (step_AND r10 .x5 .x5 .x28 (by rw [hr10_code, hr10_pc]; exact hcode48))
              have hr11_pc : r11.pc = CODE_BASE + 196#64 := by rw [hr11_pc', hr10_pc]; rfl
              have hr11_code : r11.code = loadWords CODE_BASE candidateWords := by rw [hr11_code', hr10_code]
              have hr11_x16 : r11.getReg .x16 = OUT_BASE := by
                simp [hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16]
              have hr11_x5 : r11.getReg .x5 = taken &&& ~~~(1#64 <<< a0.toNat) := by
                rw [hr11_reg]; simp only [↓reduceIte]
                have h10_x5 : r10.getReg .x5 = taken := by simp [hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5]
                have h8_x28 : r8.getReg .x28 = 1#64 := by rw [hr8_reg]; rfl
                have h8_x13 : r8.getReg .x13 = a0 := by simp [hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_x13]
                have h9_x28 : r9.getReg .x28 = 1#64 <<< a0.toNat := by rw [hr9_reg]; simp only [↓reduceIte, h8_x28, h8_x13, ha0_mod]
                have h10_x28 : r10.getReg .x28 = ~~~(1#64 <<< a0.toNat) := by rw [hr10_reg]; simp only [↓reduceIte, h9_x28]; exact xori_neg1 _
                rw [h10_x5, h10_x28]
              obtain ⟨r12, hr49, hr12_pc', hr12_code', hr12_mem', hr12_cost, hr12_reg⟩ :=
                mk_step_mem (step_SD r11 .x16 .x5 0#12 (by rw [hr11_code, hr11_pc]; exact hcode49) (by rw [hr11_x16]; rfl))
              have hr12_pc : r12.pc = CODE_BASE + 200#64 := by rw [hr12_pc', hr11_pc]; rfl
              have hr12_code : r12.code = loadWords CODE_BASE candidateWords := by rw [hr12_code', hr11_code]
              obtain ⟨r13, hr50, hr13_pc', hr13_code', hr13_mem', hr13_cost, hr13_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r12 .x10 .x0 0#12 (by rw [hr12_code, hr12_pc]; exact hcode50))
              have hr13_pc : r13.pc = CODE_BASE + 204#64 := by rw [hr13_pc', hr12_pc]; rfl
              have hr13_code : r13.code = loadWords CODE_BASE candidateWords := by rw [hr13_code', hr12_code]
              obtain ⟨r14, hr51, hr14_pc', hr14_code', hr14_mem', hr14_cost, hr14_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r13 .x11 .x0 0#12 (by rw [hr13_code, hr13_pc]; exact hcode51))
              have hr14_pc : r14.pc = CODE_BASE + 208#64 := by rw [hr14_pc', hr13_pc]; rfl
              have hr14_code : r14.code = loadWords CODE_BASE candidateWords := by rw [hr14_code', hr13_code]
              obtain ⟨r15, hr52, hr15_pc', hr15_code', hr15_mem', hr15_cost, hr15_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r14 .x12 .x0 0#12 (by rw [hr14_code, hr14_pc]; exact hcode52))
              have hr15_pc : r15.pc = CODE_BASE + 212#64 := by rw [hr15_pc', hr14_pc]; rfl
              have hr15_x1 : r15.getReg .x1 = HALT_ADDR := by
                simp [hr15_reg, hr14_reg, hr13_reg, hr12_reg, hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1]
              have hr53_raw := step_JALR r15 .x0 .x1 0#12 (by rw [hr15_code', hr14_code, hr15_pc]; exact hcode53) (by rw [hr15_x1]; rfl)
              simp only [MachineState.setReg_x0] at hr53_raw
              obtain ⟨r16, hr53, hr16_pc', _, hr16_mem', hr16_cost, hr16_reg⟩ := mk_step_pc hr53_raw
              have hout_r16 : readOutWordsAt OUT_BASE r16.mem 1 = [taken &&& ~~~(1#64 <<< a0.toNat)] := by
                change readOutWords r16.mem 1 = _
                rw [readOutWords_one, hr16_mem', hr15_mem', hr14_mem', hr13_mem', hr12_mem', hr11_x16, hr11_x5]
                have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
                rw [h0, readDword_writeDword_same]
              have hx12_r16 : r16.getReg .x12 = 0#64 := by simp only [hr16_reg, hr15_reg, ↓reduceIte]; rfl
              refine ⟨9 + 9, r16,
                stepN_trans
                  (show stepN 9 s0 = some r7 by rw [stepN_cons 8 s0 p1 hp0, stepN_cons 7 p1 r0 hp1_cmd, stepN_cons 6 r0 r1 hr38, stepN_cons 5 r1 r2 hr39, stepN_cons 4 r2 r3 hr40, stepN_cons 3 r3 r4 hr41, stepN_cons 2 r4 r5 hr42, stepN_cons 1 r5 r6 hr43, stepN_cons 0 r6 r7 hr44, stepN_zero])
                  (by rw [stepN_cons 8 r7 r8 hr45, stepN_cons 7 r8 r9 hr46, stepN_cons 6 r9 r10 hr47, stepN_cons 5 r10 r11 hr48, stepN_cons 4 r11 r12 hr49, stepN_cons 3 r12 r13 hr50, stepN_cons 2 r13 r14 hr51, stepN_cons 1 r14 r15 hr52, stepN_cons 0 r15 r16 hr53, stepN_zero]),
                by rw [hr16_pc', hr15_x1]; rfl, ?_, by rw [hx12_r16]; decide,
                by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hout_r16]; exact seats_domain_one _, ?_⟩
              · rw [hr16_cost, hr15_cost, hr14_cost, hr13_cost, hr12_cost, hr11_cost, hr10_cost, hr9_cost, hr8_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, denoteHandlerStep, standardFrame,
                  machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_r16, hx12_r16]
                left
                have ha0_64 : a0.toNat < 64 := by omega
                refine ⟨⟨?_, fun _ h => (by cases h), Nat.le_refl _⟩,
                  by simp only [hr16_reg, hr15_reg, hr14_reg, hr13_reg, reduceCtorEq, ↓reduceIte]; rfl,
                  ?_, rfl, by simp only [hr16_reg, hr15_reg, hr14_reg, reduceCtorEq, ↓reduceIte]; rfl⟩
                · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero]
                    unfold BitVec.ult; have hc : ({cap}#64 : Word).toNat = {cap} := rfl; rw [hc]; exact decide_eq_true ha0_lt
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero, ha0_64, hbit]; rfl
                · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, EvalEnv.ofMachine, readStateField, fieldOffset,
                    List.getElem?_cons_zero, List.getD_cons_zero, ha0_64, ↓reduceIte]; rfl
          · rw [hult_a0, decide_eq_false ha0_lt] at hr41_raw; simp only [Bool.not_false, ↓reduceIte] at hr41_raw
            obtain ⟨r4, hr41, hr4_pc', hr4_code', _, hr4_cost, hr4_reg⟩ := mk_step_pc hr41_raw
            obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
              hrej r4 (by rw [hr4_code', hr3_code]) (by rw [hr4_pc', hr3_pc]; rfl)
                (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1])
                (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5])
                (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16])
            refine ⟨6 + 5, s_fin,
              stepN_trans (show stepN 6 s0 = some r4 by rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 r0 hp1_cmd, stepN_cons 3 r0 r1 hr38, stepN_cons 2 r1 r2 hr39, stepN_cons 1 r2 r3 hr40, stepN_cons 0 r3 r4 hr41, stepN_zero]) hrun_rej,
              hfin_pc, ?_, by rw [hfin_x12]; decide,
              by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
            · rw [hfin_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
            · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, denoteHandlerStep, standardFrame,
                machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
              right; refine ⟨?_, rfl⟩
              rintro ⟨hreq, _, _⟩
              have h1 := hreq _ (List.mem_cons_self ..)
              simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero] at h1
              unfold BitVec.ult at h1; have hc : ({cap}#64 : Word).toNat = {cap} := rfl; rw [hc] at h1
              exact ha0_lt (of_decide_eq_true h1)
        · have hcmd1_n : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd1 (BitVec.eq_of_toNat_eq h.symm))
          have hne1 : (r1.getReg .x12 != r1.getReg .x7) = true := by rw [hr1_x12, hr1_x7]; simp [bne_iff_ne, hcmd1]
          rw [hne1] at hr39_raw; simp only [↓reduceIte] at hr39_raw
          obtain ⟨r2, hr39, hr2_pc', hr2_code', _, hr2_cost, hr2_reg⟩ := mk_step_pc hr39_raw
          obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
            hrej r2 (by rw [hr2_code', hr1_code]) (by rw [hr2_pc', hr1_pc]; rfl)
              (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x1]) (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x5]) (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x16])
          refine ⟨4 + 5, s_fin,
            stepN_trans (show stepN 4 s0 = some r2 by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 r0 hp1_cmd, stepN_cons 1 r0 r1 hr38, stepN_cons 0 r1 r2 hr39, stepN_zero]) hrun_rej,
            hfin_pc, ?_, by rw [hfin_x12]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
          · rw [hfin_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, hcmd1_n, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, standardFrame,
              machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]; rfl
{machine_budget_thm(spec)}{_seats_nonvacuous_lean(spec.lowered_lean, cap)}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 11: ledger (v2 stateful machine, 35 words, x12 = 0)
# ---------------------------------------------------------------------------

LEDGER_MEM_HELPERS = """
private theorem out_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem out_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have hb : OUT_BASE.toNat = 0x40004000 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk
  have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, out_toNat k hk1, h8, out_toNat (k + 1) hk2]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem write_out_preserves_in (m : Word → BitVec 8) (k j : Nat) (v : Word)
    (hk : k < MAX_ARRAY_LEN) (hj : j < MAX_ARRAY_LEN) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) v) (IN_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * j)) := by
  have h1 := out_toNat k (Nat.le_of_lt hk)
  have h2 := ptr_toNat j (Nat.le_of_lt hj)
  have hbi : IN_BASE.toNat = 0x40000000 := rfl
  have hbo : OUT_BASE.toNat = 0x40004000 := rfl
  unfold MAX_ARRAY_LEN at hk hj
  exact readDword_writeDword_disjoint m _ _ v (by omega) (by omega) (Or.inr (by omega))

private theorem write_out_preserves_out_ne (m : Word → BitVec 8) (k j : Nat) (v : Word)
    (hk : k < MAX_ARRAY_LEN) (hj : j < MAX_ARRAY_LEN) (hne : k ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * k)) v) (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have h1 := out_toNat k (Nat.le_of_lt hk)
  have h2 := out_toNat j (Nat.le_of_lt hj)
  have hbo : OUT_BASE.toNat = 0x40004000 := rfl
  unfold MAX_ARRAY_LEN at hk hj
  apply readDword_writeDword_disjoint m _ _ v (by omega) (by omega)
  by_cases hlt : k < j
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem sll3_word_lt (x : Word) (hx : x.toNat < MAX_ARRAY_LEN) :
    x <<< 3 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hx
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem ult_false_iff_ule (a b : Word) :
    BitVec.ult a b = false ↔ BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq]; omega
"""


def compile_ledger(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    accounts = int(spec.task_param)
    assert 2 <= accounts <= 64
    words = [
        ADDI(5, 10, 0),     # 0  (pc+0):   src_p = IN_BASE
        ADDI(6, 16, 0),     # 1  (pc+4):   dst_p = OUT_BASE
        SLLI(7, 11, 3),     # 2  (pc+8):   byte_len = accounts * 8
        ADD(7, 10, 7),      # 3  (pc+12):  end_p = IN_BASE + 8 * accounts
        LD(28, 5, 0),       # 4  (pc+16):  tmp = *src_p
        SD(6, 28, 0),       # 5  (pc+20):  *dst_p = tmp
        ADDI(5, 5, 8),      # 6  (pc+24):  src_p += 8
        ADDI(6, 6, 8),      # 7  (pc+28):  dst_p += 8
        BLTU(5, 7, -16),    # 8  (pc+32):  if src_p < end_p goto copy_loop (pc+16)
        BNE(12, 0, 88),     # 9  (pc+36):  if cmd != 0 goto reject (pc+124, w31)
        BGEU(13, 11, 84),   # 10 (pc+40):  if src >= accounts goto reject
        BGEU(14, 11, 80),   # 11 (pc+44):  if dst >= accounts goto reject
        BEQ(13, 14, 76),    # 12 (pc+48):  if src == dst goto reject
        SLLI(5, 13, 3),     # 13 (pc+52):  off_src = src * 8
        ADD(28, 10, 5),     # 14 (pc+56):  in_src = IN_BASE + off_src
        LD(29, 28, 0),      # 15 (pc+60):  bal_src = *in_src
        BLTU(29, 15, 60),   # 16 (pc+64):  if bal_src < amt goto reject
        SLLI(6, 14, 3),     # 17 (pc+68):  off_dst = dst * 8
        ADD(28, 10, 6),     # 18 (pc+72):  in_dst = IN_BASE + off_dst
        LD(30, 28, 0),      # 19 (pc+76):  bal_dst = *in_dst
        ADD(31, 30, 15),    # 20 (pc+80):  new_dst = bal_dst + amt
        BLTU(31, 30, 40),   # 21 (pc+84):  if new_dst < bal_dst (ovf) goto reject
        SUB(29, 29, 15),    # 22 (pc+88):  new_src = bal_src - amt
        ADD(28, 16, 5),     # 23 (pc+92):  out_src = OUT_BASE + off_src
        SD(28, 29, 0),      # 24 (pc+96):  *out_src = new_src
        ADD(28, 16, 6),     # 25 (pc+100): out_dst = OUT_BASE + off_dst
        SD(28, 31, 0),      # 26 (pc+104): *out_dst = new_dst
        ADDI(10, 0, 0),     # 27 (pc+108): status = 0
        ADDI(11, 0, 0),     # 28 (pc+112): reply = 0
        ADDI(12, 0, 0),     # 29 (pc+116): effect_count = 0
        JALR(0, 1, 0),      # 30 (pc+120): ret
        ADDI(10, 0, 1),     # 31 (pc+124): status = 1
        ADDI(11, 0, 0),     # 32 (pc+128): reply = 0
        ADDI(12, 0, 0),     # 33 (pc+132): effect_count = 0
        JALR(0, 1, 0),      # 34 (pc+136): ret
    ]
    cost = CostBound.linear(2, 15, 2, 4, 1, 7, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    init_words = spec.extra.get("init_words", [0] * accounts)
    init_st_lean = "[" + ", ".join(f"{w}#64" for w in init_words) + "]"

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{LEDGER_MEM_HELPERS}
private def specD : MachineSpecDef := {machine_inner_def(spec)}

private theorem ledger_domain_of_len (st : List Word) (hl : st.length = {accounts}) :
    machineDomain specD st := by
  refine ⟨hl, by decide, by decide, fun inv hinv => ?_⟩
  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hinv; subst hinv
  simp only [evalPred, evalCmp, beq_self_eq_true]

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  change TotalCorrect (.machine specD) candidateWords candidateCostBound
  apply totalCorrectAtFrame_machine_of_noSeed (by decide) (by decide) (by decide) candidateWords_noSeed
  intro bal cmd src dst amt hdom
  rcases hdom with ⟨hlen, _, _, _⟩
  simp only [specD, machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlen
  have hmax : bal.length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
  have hcode0  := fetch_at 0  _ (.ADDI .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.ADDI .x6  .x16 0#12) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.SLLI .x7  .x11 3#6)  rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.ADD  .x7  .x10 .x7)  rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.LD   .x28 .x5  0#12) rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.SD   .x6  .x28 0#12) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.ADDI .x5  .x5  8#12) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ (.ADDI .x6  .x6  8#12) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.BLTU .x5  .x7  (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.BNE  .x12 .x0  88#13) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.BGEU .x13 .x11 84#13) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.BGEU .x14 .x11 80#13) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.BEQ  .x13 .x14 76#13) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.SLLI .x5  .x13 3#6)  rfl rfl (by decide)
  have hcode14 := fetch_at 14 _ (.ADD  .x28 .x10 .x5)  rfl rfl (by decide)
  have hcode15 := fetch_at 15 _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
  have hcode16 := fetch_at 16 _ (.BLTU .x29 .x15 60#13) rfl rfl (by decide)
  have hcode17 := fetch_at 17 _ (.SLLI .x6  .x14 3#6)  rfl rfl (by decide)
  have hcode18 := fetch_at 18 _ (.ADD  .x28 .x10 .x6)  rfl rfl (by decide)
  have hcode19 := fetch_at 19 _ (.LD   .x30 .x28 0#12) rfl rfl (by decide)
  have hcode20 := fetch_at 20 _ (.ADD  .x31 .x30 .x15) rfl rfl (by decide)
  have hcode21 := fetch_at 21 _ (.BLTU .x31 .x30 40#13) rfl rfl (by decide)
  have hcode22 := fetch_at 22 _ (.SUB  .x29 .x29 .x15) rfl rfl (by decide)
  have hcode23 := fetch_at 23 _ (.ADD  .x28 .x16 .x5)  rfl rfl (by decide)
  have hcode24 := fetch_at 24 _ (.SD   .x28 .x29 0#12) rfl rfl (by decide)
  have hcode25 := fetch_at 25 _ (.ADD  .x28 .x16 .x6)  rfl rfl (by decide)
  have hcode26 := fetch_at 26 _ (.SD   .x28 .x31 0#12) rfl rfl (by decide)
  have hcode27 := fetch_at 27 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode28 := fetch_at 28 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode29 := fetch_at 29 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
  have hcode30 := fetch_at 30 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode31 := fetch_at 31 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hcode32 := fetch_at 32 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode33 := fetch_at 33 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
  have hcode34 := fetch_at 34 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 124#64 → s.getReg .x1 = HALT_ADDR →
      (∀ (j : Nat) (hj : j < bal.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) →
      ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
        readOutWordsAt OUT_BASE s'.mem {accounts} = bal ∧
        s'.cost = s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }} := by
    intro s hsc hpc hx1 hout
    obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hcode31))
    have hr1_pc : r1.pc = CODE_BASE + 128#64 := by rw [hr1_pc', hpc]; rfl
    have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hsc]
    obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r1 .x11 .x0 0#12 (by rw [hr1_code, hr1_pc]; exact hcode32))
    have hr2_pc : r2.pc = CODE_BASE + 132#64 := by rw [hr2_pc', hr1_pc]; rfl
    have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
    obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r2 .x12 .x0 0#12 (by rw [hr2_code, hr2_pc]; exact hcode33))
    have hr3_pc : r3.pc = CODE_BASE + 136#64 := by rw [hr3_pc', hr2_pc]; rfl
    have hr3_x1 : r3.getReg .x1 = HALT_ADDR := by simp [hr3_reg, hr2_reg, hr1_reg, hx1]
    have hr4_raw := step_JALR r3 .x0 .x1 0#12 (by rw [hr3_code', hr2_code, hr3_pc]; exact hcode34) (by rw [hr3_x1]; rfl)
    simp only [MachineState.setReg_x0] at hr4_raw
    obtain ⟨r4, hr4, hr4_pc', _, hr4_mem', hr4_cost, hr4_reg⟩ := mk_step_pc hr4_raw
    refine ⟨r4, by rw [stepN_cons 3 s r1 hr1, stepN_cons 2 r1 r2 hr2, stepN_cons 1 r2 r3 hr3, stepN_cons 0 r3 r4 hr4, stepN_zero],
      by rw [hr4_pc', hr3_x1]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, hr1_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, ↓reduceIte]; rfl, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [readOutWordsAt_length, hlen]
      · intro j hj1 hj2
        have hj_lt : j < {accounts} := by simp [readOutWordsAt_length] at hj1; exact hj1
        rw [readOutWordsAt_getElem OUT_BASE r4.mem {accounts} j hj_lt, hr4_mem', hr3_mem', hr2_mem', hr1_mem']
        exact hout j hj2
    · rw [hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
  have hcopy : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = bal.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 16#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 bal.length →
      s.getReg .x12 = cmd → s.getReg .x13 = src → s.getReg .x14 = dst → s.getReg .x15 = amt → s.getReg .x16 = OUT_BASE →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) → s.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) →
      (∀ (j : Nat) (hj : j < bal.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) →
      (∀ (j : Nat) (hj : j < k), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'(by omega)) →
      ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 36#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧ s'.getReg .x11 = BitVec.ofNat 64 bal.length ∧
        s'.getReg .x12 = cmd ∧ s'.getReg .x13 = src ∧ s'.getReg .x14 = dst ∧ s'.getReg .x15 = amt ∧ s'.getReg .x16 = OUT_BASE ∧
        (∀ (j : Nat) (hj : j < bal.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) ∧
        (∀ (j : Nat) (hj : j < bal.length), readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) ∧
        s'.cost.le (s.cost + {{ alu := 2 * rem, mem := 2 * rem, branch := rem, mulDiv := 0 }}) := by
    intro rem; induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hpc hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx5 hx6 hx7 hin hout
      have hk_lt : k < bal.length := by omega
      obtain ⟨s1, hs1, hs1_pc', hs1_code', hs1_mem', hs1_cost, hs1_reg⟩ :=
        mk_step_reg (by decide) (step_LD s .x28 .x5 0#12 (by rw [hsc, hpc]; exact hcode4) (by rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)))
      have hs1_pc : s1.pc = CODE_BASE + 20#64 := by rw [hs1_pc', hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by rw [hs1_code', hsc]
      have hs1_x28 : s1.getReg .x28 = bal[k]'hk_lt := by rw [hs1_reg]; simp only [↓reduceIte, hx5, add_zero_imm]; exact hin k hk_lt
      have hs1_x6 : s1.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * k) := by rw [hs1_reg]; simp [hx6]
      obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ :=
        mk_step_mem (step_SD s1 .x6 .x28 0#12 (by rw [hs1_code, hs1_pc]; exact hcode5) (by rw [hs1_x6, add_zero_imm]; exact outBase_valid_dword k (by omega)))
      have hs2_pc : s2.pc = CODE_BASE + 24#64 := by rw [hs2_pc', hs1_pc]; rfl
      have hs2_code : s2.code = loadWords CODE_BASE candidateWords := by rw [hs2_code', hs1_code]
      have hs2_mem : s2.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (bal[k]'hk_lt) := by rw [hs2_mem', hs1_mem', hs1_x6, hs1_x28, add_zero_imm]
      obtain ⟨s3, hs3, hs3_pc', hs3_code', hs3_mem', hs3_cost, hs3_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s2 .x5 .x5 8#12 (by rw [hs2_code, hs2_pc]; exact hcode6))
      have hs3_pc : s3.pc = CODE_BASE + 28#64 := by rw [hs3_pc', hs2_pc]; rfl
      have hs3_code : s3.code = loadWords CODE_BASE candidateWords := by rw [hs3_code', hs2_code]
      obtain ⟨s4, hs4, hs4_pc', hs4_code', hs4_mem', hs4_cost, hs4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 8#12 (by rw [hs3_code, hs3_pc]; exact hcode7))
      have hs4_pc : s4.pc = CODE_BASE + 32#64 := by rw [hs4_pc', hs3_pc]; rfl
      have hs4_code : s4.code = loadWords CODE_BASE candidateWords := by rw [hs4_code', hs3_code]
      have hs4_x5 : s4.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]; simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx5]; exact ptr_add8 k (by omega)
      have hs4_x6 : s4.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hs4_reg]; simp only [↓reduceIte]; simp only [hs3_reg, hs2_reg, reduceCtorEq, ↓reduceIte, hs1_x6]; exact out_add8 k (by omega)
      have hs4_x7 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx7]
      have hs5_raw := step_BLTU s4 .x5 .x7 (BitVec.ofNat 13 (8192 - 16)) (by rw [hs4_code, hs4_pc]; exact hcode8) (by decide) (fun _ => by rw [hs4_pc]; rfl)
      have hult_br : BitVec.ult (s4.getReg .x5) (s4.getReg .x7) = decide (k + 1 < bal.length) := by
        rw [hs4_x5, hs4_x7]; exact ptr_ult_iff (k + 1) bal.length (by omega) hmax
      obtain ⟨s5, hs5, hs5_pc', hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
      have hrun5 : stepN 5 s = some s5 := by
        rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
      have hs5_mem : s5.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (bal[k]'hk_lt) := by rw [hs5_mem', hs4_mem', hs3_mem', hs2_mem]
      have hin1 : ∀ (j : Nat) (hj : j < bal.length), readDword s5.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj := by
        intro j hj; rw [hs5_mem, write_out_preserves_in s.mem k j _ (by omega) (by omega)]; exact hin j hj
      have hout1 : ∀ (j : Nat) (hj : j < k + 1), readDword s5.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'(by omega) := by
        intro j hj; rw [hs5_mem]
        by_cases hjk : j < k
        · rw [write_out_preserves_out_ne s.mem k j _ (by omega) (by omega) (by omega)]; exact hout j hjk
        · have hjeq : j = k := by omega
          subst hjeq; exact readDword_writeDword_same _ _ _
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < bal.length) := by omega
        refine ⟨5, s5, hrun5, by rw [hs5_pc', hult_br, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hs4_pc]; rfl,
          by rw [hs5_code', hs4_code], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx12], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx14], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx15],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16], hin1, fun j hj => hout1 j (by omega),
          by rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
      | succ rem'' =>
        have hlt_rem : k + 1 < bal.length := by omega
        obtain ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_x11, hend_x12, hend_x13, hend_x14, hend_x15, hend_x16, hend_in, hend_out, hend_cost⟩ :=
          ih s5 (k + 1) (by omega) (by omega) (by rw [hs5_code', hs4_code])
            (by rw [hs5_pc', hult_br, decide_eq_true hlt_rem]; simp only [↓reduceIte, hs4_pc]; rfl)
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx12])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx14])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx15]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16])
            (by rw [hs5_reg, hs4_x5]) (by rw [hs5_reg, hs4_x6]) (by rw [hs5_reg, hs4_x7]) hin1 hout1
        refine ⟨5 + st_rest, s_end, stepN_trans hrun5 hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_x11, hend_x12, hend_x13, hend_x14, hend_x15, hend_x16, hend_in, hend_out, ?_⟩
        rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost] at hend_cost; obtain ⟨ha, hm, hb, hd⟩ := hend_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initMachineState candidateWords bal cmd src dst amt
  obtain ⟨p1, hp0, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI s0 .x5 .x10 0#12 (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hcode0))
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
  obtain ⟨p2, hp1, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x6 .x16 0#12 (by rw [hp1_code, hp1_pc]; exact hcode1))
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
  have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
  obtain ⟨p3, hp2, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
    mk_step_reg (by decide) (step_SLLI p2 .x7 .x11 3#6 (by rw [hp2_code, hp2_pc]; exact hcode2))
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
  have hp3_code : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_code', hp2_code]
  obtain ⟨p4, hp3, hp4_pc', hp4_code', hp4_mem', hp4_cost, hp4_reg⟩ :=
    mk_step_reg (by decide) (step_ADD p3 .x7 .x10 .x7 (by rw [hp3_code, hp3_pc]; exact hcode3))
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
  have hp4_x7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) := by
    rw [hp4_reg]; simp only [↓reduceIte]
    have h3_x10 : p3.getReg .x10 = IN_BASE := by simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
    have h3_x7 : p3.getReg .x7 = BitVec.ofNat 64 (8 * bal.length) := by
      rw [hp3_reg]; simp only [↓reduceIte]
      have h2_x11 : p2.getReg .x11 = BitVec.ofNat 64 bal.length := by simp only [hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
      rw [h2_x11]; exact sll3_mul8 bal.length hmax
    rw [h3_x10, h3_x7]
  have hrun_pro : stepN 4 s0 = some p4 := by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1, stepN_cons 1 p2 p3 hp2, stepN_cons 0 p3 p4 hp3, stepN_zero]
  have hp4_cost' : p4.cost = {{ alu := 4, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hp4_cost, hp3_cost, hp2_cost, hp1_cost]; rfl
  obtain ⟨st_c, g0, hrun_c, hg0_pc, hg0_code, hg0_x1, hg0_x10, hg0_x11, hg0_x12, hg0_x13, hg0_x14, hg0_x15, hg0_x16, hg0_in, hg0_out, hg0_cost⟩ :=
    hcopy bal.length p4 0 (by omega) (by omega) (by rw [hp4_code', hp3_code]) hp4_pc
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      hp4_x7 (fun j hj => by rw [hp4_mem', hp3_mem', hp2_mem', hp1_mem']; exact readDword_initPureMem bal j hj hmax) (fun _ hj => by omega)
  have hrun_g0 : stepN (4 + st_c) s0 = some g0 := stepN_trans hrun_pro hrun_c
  rw [hp4_cost'] at hg0_cost
  have hg9_raw := step_BNE g0 .x12 .x0 88#13 (by rw [hg0_code, hg0_pc]; exact hcode9) (by decide) (fun _ => by rw [hg0_pc]; rfl)
  by_cases hcmd0 : cmd = 0#64
  · have hcmd0_n : cmd.toNat = 0 := by rw [hcmd0]; rfl
    have hne0 : (g0.getReg .x12 != g0.getReg .x0) = false := by rw [hg0_x12, hcmd0]; rfl
    rw [hne0] at hg9_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg9_raw
    obtain ⟨g1, hg9, hg1_pc', hg1_code', hg1_mem', hg1_cost, hg1_reg⟩ := mk_step_pc hg9_raw
    have hg1_pc : g1.pc = CODE_BASE + 40#64 := by rw [hg1_pc', hg0_pc]; rfl
    have hg1_code : g1.code = loadWords CODE_BASE candidateWords := by rw [hg1_code', hg0_code]
    have hult_src : BitVec.ult (g1.getReg .x13) (g1.getReg .x11) = decide (src.toNat < {accounts}) := by
      rw [hg1_reg, hg1_reg, hg0_x13, hg0_x11, hlen]; unfold BitVec.ult; have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl; rw [ha]
    have hg10_raw := step_BGEU g1 .x13 .x11 84#13 (by rw [hg1_code, hg1_pc]; exact hcode10) (by decide) (fun _ => by rw [hg1_pc]; rfl)
    by_cases hsrc : src.toNat < {accounts}
    · rw [hult_src, decide_eq_true hsrc] at hg10_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg10_raw
      obtain ⟨g2, hg10, hg2_pc', hg2_code', hg2_mem', hg2_cost, hg2_reg⟩ := mk_step_pc hg10_raw
      have hg2_pc : g2.pc = CODE_BASE + 44#64 := by rw [hg2_pc', hg1_pc]; rfl
      have hg2_code : g2.code = loadWords CODE_BASE candidateWords := by rw [hg2_code', hg1_code]
      have hult_dst : BitVec.ult (g2.getReg .x14) (g2.getReg .x11) = decide (dst.toNat < {accounts}) := by
        rw [hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x14, hg0_x11, hlen]; unfold BitVec.ult; have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl; rw [ha]
      have hg11_raw := step_BGEU g2 .x14 .x11 80#13 (by rw [hg2_code, hg2_pc]; exact hcode11) (by decide) (fun _ => by rw [hg2_pc]; rfl)
      by_cases hdst : dst.toNat < {accounts}
      · rw [hult_dst, decide_eq_true hdst] at hg11_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg11_raw
        obtain ⟨g3, hg11, hg3_pc', hg3_code', hg3_mem', hg3_cost, hg3_reg⟩ := mk_step_pc hg11_raw
        have hg3_pc : g3.pc = CODE_BASE + 48#64 := by rw [hg3_pc', hg2_pc]; rfl
        have hg3_code : g3.code = loadWords CODE_BASE candidateWords := by rw [hg3_code', hg2_code]
        have hg12_raw := step_BEQ g3 .x13 .x14 76#13 (by rw [hg3_code, hg3_pc]; exact hcode12) (by decide) (fun _ => by rw [hg3_pc]; rfl)
        by_cases hne_sd : src ≠ dst
        · have heq_sd : (g3.getReg .x13 == g3.getReg .x14) = false := by
            rw [hg3_reg, hg3_reg, hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x13, hg0_x14]; simp [hne_sd]
          rw [heq_sd] at hg12_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg12_raw
          obtain ⟨g4, hg12, hg4_pc', hg4_code', hg4_mem', hg4_cost, hg4_reg⟩ := mk_step_pc hg12_raw
          have hg4_pc : g4.pc = CODE_BASE + 52#64 := by rw [hg4_pc', hg3_pc]; rfl
          have hg4_code : g4.code = loadWords CODE_BASE candidateWords := by rw [hg4_code', hg3_code]
          obtain ⟨g5, hg13, hg5_pc', hg5_code', hg5_mem', hg5_cost, hg5_reg⟩ :=
            mk_step_reg (by decide) (step_SLLI g4 .x5 .x13 3#6 (by rw [hg4_code, hg4_pc]; exact hcode13))
          have hg5_pc : g5.pc = CODE_BASE + 56#64 := by rw [hg5_pc', hg4_pc]; rfl
          have hg5_code : g5.code = loadWords CODE_BASE candidateWords := by rw [hg5_code', hg4_code]
          have hg5_x5 : g5.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by
            rw [hg5_reg]; simp only [↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x13]; exact sll3_word_lt src (by unfold MAX_ARRAY_LEN; omega)
          obtain ⟨g6, hg14, hg6_pc', hg6_code', hg6_mem', hg6_cost, hg6_reg⟩ :=
            mk_step_reg (by decide) (step_ADD g5 .x28 .x10 .x5 (by rw [hg5_code, hg5_pc]; exact hcode14))
          have hg6_pc : g6.pc = CODE_BASE + 60#64 := by rw [hg6_pc', hg5_pc]; rfl
          have hg6_code : g6.code = loadWords CODE_BASE candidateWords := by rw [hg6_code', hg5_code]
          have hg6_x28 : g6.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * src.toNat) := by
            rw [hg6_reg]; simp only [↓reduceIte, hg5_x5]; rw [hg5_reg]; simp only [reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x10]
          obtain ⟨g7, hg15, hg7_pc', hg7_code', hg7_mem', hg7_cost, hg7_reg⟩ :=
            mk_step_reg (by decide) (step_LD g6 .x29 .x28 0#12 (by rw [hg6_code, hg6_pc]; exact hcode15) (by rw [hg6_x28, add_zero_imm]; exact inBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)))
          have hg7_pc : g7.pc = CODE_BASE + 64#64 := by rw [hg7_pc', hg6_pc]; rfl
          have hg7_code : g7.code = loadWords CODE_BASE candidateWords := by rw [hg7_code', hg6_code]
          have hg7_mem : g7.mem = g0.mem := by rw [hg7_mem', hg6_mem', hg5_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem']
          have hget_src : bal.getD src.toNat 0#64 = bal[src.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          have hg7_x29 : g7.getReg .x29 = bal.getD src.toNat 0#64 := by
            rw [hg7_reg]; simp only [↓reduceIte, hg6_x28, add_zero_imm]; rw [hg6_mem', hg5_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem', hg0_in src.toNat (by omega), ← hget_src]
          have hg7_x15 : g7.getReg .x15 = amt := by simp only [hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x15]
          have hg16_raw := step_BLTU g7 .x29 .x15 60#13 (by rw [hg7_code, hg7_pc]; exact hcode16) (by decide) (fun _ => by rw [hg7_pc]; rfl)
          cases hbal_ok : BitVec.ult (bal.getD src.toNat 0#64) amt with
          | false =>
            rw [hg7_x29, hg7_x15, hbal_ok] at hg16_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg16_raw
            obtain ⟨g8, hg16, hg8_pc', hg8_code', hg8_mem', hg8_cost, hg8_reg⟩ := mk_step_pc hg16_raw
            have hg8_pc : g8.pc = CODE_BASE + 68#64 := by rw [hg8_pc', hg7_pc]; rfl
            have hg8_code : g8.code = loadWords CODE_BASE candidateWords := by rw [hg8_code', hg7_code]
            obtain ⟨g9, hg17, hg9_pc', hg9_code', hg9_mem', hg9_cost, hg9_reg⟩ :=
              mk_step_reg (by decide) (step_SLLI g8 .x6 .x14 3#6 (by rw [hg8_code, hg8_pc]; exact hcode17))
            have hg9_pc : g9.pc = CODE_BASE + 72#64 := by rw [hg9_pc', hg8_pc]; rfl
            have hg9_code : g9.code = loadWords CODE_BASE candidateWords := by rw [hg9_code', hg8_code]
            have hg9_x6 : g9.getReg .x6 = BitVec.ofNat 64 (8 * dst.toNat) := by
              rw [hg9_reg]; simp only [↓reduceIte]; simp only [hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x14]
              exact sll3_word_lt dst (by unfold MAX_ARRAY_LEN; omega)
            obtain ⟨g10, hg18, hg10_pc', hg10_code', hg10_mem', hg10_cost, hg10_reg⟩ :=
              mk_step_reg (by decide) (step_ADD g9 .x28 .x10 .x6 (by rw [hg9_code, hg9_pc]; exact hcode18))
            have hg10_pc : g10.pc = CODE_BASE + 76#64 := by rw [hg10_pc', hg9_pc]; rfl
            have hg10_code : g10.code = loadWords CODE_BASE candidateWords := by rw [hg10_code', hg9_code]
            have hg10_x28 : g10.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * dst.toNat) := by
              rw [hg10_reg]; simp only [↓reduceIte, hg9_x6]; simp only [hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x10]
            obtain ⟨g11, hg19, hg11_pc', hg11_code', hg11_mem', hg11_cost, hg11_reg⟩ :=
              mk_step_reg (by decide) (step_LD g10 .x30 .x28 0#12 (by rw [hg10_code, hg10_pc]; exact hcode19) (by rw [hg10_x28, add_zero_imm]; exact inBase_valid_dword dst.toNat (by unfold MAX_ARRAY_LEN; omega)))
            have hg11_pc : g11.pc = CODE_BASE + 80#64 := by rw [hg11_pc', hg10_pc]; rfl
            have hg11_code : g11.code = loadWords CODE_BASE candidateWords := by rw [hg11_code', hg10_code]
            have hget_dst : bal.getD dst.toNat 0#64 = bal[dst.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hg11_x30 : g11.getReg .x30 = bal.getD dst.toNat 0#64 := by
              rw [hg11_reg]; simp only [↓reduceIte, hg10_x28, add_zero_imm]; rw [hg10_mem', hg9_mem', hg8_mem', hg7_mem, hg0_in dst.toNat (by omega), ← hget_dst]
            obtain ⟨g12, hg20, hg12_pc', hg12_code', hg12_mem', hg12_cost, hg12_reg⟩ :=
              mk_step_reg (by decide) (step_ADD g11 .x31 .x30 .x15 (by rw [hg11_code, hg11_pc]; exact hcode20))
            have hg12_pc : g12.pc = CODE_BASE + 84#64 := by rw [hg12_pc', hg11_pc]; rfl
            have hg12_code : g12.code = loadWords CODE_BASE candidateWords := by rw [hg12_code', hg11_code]
            have hg12_mem : g12.mem = g0.mem := by rw [hg12_mem', hg11_mem', hg10_mem', hg9_mem', hg8_mem', hg7_mem]
            have hg12_x30 : g12.getReg .x30 = bal.getD dst.toNat 0#64 := by rw [hg12_reg]; simp [hg11_x30]
            have hg12_x31 : g12.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by
              rw [hg12_reg]; simp only [↓reduceIte, hg11_x30]; simp [hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_x15]
            have hg21_raw := step_BLTU g12 .x31 .x30 40#13 (by rw [hg12_code, hg12_pc]; exact hcode21) (by decide) (fun _ => by rw [hg12_pc]; rfl)
            cases hovf : BitVec.ult (bal.getD dst.toNat 0#64 + amt) (bal.getD dst.toNat 0#64) with
            | false =>
              rw [hg12_x31, hg12_x30, hovf] at hg21_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg21_raw
              obtain ⟨c0, hg21, hc0_pc', hc0_code', hc0_mem', hc0_cost, hc0_reg⟩ := mk_step_pc hg21_raw
              have hc0_pc : c0.pc = CODE_BASE + 88#64 := by rw [hc0_pc', hg12_pc]; rfl
              have hc0_code : c0.code = loadWords CODE_BASE candidateWords := by rw [hc0_code', hg12_code]
              obtain ⟨c1, hc22, hc1_pc', hc1_code', hc1_mem', hc1_cost, hc1_reg⟩ :=
                mk_step_reg (by decide) (step_SUB c0 .x29 .x29 .x15 (by rw [hc0_code, hc0_pc]; exact hcode22))
              have hc1_pc : c1.pc = CODE_BASE + 92#64 := by rw [hc1_pc', hc0_pc]; rfl
              have hc1_code : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_code', hc0_code]
              have hc1_x29 : c1.getReg .x29 = bal.getD src.toNat 0#64 - amt := by
                rw [hc1_reg]; simp only [↓reduceIte]
                have h0_x29 : c0.getReg .x29 = bal.getD src.toNat 0#64 := by simp [hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_x29]
                have h0_x15 : c0.getReg .x15 = amt := by simp [hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_x15]
                rw [h0_x29, h0_x15]
              obtain ⟨c2, hc23, hc2_pc', hc2_code', hc2_mem', hc2_cost, hc2_reg⟩ :=
                mk_step_reg (by decide) (step_ADD c1 .x28 .x16 .x5 (by rw [hc1_code, hc1_pc]; exact hcode23))
              have hc2_pc : c2.pc = CODE_BASE + 96#64 := by rw [hc2_pc', hc1_pc]; rfl
              have hc2_code : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_code', hc1_code]
              have hc2_x28 : c2.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * src.toNat) := by
                rw [hc2_reg]; simp only [↓reduceIte]
                have h1_x16 : c1.getReg .x16 = OUT_BASE := by simp only [hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x16]
                have h1_x5 : c1.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by simp [hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_x5]
                rw [h1_x16, h1_x5]
              obtain ⟨c3, hc24, hc3_pc', hc3_code', hc3_mem', hc3_cost, hc3_reg⟩ :=
                mk_step_mem (step_SD c2 .x28 .x29 0#12 (by rw [hc2_code, hc2_pc]; exact hcode24) (by rw [hc2_x28, add_zero_imm]; exact outBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)))
              have hc3_pc : c3.pc = CODE_BASE + 100#64 := by rw [hc3_pc', hc2_pc]; rfl
              have hc3_code : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_code', hc2_code]
              have hc3_mem : c3.mem = writeDword g0.mem (OUT_BASE + BitVec.ofNat 64 (8 * src.toNat)) (bal.getD src.toNat 0#64 - amt) := by
                rw [hc3_mem', hc2_mem', hc1_mem', hc0_mem', hg12_mem, hc2_x28, add_zero_imm, hc2_reg]; simp [hc1_x29]
              obtain ⟨c4, hc25, hc4_pc', hc4_code', hc4_mem', hc4_cost, hc4_reg⟩ :=
                mk_step_reg (by decide) (step_ADD c3 .x28 .x16 .x6 (by rw [hc3_code, hc3_pc]; exact hcode25))
              have hc4_pc : c4.pc = CODE_BASE + 104#64 := by rw [hc4_pc', hc3_pc]; rfl
              have hc4_code : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_code', hc3_code]
              have hc4_x28 : c4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * dst.toNat) := by
                rw [hc4_reg]; simp only [↓reduceIte]
                have h3_x16 : c3.getReg .x16 = OUT_BASE := by simp only [hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x16]
                have h3_x6 : c3.getReg .x6 = BitVec.ofNat 64 (8 * dst.toNat) := by simp [hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_x6]
                rw [h3_x16, h3_x6]
              obtain ⟨c5, hc26, hc5_pc', hc5_code', hc5_mem', hc5_cost, hc5_reg⟩ :=
                mk_step_mem (step_SD c4 .x28 .x31 0#12 (by rw [hc4_code, hc4_pc]; exact hcode26) (by rw [hc4_x28, add_zero_imm]; exact outBase_valid_dword dst.toNat (by unfold MAX_ARRAY_LEN; omega)))
              have hc5_pc : c5.pc = CODE_BASE + 108#64 := by rw [hc5_pc', hc4_pc]; rfl
              have hc5_code : c5.code = loadWords CODE_BASE candidateWords := by rw [hc5_code', hc4_code]
              have hc5_mem : c5.mem = writeDword (writeDword g0.mem (OUT_BASE + BitVec.ofNat 64 (8 * src.toNat)) (bal.getD src.toNat 0#64 - amt)) (OUT_BASE + BitVec.ofNat 64 (8 * dst.toNat)) (bal.getD dst.toNat 0#64 + amt) := by
                rw [hc5_mem', hc4_mem', hc3_mem, hc4_x28, add_zero_imm]
                have hx31 : c4.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by simp [hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_x31]
                rw [hx31]
              obtain ⟨c6, hc27, hc6_pc', hc6_code', hc6_mem', hc6_cost, hc6_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c5 .x10 .x0 0#12 (by rw [hc5_code, hc5_pc]; exact hcode27))
              have hc6_pc : c6.pc = CODE_BASE + 112#64 := by rw [hc6_pc', hc5_pc]; rfl
              have hc6_code : c6.code = loadWords CODE_BASE candidateWords := by rw [hc6_code', hc5_code]
              obtain ⟨c7, hc28, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c6 .x11 .x0 0#12 (by rw [hc6_code, hc6_pc]; exact hcode28))
              have hc7_pc : c7.pc = CODE_BASE + 116#64 := by rw [hc7_pc', hc6_pc]; rfl
              have hc7_code : c7.code = loadWords CODE_BASE candidateWords := by rw [hc7_code', hc6_code]
              obtain ⟨c8, hc29, hc8_pc', hc8_code', hc8_mem', hc8_cost, hc8_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI c7 .x12 .x0 0#12 (by rw [hc7_code, hc7_pc]; exact hcode29))
              have hc8_pc : c8.pc = CODE_BASE + 120#64 := by rw [hc8_pc', hc7_pc]; rfl
              have hc8_x1 : c8.getReg .x1 = HALT_ADDR := by
                simp only [hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]
                rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1]
              have hc30_raw := step_JALR c8 .x0 .x1 0#12 (by rw [hc8_code', hc7_code, hc8_pc]; exact hcode30) (by rw [hc8_x1]; rfl)
              simp only [MachineState.setReg_x0] at hc30_raw
              obtain ⟨c9, hc30, hc9_pc', _, hc9_mem', hc9_cost, hc9_reg⟩ := mk_step_pc hc30_raw
              have hrun_guards : stepN 13 g0 = some c0 := by
                rw [stepN_cons 12 g0 g1 hg9, stepN_cons 11 g1 g2 hg10, stepN_cons 10 g2 g3 hg11, stepN_cons 9 g3 g4 hg12,
                    stepN_cons 8 g4 g5 hg13, stepN_cons 7 g5 g6 hg14, stepN_cons 6 g6 g7 hg15, stepN_cons 5 g7 g8 hg16,
                    stepN_cons 4 g8 g9 hg17, stepN_cons 3 g9 g10 hg18, stepN_cons 2 g10 g11 hg19, stepN_cons 1 g11 g12 hg20,
                    stepN_cons 0 g12 c0 hg21, stepN_zero]
              have hrun_commit : stepN 9 c0 = some c9 := by
                rw [stepN_cons 8 c0 c1 hc22, stepN_cons 7 c1 c2 hc23, stepN_cons 6 c2 c3 hc24, stepN_cons 5 c3 c4 hc25,
                    stepN_cons 4 c4 c5 hc26, stepN_cons 3 c5 c6 hc27, stepN_cons 2 c6 c7 hc28, stepN_cons 1 c7 c8 hc29,
                    stepN_cons 0 c8 c9 hc30, stepN_zero]
              have hx12_c9 : c9.getReg .x12 = 0#64 := by simp only [hc9_reg, hc8_reg, ↓reduceIte]; rfl
              have hne_sd_n : src.toNat ≠ dst.toNat := fun h => hne_sd (BitVec.eq_of_toNat_eq h)
              have hcur1_dst : (bal.set src.toNat (bal.getD src.toNat 0#64 - amt)).getD dst.toNat 0#64 = bal.getD dst.toNat 0#64 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; omega), Option.getD_some,
                    List.getElem_set_ne hne_sd_n, ← hget_dst]
              have hout_c9 : readOutWordsAt OUT_BASE c9.mem {accounts} =
                  (bal.set src.toNat (bal.getD src.toNat 0#64 - amt)).set dst.toNat (bal.getD dst.toNat 0#64 + amt) := by
                apply List.ext_getElem
                · simp [readOutWordsAt_length, hlen]
                · intro j hj1 hj2
                  have hj_lt : j < {accounts} := by simp [readOutWordsAt_length] at hj1; exact hj1
                  rw [readOutWordsAt_getElem OUT_BASE c9.mem {accounts} j hj_lt, hc9_mem', hc8_mem', hc7_mem', hc6_mem', hc5_mem]
                  by_cases hjd : j = dst.toNat
                  · subst hjd; rw [readDword_writeDword_same, List.getElem_set_self]
                  · rw [write_out_preserves_out_ne _ dst.toNat j _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega) (Ne.symm hjd),
                        List.getElem_set_ne (Ne.symm hjd)]
                    by_cases hjs : j = src.toNat
                    · subst hjs; rw [readDword_writeDword_same, List.getElem_set_self]
                    · rw [write_out_preserves_out_ne _ src.toNat j _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega) (Ne.symm hjs),
                          List.getElem_set_ne (Ne.symm hjs)]; exact hg0_out j (by omega)
              refine ⟨((4 + st_c) + 13) + 9, c9, stepN_trans (stepN_trans hrun_g0 hrun_guards) hrun_commit,
                by rw [hc9_pc', hc8_x1]; rfl, ?_, by rw [hx12_c9]; decide,
                ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
              · rw [hc9_cost, hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost, hc0_cost, hg12_cost, hg11_cost, hg10_cost, hg9_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
                obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_c9, hx12_c9]
                left
                refine ⟨⟨?_, fun _ h => (by cases h), Nat.le_refl _⟩,
                  by simp only [hc9_reg, hc8_reg, hc7_reg, hc6_reg, reduceCtorEq, ↓reduceIte]; rfl,
                  ?_, rfl, by simp only [hc9_reg, hc8_reg, hc7_reg, reduceCtorEq, ↓reduceIte]; rfl⟩
                · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero]
                    unfold BitVec.ult; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha]; exact decide_eq_true hsrc
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero]
                    unfold BitVec.ult; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha]; exact decide_eq_true hdst
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero]; simp [bne_iff_ne, hne_sd]
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hsrc, ↓reduceIte, Nat.zero_add]
                    exact (ult_false_iff_ule _ _).mp hbal_ok
                  · simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hdst, ↓reduceIte, Nat.zero_add]
                    exact (ult_false_iff_ule _ _).mp hovf
                · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalArith, EvalEnv.ofMachine,
                    readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hsrc, hdst, ↓reduceIte, Nat.zero_add, hcur1_dst]
            | true =>
              rw [hg12_x31, hg12_x30, hovf] at hg21_raw; simp only [↓reduceIte] at hg21_raw
              obtain ⟨r0, hg21, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg21_raw
              obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
                hrej r0 (by rw [hr0_code', hg12_code]) (by rw [hr0_pc', hg12_pc]; rfl)
                  (by simp only [hr0_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                  (fun j hj => by rw [hr0_mem', hg12_mem]; exact hg0_out j hj)
              have hrun_13 : stepN 13 g0 = some r0 := by
                rw [stepN_cons 12 g0 g1 hg9, stepN_cons 11 g1 g2 hg10, stepN_cons 10 g2 g3 hg11, stepN_cons 9 g3 g4 hg12,
                    stepN_cons 8 g4 g5 hg13, stepN_cons 7 g5 g6 hg14, stepN_cons 6 g6 g7 hg15, stepN_cons 5 g7 g8 hg16,
                    stepN_cons 4 g8 g9 hg17, stepN_cons 3 g9 g10 hg18, stepN_cons 2 g10 g11 hg19, stepN_cons 1 g11 g12 hg20,
                    stepN_cons 0 g12 r0 hg21, stepN_zero]
              refine ⟨((4 + st_c) + 13) + 4, s_fin, stepN_trans (stepN_trans hrun_g0 hrun_13) hrun_rej, hfin_pc, ?_, by rw [hfin_x12]; decide,
                ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
              · rw [hfin_cost, hr0_cost, hg12_cost, hg11_cost, hg10_cost, hg9_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
                obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
                right; refine ⟨?_, rfl⟩
                rintro ⟨hreq, _, _⟩
                have h5 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
                simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hdst, ↓reduceIte, Nat.zero_add] at h5
                have hf := (ult_false_iff_ule _ _).mpr h5; rw [hovf] at hf; exact Bool.noConfusion hf
          | true =>
            rw [hg7_x29, hg7_x15, hbal_ok] at hg16_raw; simp only [↓reduceIte] at hg16_raw
            obtain ⟨r0, hg16, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg16_raw
            obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
              hrej r0 (by rw [hr0_code', hg7_code]) (by rw [hr0_pc', hg7_pc]; rfl)
                (by simp only [hr0_reg, hg7_reg, hg6_reg, hg5_reg, reduceCtorEq, ↓reduceIte]; rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                (fun j hj => by rw [hr0_mem', hg7_mem]; exact hg0_out j hj)
            have hrun_8 : stepN 8 g0 = some r0 := by
              rw [stepN_cons 7 g0 g1 hg9, stepN_cons 6 g1 g2 hg10, stepN_cons 5 g2 g3 hg11, stepN_cons 4 g3 g4 hg12,
                  stepN_cons 3 g4 g5 hg13, stepN_cons 2 g5 g6 hg14, stepN_cons 1 g6 g7 hg15, stepN_cons 0 g7 r0 hg16, stepN_zero]
            refine ⟨((4 + st_c) + 8) + 4, s_fin, stepN_trans (stepN_trans hrun_g0 hrun_8) hrun_rej, hfin_pc, ?_, by rw [hfin_x12]; decide,
              ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
            · rw [hfin_cost, hr0_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
              obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
            · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
              right; refine ⟨?_, rfl⟩
              rintro ⟨hreq, _, _⟩
              have h4 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
              simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, hsrc, ↓reduceIte, Nat.zero_add] at h4
              have hf := (ult_false_iff_ule _ _).mpr h4; rw [hbal_ok] at hf; exact Bool.noConfusion hf
        · have heq_sd' : src = dst := Classical.byContradiction hne_sd
          have heq_sd : (g3.getReg .x13 == g3.getReg .x14) = true := by rw [hg3_reg, hg3_reg, hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x13, hg0_x14, heq_sd']; simp
          rw [heq_sd] at hg12_raw; simp only [↓reduceIte] at hg12_raw
          obtain ⟨r0, hg12, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg12_raw
          obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
            hrej r0 (by rw [hr0_code', hg3_code]) (by rw [hr0_pc', hg3_pc]; rfl) (by rw [hr0_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
              (fun j hj => by rw [hr0_mem', hg3_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
          refine ⟨((4 + st_c) + 4) + 4, s_fin,
            stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 3 g0 g1 hg9, stepN_cons 2 g1 g2 hg10, stepN_cons 1 g2 g3 hg11, stepN_cons 0 g3 r0 hg12, stepN_zero])) hrun_rej,
            hfin_pc, ?_, by rw [hfin_x12]; decide,
            ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
          · rw [hfin_cost, hr0_cost, hg3_cost, hg2_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
            right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
            have h3 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero, heq_sd', bne_self_eq_false] at h3
            exact Bool.noConfusion h3
      · rw [hult_dst, decide_eq_false hdst] at hg11_raw; simp only [Bool.not_false, ↓reduceIte] at hg11_raw
        obtain ⟨r0, hg11, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg11_raw
        obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
          hrej r0 (by rw [hr0_code', hg2_code]) (by rw [hr0_pc', hg2_pc]; rfl) (by rw [hr0_reg, hg2_reg, hg1_reg, hg0_x1])
            (fun j hj => by rw [hr0_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
        refine ⟨((4 + st_c) + 3) + 4, s_fin,
          stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 2 g0 g1 hg9, stepN_cons 1 g1 g2 hg10, stepN_cons 0 g2 r0 hg11, stepN_zero])) hrun_rej,
          hfin_pc, ?_, by rw [hfin_x12]; decide,
          ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
        · rw [hfin_cost, hr0_cost, hg2_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
        · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
          right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
          have h2 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero] at h2
          unfold BitVec.ult at h2; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha] at h2; exact hdst (of_decide_eq_true h2)
    · rw [hult_src, decide_eq_false hsrc] at hg10_raw; simp only [Bool.not_false, ↓reduceIte] at hg10_raw
      obtain ⟨r0, hg10, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg10_raw
      obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
        hrej r0 (by rw [hr0_code', hg1_code]) (by rw [hr0_pc', hg1_pc]; rfl) (by rw [hr0_reg, hg1_reg, hg0_x1])
          (fun j hj => by rw [hr0_mem', hg1_mem']; exact hg0_out j hj)
      refine ⟨((4 + st_c) + 2) + 4, s_fin,
        stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 1 g0 g1 hg9, stepN_cons 0 g1 r0 hg10, stepN_zero])) hrun_rej,
        hfin_pc, ?_, by rw [hfin_x12]; decide,
        ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
      · rw [hfin_cost, hr0_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
      · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame, machineStateLen,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
        right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
        have h1 := hreq _ (List.mem_cons_self ..); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero] at h1
        unfold BitVec.ult at h1; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha] at h1; exact hsrc (of_decide_eq_true h1)
  · have hcmd0_n : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd0 (BitVec.eq_of_toNat_eq h.symm))
    have hne0 : (g0.getReg .x12 != g0.getReg .x0) = true := by rw [hg0_x12]; simp [bne_iff_ne, hcmd0]
    rw [hne0] at hg9_raw; simp only [↓reduceIte] at hg9_raw
    obtain ⟨r0, hg9, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg9_raw
    obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
      hrej r0 (by rw [hr0_code', hg0_code]) (by rw [hr0_pc', hg0_pc]; rfl) (by rw [hr0_reg, hg0_x1])
        (fun j hj => by rw [hr0_mem']; exact hg0_out j hj)
    refine ⟨((4 + st_c) + 1) + 4, s_fin, stepN_trans (stepN_trans hrun_g0 (by rw [stepN_one]; exact hg9)) hrun_rej, hfin_pc, ?_, by rw [hfin_x12]; decide,
      ledger_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
    · rw [hfin_cost, hr0_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
    · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, standardFrame, machineStateLen,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]; rfl
{machine_budget_thm(spec)}
theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} := by
  change NonVacuous (.machine specD)
  have hinit_dom : machineDomain specD (machineInitState specD) :=
    ledger_domain_of_len _ (machineInitState_length specD)
  have hreach0 : ReachableFromInit specD (machineInitState specD) :=
    ReachableFromInit.init hinit_dom
  let outA := denoteMachineDetStep specD {init_st_lean} 0#64 0#64 1#64 0#64
  let outR := denoteMachineDetStep specD {init_st_lean} 0#64 0#64 0#64 0#64
  have hstepA := denoteMachineDetStep_valid specD {init_st_lean} 0#64 0#64 1#64 0#64
  have hstepR := denoteMachineDetStep_valid specD {init_st_lean} 0#64 0#64 0#64 0#64
  have hdom0 : machineDomain specD {init_st_lean} := ledger_domain_of_len _ rfl
  refine ⟨?_, hinit_dom, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, fun h hh => ?_⟩
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    exact ⟨⟨{init_st_lean}, 0#64, 1#64, 0#64, outA, hdom0, hstepA, rfl⟩,
      fun _ => ⟨{init_st_lean}, 0#64, 0#64, 0#64, outR, hdom0, hstepR, rfl⟩,
      machineHandler_forbidden_of_accept specD _ {init_st_lean} 0#64 1#64 0#64 outA hdom0 hstepA rfl⟩
  · intro h hh
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    exact ⟨⟨{init_st_lean}, 0#64, 1#64, 0#64, outA, hreach0, hstepA, rfl, ledger_domain_of_len _ rfl, by decide⟩,
      fun _ => ⟨{init_st_lean}, 0#64, 0#64, 0#64, outR, hreach0, hstepR, rfl, ledger_domain_of_len _ rfl, by decide⟩⟩
"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 12: rate_limiter (v2 custom stateful machine, 28 words, x12 = 0)
# ---------------------------------------------------------------------------

def compile_rate_limiter(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    cap = int(spec.task_param)
    assert 1 <= cap <= 2047
    words = [
        LD(5, 10, 0),       # 0  (pc+0):   tokens = *IN_BASE
        LD(6, 10, 8),       # 1  (pc+4):   last_tick = *(IN_BASE + 8)
        ADDI(7, 0, cap),    # 2  (pc+8):   cap
        BLTU(13, 6, 76),    # 3  (pc+12):  if now < last_tick goto reject (pc+88, w22)
        ADDI(28, 0, 1),     # 4  (pc+16):  1
        BLTU(28, 12, 68),   # 5  (pc+20):  if 1 < cmd goto reject (pc+88, w22)
        SUB(28, 13, 6),     # 6  (pc+24):  elapsed = now - last_tick
        SUB(30, 7, 5),      # 7  (pc+28):  room = cap - tokens
        BLTU(28, 30, 12),   # 8  (pc+32):  if elapsed < room goto add_tok (pc+44, w11)
        ADDI(29, 7, 0),     # 9  (pc+36):  avail = cap
        JAL(0, 8),          # 10 (pc+40):  goto dispatch (pc+48, w12)
        ADD(29, 5, 28),     # 11 (pc+44):  avail = tokens + elapsed
        # === dispatch (w12, pc+48) ===
        BNE(12, 0, 16),     # 12 (pc+48):  if cmd != 0 (refill) goto commit (pc+64, w16)
        # === consume (cmd == 0) ===
        BEQ(14, 0, 36),     # 13 (pc+52):  if cost == 0 goto reject (pc+88, w22)
        BLTU(29, 14, 32),   # 14 (pc+56):  if avail < cost goto reject (pc+88, w22)
        SUB(29, 29, 14),    # 15 (pc+60):  new_tokens = avail - cost
        # === commit (w16, pc+64) ===
        SD(16, 29, 0),      # 16 (pc+64):  OUT_BASE[0] = new_tokens
        SD(16, 13, 8),      # 17 (pc+68):  OUT_BASE[1] = now
        ADDI(10, 0, 0),     # 18 (pc+72):  status = 0
        ADDI(11, 29, 0),    # 19 (pc+76):  reply = new_tokens
        ADDI(12, 0, 0),     # 20 (pc+80):  effect_count = 0
        JALR(0, 1, 0),      # 21 (pc+84):  ret
        # === reject (w22, pc+88) ===
        SD(16, 5, 0),       # 22 (pc+88):  OUT_BASE[0] = tokens
        SD(16, 6, 8),       # 23 (pc+92):  OUT_BASE[1] = last_tick
        ADDI(10, 0, 1),     # 24 (pc+96):  status = 1
        ADDI(11, 0, 0),     # 25 (pc+100): reply = 0
        ADDI(12, 0, 0),     # 26 (pc+104): effect_count = 0
        JALR(0, 1, 0),      # 27 (pc+108): ret
    ]
    cost = CostBound.linear(0, 9, 0, 4, 0, 8, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}
private theorem rl_readOut2 (m : Word → BitVec 8) (v0 v1 : Word) :
    readOutWordsAt OUT_BASE (writeDword (writeDword m OUT_BASE v0) (OUT_BASE + 8#64) v1) 2 = [v0, v1] := by
  apply List.ext_getElem
  · simp [readOutWordsAt_length]
  · intro j hj1 _
    have hj2 : j = 0 ∨ j = 1 := by simp [readOutWordsAt_length] at hj1; omega
    rcases hj2 with rfl | rfl
    · rw [readOutWordsAt_getElem OUT_BASE _ 2 0 (by decide)]
      have h0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := rfl
      rw [h0, readDword_writeDword_disjoint _ _ _ v1 (by decide) (by decide) (Or.inr (by decide)), readDword_writeDword_same]; rfl
    · rw [readOutWordsAt_getElem OUT_BASE _ 2 1 (by decide)]
      have h1 : OUT_BASE + BitVec.ofNat 64 (8 * 1) = OUT_BASE + 8#64 := rfl
      rw [h1, readDword_writeDword_same]; rfl

private def specD : MachineSpecDef := {machine_inner_def(spec)}

private theorem rl_domain_two (t lt : Word) (ht : BitVec.ule t {cap}#64 = true) :
    machineDomain specD [t, lt] := by
  refine ⟨rfl, by decide, by decide, fun inv hinv => ?_⟩
  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hinv; subst hinv
  simp only [specD, evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero]
  exact ht

private theorem rl_avail_le_cap (tok now lt : Word) (htok : BitVec.ule tok {cap}#64 = true) :
    let avail := if BitVec.ule ({cap}#64 - tok) (now - lt) then {cap}#64 else tok + (now - lt)
    BitVec.ule avail {cap}#64 = true := by
  dsimp only
  have hcap_n : ({cap}#64 : Word).toNat = {cap} := rfl
  have htok_le : tok.toNat ≤ {cap} := by simp only [BitVec.ule, hcap_n, decide_eq_true_eq] at htok; exact htok
  by_cases hsat : BitVec.ule ({cap}#64 - tok) (now - lt) = true
  · simp only [hsat, ↓reduceIte]; decide
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte]
    have hlt : (now - lt).toNat < ({cap}#64 - tok).toNat := by simp only [BitVec.ule, decide_eq_true_eq] at hsat; omega
    have hroom : ({cap}#64 - tok).toNat = {cap} - tok.toNat := by
      rw [BitVec.toNat_sub]; have hlt2 := tok.isLt; rw [hcap_n]; omega
    have hsum : (tok + (now - lt)).toNat = tok.toNat + (now - lt).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    unfold BitVec.ule; rw [hsum, hcap_n]; exact decide_eq_true (by omega)

private theorem rl_sub_le_cap (avail cost : Word) (ha : BitVec.ule avail {cap}#64 = true) (hc : BitVec.ule cost avail = true) :
    BitVec.ule (avail - cost) {cap}#64 = true := by
  have hcap_n : ({cap}#64 : Word).toNat = {cap} := rfl
  have ha_le : avail.toNat ≤ {cap} := by simp only [BitVec.ule, hcap_n, decide_eq_true_eq] at ha; exact ha
  have hc_le : cost.toNat ≤ avail.toNat := by simp only [BitVec.ule, decide_eq_true_eq] at hc; exact hc
  have hsub : (avail - cost).toNat = avail.toNat - cost.toNat := by rw [BitVec.toNat_sub]; have := avail.isLt; omega
  unfold BitVec.ule; rw [hsub, hcap_n]; exact decide_eq_true (by omega)

private theorem ult_false_iff_ule (a b : Word) :
    BitVec.ult a b = false ↔ BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq]; omega

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  change TotalCorrect (.machine specD) candidateWords candidateCostBound
  apply totalCorrectAtFrame_machine_of_noSeed (by decide) (by decide) (by decide) candidateWords_noSeed
  intro st cmd now cost a2 hdom
  rcases hdom with ⟨hlen, _, _, hinvs⟩
  simp only [specD, machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlen
  cases st with
  | nil => simp at hlen
  | cons tok r1 =>
    cases r1 with
    | nil => simp at hlen
    | cons lt r2 =>
      cases r2 with
      | cons _ _ => simp at hlen
      | nil =>
        have htok_inv : BitVec.ule tok {cap}#64 = true := by
          have hi := hinvs (.cmp .le (.state 0 (.lit 0#64)) (.lit {cap}#64)) (by simp [specD])
          simp only [specD, evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_zero] at hi
          exact hi
        have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
        have hcode1  := fetch_at 1  _ (.LD   .x6  .x10 8#12) rfl rfl (by decide)
        have hcode2  := fetch_at 2  _ (.ADDI .x7  .x0  {cap}#12) rfl rfl (by decide)
        have hcode3  := fetch_at 3  _ (.BLTU .x13 .x6  76#13) rfl rfl (by decide)
        have hcode4  := fetch_at 4  _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
        have hcode5  := fetch_at 5  _ (.BLTU .x28 .x12 68#13) rfl rfl (by decide)
        have hcode6  := fetch_at 6  _ (.SUB  .x28 .x13 .x6) rfl rfl (by decide)
        have hcode7  := fetch_at 7  _ (.SUB  .x30 .x7  .x5) rfl rfl (by decide)
        have hcode8  := fetch_at 8  _ (.BLTU .x28 .x30 12#13) rfl rfl (by decide)
        have hcode9  := fetch_at 9  _ (.ADDI .x29 .x7  0#12) rfl rfl (by decide)
        have hcode10 := fetch_at 10 _ (.JAL  .x0  8#21) rfl rfl (by decide)
        have hcode11 := fetch_at 11 _ (.ADD  .x29 .x5  .x28) rfl rfl (by decide)
        have hcode12 := fetch_at 12 _ (.BNE  .x12 .x0  16#13) rfl rfl (by decide)
        have hcode13 := fetch_at 13 _ (.BEQ  .x14 .x0  36#13) rfl rfl (by decide)
        have hcode14 := fetch_at 14 _ (.BLTU .x29 .x14 32#13) rfl rfl (by decide)
        have hcode15 := fetch_at 15 _ (.SUB  .x29 .x29 .x14) rfl rfl (by decide)
        have hcode16 := fetch_at 16 _ (.SD   .x16 .x29 0#12) rfl rfl (by decide)
        have hcode17 := fetch_at 17 _ (.SD   .x16 .x13 8#12) rfl rfl (by decide)
        have hcode18 := fetch_at 18 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
        have hcode19 := fetch_at 19 _ (.ADDI .x11 .x29 0#12) rfl rfl (by decide)
        have hcode20 := fetch_at 20 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
        have hcode21 := fetch_at 21 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        have hcode22 := fetch_at 22 _ (.SD   .x16 .x5  0#12) rfl rfl (by decide)
        have hcode23 := fetch_at 23 _ (.SD   .x16 .x6  8#12) rfl rfl (by decide)
        have hcode24 := fetch_at 24 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
        have hcode25 := fetch_at 25 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
        have hcode26 := fetch_at 26 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
        have hcode27 := fetch_at 27 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        have hcommit : ∀ (s : MachineState) (newTok : Word),
            s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 64#64 →
            s.getReg .x1 = HALT_ADDR → s.getReg .x13 = now → s.getReg .x16 = OUT_BASE → s.getReg .x29 = newTok →
            ∃ sf, stepN 6 s = some sf ∧ sf.pc = HALT_ADDR ∧
              sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = newTok ∧ sf.getReg .x12 = 0#64 ∧
              readOutWordsAt OUT_BASE sf.mem 2 = [newTok, now] ∧
              sf.cost = s.cost + {{ alu := 3, mem := 2, branch := 1, mulDiv := 0 }} := by
          intro s newTok hsc hpc hx1 hx13 hx16 hx29
          obtain ⟨c1, hc1, hc1_pc', hc1_cd', hc1_m', hc1_c, hc1_r⟩ :=
            mk_step_mem (step_SD s .x16 .x29 0#12 (by rw [hsc, hpc]; exact hcode16) (by rw [hx16]; rfl))
          have hc1_pc : c1.pc = CODE_BASE + 68#64 := by rw [hc1_pc', hpc]; rfl
          have hc1_cd : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_cd', hsc]
          obtain ⟨c2, hc2, hc2_pc', hc2_cd', hc2_m', hc2_c, hc2_r⟩ :=
            mk_step_mem (step_SD c1 .x16 .x13 8#12 (by rw [hc1_cd, hc1_pc]; exact hcode17) (by rw [hc1_r, hx16]; rfl))
          have hc2_pc : c2.pc = CODE_BASE + 72#64 := by rw [hc2_pc', hc1_pc]; rfl
          have hc2_cd : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_cd', hc1_cd]
          obtain ⟨c3, hc3, hc3_pc', hc3_cd', hc3_m', hc3_c, hc3_r⟩ :=
            mk_step_reg (by decide) (step_ADDI c2 .x10 .x0 0#12 (by rw [hc2_cd, hc2_pc]; exact hcode18))
          have hc3_pc : c3.pc = CODE_BASE + 76#64 := by rw [hc3_pc', hc2_pc]; rfl
          have hc3_cd : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_cd', hc2_cd]
          obtain ⟨c4, hc4, hc4_pc', hc4_cd', hc4_m', hc4_c, hc4_r⟩ :=
            mk_step_reg (by decide) (step_ADDI c3 .x11 .x29 0#12 (by rw [hc3_cd, hc3_pc]; exact hcode19))
          have hc4_pc : c4.pc = CODE_BASE + 80#64 := by rw [hc4_pc', hc3_pc]; rfl
          have hc4_cd : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_cd', hc3_cd]
          obtain ⟨c5, hc5, hc5_pc', hc5_cd', hc5_m', hc5_c, hc5_r⟩ :=
            mk_step_reg (by decide) (step_ADDI c4 .x12 .x0 0#12 (by rw [hc4_cd, hc4_pc]; exact hcode20))
          have hc5_pc : c5.pc = CODE_BASE + 84#64 := by rw [hc5_pc', hc4_pc]; rfl
          have hc5_x1 : c5.getReg .x1 = HALT_ADDR := by simp [hc5_r, hc4_r, hc3_r, hc2_r, hc1_r, hx1]
          have hc6r := step_JALR c5 .x0 .x1 0#12 (by rw [hc5_cd', hc4_cd, hc5_pc]; exact hcode21) (by rw [hc5_x1]; rfl)
          simp only [MachineState.setReg_x0] at hc6r
          obtain ⟨c6, hc6, hc6_pc', _, hc6_m', hc6_c, hc6_r⟩ := mk_step_pc hc6r
          refine ⟨c6, by rw [stepN_cons 5 s c1 hc1, stepN_cons 4 c1 c2 hc2, stepN_cons 3 c2 c3 hc3, stepN_cons 2 c3 c4 hc4, stepN_cons 1 c4 c5 hc5, stepN_cons 0 c5 c6 hc6, stepN_zero],
            by rw [hc6_pc', hc5_x1]; rfl,
            by simp only [hc6_r, hc5_r, hc4_r, hc3_r, reduceCtorEq, ↓reduceIte]; rfl,
            by simp only [hc6_r, hc5_r, hc4_r, reduceCtorEq, ↓reduceIte]; simp only [hc3_r, hc2_r, hc1_r, reduceCtorEq, ↓reduceIte, hx29, add_zero_imm],
            by simp only [hc6_r, hc5_r, ↓reduceIte]; rfl, ?_, ?_⟩
          · rw [hc6_m', hc5_m', hc4_m', hc3_m', hc2_m', hc1_m', hc1_r, hc1_r, hx16, hx29, hx13]
            have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
            have h8 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + 8#64 := rfl
            rw [h0, h8]; exact rl_readOut2 s.mem newTok now
          · rw [hc6_c, hc5_c, hc4_c, hc3_c, hc2_c, hc1_c, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
        have hrej : ∀ (s : MachineState),
            s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 88#64 →
            s.getReg .x1 = HALT_ADDR → s.getReg .x5 = tok → s.getReg .x6 = lt → s.getReg .x16 = OUT_BASE →
            ∃ sf, stepN 6 s = some sf ∧ sf.pc = HALT_ADDR ∧
              sf.getReg .x10 = 1#64 ∧ sf.getReg .x11 = 0#64 ∧ sf.getReg .x12 = 0#64 ∧
              readOutWordsAt OUT_BASE sf.mem 2 = [tok, lt] ∧
              sf.cost = s.cost + {{ alu := 3, mem := 2, branch := 1, mulDiv := 0 }} := by
          intro s hsc hpc hx1 hx5 hx6 hx16
          obtain ⟨r1, hr1, hr1_pc', hr1_cd', hr1_m', hr1_c, hr1_r⟩ :=
            mk_step_mem (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hcode22) (by rw [hx16]; rfl))
          have hr1_pc : r1.pc = CODE_BASE + 92#64 := by rw [hr1_pc', hpc]; rfl
          have hr1_cd : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_cd', hsc]
          obtain ⟨r2, hr2, hr2_pc', hr2_cd', hr2_m', hr2_c, hr2_r⟩ :=
            mk_step_mem (step_SD r1 .x16 .x6 8#12 (by rw [hr1_cd, hr1_pc]; exact hcode23) (by rw [hr1_r, hx16]; rfl))
          have hr2_pc : r2.pc = CODE_BASE + 96#64 := by rw [hr2_pc', hr1_pc]; rfl
          have hr2_cd : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_cd', hr1_cd]
          obtain ⟨r3, hr3, hr3_pc', hr3_cd', hr3_m', hr3_c, hr3_r⟩ :=
            mk_step_reg (by decide) (step_ADDI r2 .x10 .x0 1#12 (by rw [hr2_cd, hr2_pc]; exact hcode24))
          have hr3_pc : r3.pc = CODE_BASE + 100#64 := by rw [hr3_pc', hr2_pc]; rfl
          have hr3_cd : r3.code = loadWords CODE_BASE candidateWords := by rw [hr3_cd', hr2_cd]
          obtain ⟨r4, hr4, hr4_pc', hr4_cd', hr4_m', hr4_c, hr4_r⟩ :=
            mk_step_reg (by decide) (step_ADDI r3 .x11 .x0 0#12 (by rw [hr3_cd, hr3_pc]; exact hcode25))
          have hr4_pc : r4.pc = CODE_BASE + 104#64 := by rw [hr4_pc', hr3_pc]; rfl
          have hr4_cd : r4.code = loadWords CODE_BASE candidateWords := by rw [hr4_cd', hr3_cd]
          obtain ⟨r5, hr5, hr5_pc', hr5_cd', hr5_m', hr5_c, hr5_r⟩ :=
            mk_step_reg (by decide) (step_ADDI r4 .x12 .x0 0#12 (by rw [hr4_cd, hr4_pc]; exact hcode26))
          have hr5_pc : r5.pc = CODE_BASE + 108#64 := by rw [hr5_pc', hr4_pc]; rfl
          have hr5_x1 : r5.getReg .x1 = HALT_ADDR := by simp [hr5_r, hr4_r, hr3_r, hr2_r, hr1_r, hx1]
          have hr6r := step_JALR r5 .x0 .x1 0#12 (by rw [hr5_cd', hr4_cd, hr5_pc]; exact hcode27) (by rw [hr5_x1]; rfl)
          simp only [MachineState.setReg_x0] at hr6r
          obtain ⟨r6, hr6, hr6_pc', _, hr6_m', hr6_c, hr6_r⟩ := mk_step_pc hr6r
          refine ⟨r6, by rw [stepN_cons 5 s r1 hr1, stepN_cons 4 r1 r2 hr2, stepN_cons 3 r2 r3 hr3, stepN_cons 2 r3 r4 hr4, stepN_cons 1 r4 r5 hr5, stepN_cons 0 r5 r6 hr6, stepN_zero],
            by rw [hr6_pc', hr5_x1]; rfl,
            by simp only [hr6_r, hr5_r, hr4_r, hr3_r, reduceCtorEq, ↓reduceIte]; rfl,
            by simp only [hr6_r, hr5_r, hr4_r, reduceCtorEq, ↓reduceIte]; rfl,
            by simp only [hr6_r, hr5_r, ↓reduceIte]; rfl, ?_, ?_⟩
          · rw [hr6_m', hr5_m', hr4_m', hr3_m', hr2_m', hr1_m', hr1_r, hr1_r, hx16, hx5, hx6]
            have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
            have h8 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + 8#64 := rfl
            rw [h0, h8]; exact rl_readOut2 s.mem tok lt
          · rw [hr6_c, hr5_c, hr4_c, hr3_c, hr2_c, hr1_c, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
        let s0 := initMachineState candidateWords [tok, lt] cmd now cost a2
        obtain ⟨p1, hp0, hp1_pc', hp1_cd', hp1_m', hp1_c, hp1_r⟩ :=
          mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hcode0) (by simp only [s0, initMachineState, initMachineStateAtFrame, initMachineRegsAt, standardFrame, MachineState.getReg]; rfl))
        have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
        have hp1_cd : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_cd']; rfl
        have hp1_x5 : p1.getReg .x5 = tok := by
          rw [hp1_r]; simp only [↓reduceIte, reduceCtorEq, s0, initMachineState, initMachineStateAtFrame, initMachineRegsAt, standardFrame, MachineState.getReg]
          have h0 : IN_BASE + BitVec.signExtend 64 0#12 = IN_BASE + BitVec.ofNat 64 (8 * 0) := rfl
          rw [h0, readDword_initPureMem [tok, lt] 0 (by simp) (by unfold MAX_ARRAY_LEN; simp)]; rfl
        obtain ⟨p2, hp1, hp2_pc', hp2_cd', hp2_m', hp2_c, hp2_r⟩ :=
          mk_step_reg (by decide) (step_LD p1 .x6 .x10 8#12 (by rw [hp1_cd, hp1_pc]; exact hcode1) (by rw [hp1_r]; simp only [reduceCtorEq, ↓reduceIte, s0, initMachineState, initMachineStateAtFrame, initMachineRegsAt, standardFrame, MachineState.getReg]; rfl))
        have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
        have hp2_cd : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_cd', hp1_cd]
        have hp2_x6 : p2.getReg .x6 = lt := by
          rw [hp2_r]; simp only [↓reduceIte]; rw [hp1_m', hp1_r]
          simp only [reduceCtorEq, ↓reduceIte, s0, initMachineState, initMachineStateAtFrame, initMachineRegsAt, standardFrame, MachineState.getReg]
          have h8 : IN_BASE + BitVec.signExtend 64 8#12 = IN_BASE + BitVec.ofNat 64 (8 * 1) := rfl
          rw [h8, readDword_initPureMem [tok, lt] 1 (by simp) (by unfold MAX_ARRAY_LEN; simp)]; rfl
        obtain ⟨p3, hp2, hp3_pc', hp3_cd', hp3_m', hp3_c, hp3_r⟩ :=
          mk_step_reg (by decide) (step_ADDI p2 .x7 .x0 {cap}#12 (by rw [hp2_cd, hp2_pc]; exact hcode2))
        have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
        have hp3_cd : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_cd', hp2_cd]
        have hp3_x5 : p3.getReg .x5 = tok := by simp [hp3_r, hp2_r, hp1_x5]
        have hp3_x6 : p3.getReg .x6 = lt := by simp [hp3_r, hp2_x6]
        have hp3_x7 : p3.getReg .x7 = {cap}#64 := by rw [hp3_r]; rfl
        have hp3_x1 : p3.getReg .x1 = HALT_ADDR := by simp only [hp3_r, hp2_r, hp1_r, reduceCtorEq, ↓reduceIte]; rfl
        have hp3_x12 : p3.getReg .x12 = cmd := by simp only [hp3_r, hp2_r, hp1_r, reduceCtorEq, ↓reduceIte]; rfl
        have hp3_x13 : p3.getReg .x13 = now := by simp only [hp3_r, hp2_r, hp1_r, reduceCtorEq, ↓reduceIte]; rfl
        have hp3_x14 : p3.getReg .x14 = cost := by simp only [hp3_r, hp2_r, hp1_r, reduceCtorEq, ↓reduceIte]; rfl
        have hp3_x16 : p3.getReg .x16 = OUT_BASE := by simp only [hp3_r, hp2_r, hp1_r, reduceCtorEq, ↓reduceIte]; rfl
        have hrun_p3 : stepN 3 s0 = some p3 := by rw [stepN_cons 2 s0 p1 hp0, stepN_cons 1 p1 p2 hp1, stepN_cons 0 p2 p3 hp2, stepN_zero]
        have hp3_cost : p3.cost = {{ alu := 1, mem := 2, branch := 0, mulDiv := 0 }} := by rw [hp3_c, hp2_c, hp1_c]; rfl
        have hp3_br := step_BLTU p3 .x13 .x6 76#13 (by rw [hp3_cd, hp3_pc]; exact hcode3) (by decide) (fun _ => by rw [hp3_pc]; rfl)
        cases hnow : BitVec.ult now lt with
        | true =>
          rw [hp3_x13, hp3_x6, hnow] at hp3_br; simp only [↓reduceIte] at hp3_br
          obtain ⟨p4, hp3, hp4_pc', hp4_cd', _, hp4_c, hp4_r⟩ := mk_step_pc hp3_br
          obtain ⟨sf, hrf, hpf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
            hrej p4 (by rw [hp4_cd', hp3_cd]) (by rw [hp4_pc', hp3_pc]; rfl)
              (by rw [hp4_r, hp3_x1]) (by rw [hp4_r, hp3_x5]) (by rw [hp4_r, hp3_x6]) (by rw [hp4_r, hp3_x16])
          refine ⟨4 + 6, sf, stepN_trans (stepN_trans hrun_p3 (by rw [stepN_one]; exact hp3)) hrf, hpf, ?_, by rw [hx12f]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 2); rw [houtf]; exact rl_domain_two tok lt htok_inv, ?_⟩
          · rw [hcf, hp4_c, hp3_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen]
          · simp only [specD, denoteMachineValid, standardFrame, machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
            by_cases hc0 : cmd.toNat = 0
            · simp only [lookupHandler, hc0, List.find?_cons_of_pos, denoteHandlerStep]; right; refine ⟨?_, rfl⟩
              rintro ⟨hreq, _, _⟩
              have h1 := hreq _ (List.mem_cons_self ..); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_zero, List.getD_cons_succ] at h1
              have hf := (ult_false_iff_ule now lt).mpr h1; rw [hnow] at hf; exact Bool.noConfusion hf
            · have hc0f : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 h.symm)
              by_cases hc1 : cmd.toNat = 1
              · simp only [lookupHandler, hc0f, hc1, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, denoteHandlerStep]; right; refine ⟨?_, rfl⟩
                rintro ⟨hreq, _, _⟩
                have h1 := hreq _ (List.mem_cons_self ..); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_zero, List.getD_cons_succ] at h1
                have hf := (ult_false_iff_ule now lt).mpr h1; rw [hnow] at hf; exact Bool.noConfusion hf
              · have hc1f : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 h.symm)
                simp only [lookupHandler, hc0f, hc1f, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte]; rfl
        | false =>
          have hnow_ge : BitVec.ule lt now = true := (ult_false_iff_ule now lt).mp hnow
          rw [hp3_x13, hp3_x6, hnow] at hp3_br; simp only [Bool.false_eq_true, ↓reduceIte] at hp3_br
          obtain ⟨p4, hp3, hp4_pc', hp4_cd', _, hp4_c, hp4_r⟩ := mk_step_pc hp3_br
          have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
          have hp4_cd : p4.code = loadWords CODE_BASE candidateWords := by rw [hp4_cd', hp3_cd]
          obtain ⟨p5, hp4, hp5_pc', hp5_cd', _, hp5_c, hp5_r⟩ :=
            mk_step_reg (by decide) (step_ADDI p4 .x28 .x0 1#12 (by rw [hp4_cd, hp4_pc]; exact hcode4))
          have hp5_pc : p5.pc = CODE_BASE + 20#64 := by rw [hp5_pc', hp4_pc]; rfl
          have hp5_cd : p5.code = loadWords CODE_BASE candidateWords := by rw [hp5_cd', hp4_cd]
          have hp5_x28 : p5.getReg .x28 = 1#64 := by rw [hp5_r]; rfl
          have hp5_x12 : p5.getReg .x12 = cmd := by simp [hp5_r, hp4_r, hp3_x12]
          have hp5_br := step_BLTU p5 .x28 .x12 68#13 (by rw [hp5_cd, hp5_pc]; exact hcode5) (by decide) (fun _ => by rw [hp5_pc]; rfl)
          have hult_cmd : BitVec.ult 1#64 cmd = decide (1 < cmd.toNat) := rfl
          by_cases hcmd_gt : 1 < cmd.toNat
          · rw [hp5_x28, hp5_x12, hult_cmd, decide_eq_true hcmd_gt] at hp5_br; simp only [↓reduceIte] at hp5_br
            obtain ⟨p6, hp5, hp6_pc', hp6_cd', _, hp6_c, hp6_r⟩ := mk_step_pc hp5_br
            obtain ⟨sf, hrf, hpf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
              hrej p6 (by rw [hp6_cd', hp5_cd]) (by rw [hp6_pc', hp5_pc]; rfl)
                (by simp [hp6_r, hp5_r, hp4_r, hp3_x1]) (by simp [hp6_r, hp5_r, hp4_r, hp3_x5])
                (by simp [hp6_r, hp5_r, hp4_r, hp3_x6]) (by simp [hp6_r, hp5_r, hp4_r, hp3_x16])
            have hc0f : (0 == cmd.toNat) = false := beq_false_of_ne (by omega)
            have hc1f : (1 == cmd.toNat) = false := beq_false_of_ne (by omega)
            refine ⟨(3 + 3) + 6, sf, stepN_trans (stepN_trans hrun_p3 (by rw [stepN_cons 2 p3 p4 hp3, stepN_cons 1 p4 p5 hp4, stepN_cons 0 p5 p6 hp5, stepN_zero])) hrf, hpf, ?_, by rw [hx12f]; decide,
              by change machineDomain specD (readOutWordsAt OUT_BASE _ 2); rw [houtf]; exact rl_domain_two tok lt htok_inv, ?_⟩
            · rw [hcf, hp6_c, hp5_c, hp4_c, hp3_cost]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen]
            · simp only [specD, denoteMachineValid, lookupHandler, hc0f, hc1f, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, standardFrame,
                machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]; rfl
          · rw [hp5_x28, hp5_x12, hult_cmd, decide_eq_false hcmd_gt] at hp5_br; simp only [Bool.false_eq_true, ↓reduceIte] at hp5_br
            obtain ⟨p6, hp5, hp6_pc', hp6_cd', _, hp6_c, hp6_r⟩ := mk_step_pc hp5_br
            have hp6_pc : p6.pc = CODE_BASE + 24#64 := by rw [hp6_pc', hp5_pc]; rfl
            have hp6_cd : p6.code = loadWords CODE_BASE candidateWords := by rw [hp6_cd', hp5_cd]
            obtain ⟨p7, hp6, hp7_pc', hp7_cd', _, hp7_c, hp7_r⟩ :=
              mk_step_reg (by decide) (step_SUB p6 .x28 .x13 .x6 (by rw [hp6_cd, hp6_pc]; exact hcode6))
            have hp7_pc : p7.pc = CODE_BASE + 28#64 := by rw [hp7_pc', hp6_pc]; rfl
            have hp7_cd : p7.code = loadWords CODE_BASE candidateWords := by rw [hp7_cd', hp6_cd]
            have hp7_x28 : p7.getReg .x28 = now - lt := by rw [hp7_r]; simp only [↓reduceIte]; simp [hp6_r, hp5_r, hp4_r, hp3_x13, hp3_x6]
            obtain ⟨p8, hp7, hp8_pc', hp8_cd', _, hp8_c, hp8_r⟩ :=
              mk_step_reg (by decide) (step_SUB p7 .x30 .x7 .x5 (by rw [hp7_cd, hp7_pc]; exact hcode7))
            have hp8_pc : p8.pc = CODE_BASE + 32#64 := by rw [hp8_pc', hp7_pc]; rfl
            have hp8_cd : p8.code = loadWords CODE_BASE candidateWords := by rw [hp8_cd', hp7_cd]
            have hp8_x30 : p8.getReg .x30 = {cap}#64 - tok := by rw [hp8_r]; simp only [↓reduceIte]; simp [hp7_r, hp6_r, hp5_r, hp4_r, hp3_x7, hp3_x5]
            have hp8_x28 : p8.getReg .x28 = now - lt := by simp [hp8_r, hp7_x28]
            have hrun_p8 : stepN (3 + 5) s0 = some p8 := stepN_trans hrun_p3
              (by rw [stepN_cons 4 p3 p4 hp3, stepN_cons 3 p4 p5 hp4, stepN_cons 2 p5 p6 hp5, stepN_cons 1 p6 p7 hp6, stepN_cons 0 p7 p8 hp7, stepN_zero])
            have hp8_cost : p8.cost = {{ alu := 4, mem := 2, branch := 2, mulDiv := 0 }} := by rw [hp8_c, hp7_c, hp6_c, hp5_c, hp4_c, hp3_cost]; rfl
            let avail : Word := if BitVec.ule ({cap}#64 - tok) (now - lt) then {cap}#64 else tok + (now - lt)
            have havail_le : BitVec.ule avail {cap}#64 = true := rl_avail_le_cap tok now lt htok_inv
            have hjoin : ∃ (stj : Nat) (d0 : MachineState), stepN stj p8 = some d0 ∧ d0.pc = CODE_BASE + 48#64 ∧
                d0.code = loadWords CODE_BASE candidateWords ∧ d0.getReg .x1 = HALT_ADDR ∧
                d0.getReg .x5 = tok ∧ d0.getReg .x6 = lt ∧ d0.getReg .x12 = cmd ∧
                d0.getReg .x13 = now ∧ d0.getReg .x14 = cost ∧ d0.getReg .x16 = OUT_BASE ∧
                d0.getReg .x29 = avail ∧ d0.cost.le (p8.cost + {{ alu := 1, mem := 0, branch := 2, mulDiv := 0 }}) := by
              have hbr8 := step_BLTU p8 .x28 .x30 12#13 (by rw [hp8_cd, hp8_pc]; exact hcode8) (by decide) (fun _ => by rw [hp8_pc]; rfl)
              cases hsat : BitVec.ult (now - lt) ({cap}#64 - tok) with
              | false =>
                have hule : BitVec.ule ({cap}#64 - tok) (now - lt) = true := (ult_false_iff_ule _ _).mp hsat
                rw [hp8_x28, hp8_x30, hsat] at hbr8; simp only [Bool.false_eq_true, ↓reduceIte] at hbr8
                obtain ⟨q1, hq1, hq1_pc', hq1_cd', _, hq1_c, hq1_r⟩ := mk_step_pc hbr8
                have hq1_pc : q1.pc = CODE_BASE + 36#64 := by rw [hq1_pc', hp8_pc]; rfl
                have hq1_cd : q1.code = loadWords CODE_BASE candidateWords := by rw [hq1_cd', hp8_cd]
                obtain ⟨q2, hq2, hq2_pc', hq2_cd', _, hq2_c, hq2_r⟩ :=
                  mk_step_reg (by decide) (step_ADDI q1 .x29 .x7 0#12 (by rw [hq1_cd, hq1_pc]; exact hcode9))
                have hq2_pc : q2.pc = CODE_BASE + 40#64 := by rw [hq2_pc', hq1_pc]; rfl
                have hq2_cd : q2.code = loadWords CODE_BASE candidateWords := by rw [hq2_cd', hq1_cd]
                have hq3r := step_JAL q2 .x0 8#21 (by rw [hq2_cd, hq2_pc]; exact hcode10) (by decide) (by rw [hq2_pc]; rfl)
                simp only [MachineState.setReg_x0] at hq3r
                obtain ⟨q3, hq3, hq3_pc', hq3_cd', _, hq3_c, hq3_r⟩ := mk_step_pc hq3r
                refine ⟨3, q3, by rw [stepN_cons 2 p8 q1 hq1, stepN_cons 1 q1 q2 hq2, stepN_cons 0 q2 q3 hq3, stepN_zero],
                  by rw [hq3_pc', hq2_pc]; rfl, by rw [hq3_cd', hq2_cd],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x1],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x5],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x6],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x12],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x13],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x14],
                  by simp [hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x16], ?_,
                  by rw [hq3_c, hq2_c, hq1_c]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
                simp only [avail, hule, ↓reduceIte, hq3_r, hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, reduceCtorEq, hp3_x7, add_zero_imm]
              | true =>
                have hule_f : BitVec.ule ({cap}#64 - tok) (now - lt) = false := by
                  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq, decide_eq_false_iff_not] at hsat ⊢; omega
                rw [hp8_x28, hp8_x30, hsat] at hbr8; simp only [↓reduceIte] at hbr8
                obtain ⟨q1, hq1, hq1_pc', hq1_cd', _, hq1_c, hq1_r⟩ := mk_step_pc hbr8
                have hq1_pc : q1.pc = CODE_BASE + 44#64 := by rw [hq1_pc', hp8_pc]; rfl
                have hq1_cd : q1.code = loadWords CODE_BASE candidateWords := by rw [hq1_cd', hp8_cd]
                obtain ⟨q2, hq2, hq2_pc', hq2_cd', _, hq2_c, hq2_r⟩ :=
                  mk_step_reg (by decide) (step_ADD q1 .x29 .x5 .x28 (by rw [hq1_cd, hq1_pc]; exact hcode11))
                refine ⟨2, q2, by rw [stepN_cons 1 p8 q1 hq1, stepN_cons 0 q1 q2 hq2, stepN_zero],
                  by rw [hq2_pc', hq1_pc]; rfl, by rw [hq2_cd', hq1_cd],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x1],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x5],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x6],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x12],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x13],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x14],
                  by simp [hq2_r, hq1_r, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, hp3_x16], ?_,
                  by rw [hq2_c, hq1_c]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
                simp only [avail, hule_f, Bool.false_eq_true, ↓reduceIte, hq2_r, hq1_r, hp8_x28, hp8_r, hp7_r, hp6_r, hp5_r, hp4_r, reduceCtorEq, hp3_x5]
            obtain ⟨stj, d0, hdj, hd0_pc, hd0_cd, hd0_x1, hd0_x5, hd0_x6, hd0_x12, hd0_x13, hd0_x14, hd0_x16, hd0_x29, hd0_c⟩ := hjoin
            rw [hp8_cost] at hd0_c
            have hrun_d0 : stepN (3 + 5 + stj) s0 = some d0 := stepN_trans hrun_p8 hdj
            have hd0_br := step_BNE d0 .x12 .x0 16#13 (by rw [hd0_cd, hd0_pc]; exact hcode12) (by decide) (fun _ => by rw [hd0_pc]; rfl)
            by_cases hcmd0 : cmd = 0#64
            · have hcmd0_n : cmd.toNat = 0 := by rw [hcmd0]; rfl
              have hne0 : (d0.getReg .x12 != d0.getReg .x0) = false := by rw [hd0_x12, hcmd0]; rfl
              rw [hne0] at hd0_br; simp only [Bool.false_eq_true, ↓reduceIte] at hd0_br
              obtain ⟨d1, hd1, hd1_pc', hd1_cd', _, hd1_c, hd1_r⟩ := mk_step_pc hd0_br
              have hd1_pc : d1.pc = CODE_BASE + 52#64 := by rw [hd1_pc', hd0_pc]; rfl
              have hd1_cd : d1.code = loadWords CODE_BASE candidateWords := by rw [hd1_cd', hd0_cd]
              have hd1_br := step_BEQ d1 .x14 .x0 36#13 (by rw [hd1_cd, hd1_pc]; exact hcode13) (by decide) (fun _ => by rw [hd1_pc]; rfl)
              by_cases hcost0 : cost = 0#64
              · have heq0 : (d1.getReg .x14 == d1.getReg .x0) = true := by rw [hd1_r, hd0_x14, hcost0]; rfl
                rw [heq0] at hd1_br; simp only [↓reduceIte] at hd1_br
                obtain ⟨d2, hd2, hd2_pc', hd2_cd', _, hd2_c, hd2_r⟩ := mk_step_pc hd1_br
                obtain ⟨sf, hrf, hpf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
                  hrej d2 (by rw [hd2_cd', hd1_cd]) (by rw [hd2_pc', hd1_pc]; rfl)
                    (by rw [hd2_r, hd1_r, hd0_x1]) (by rw [hd2_r, hd1_r, hd0_x5]) (by rw [hd2_r, hd1_r, hd0_x6]) (by rw [hd2_r, hd1_r, hd0_x16])
                refine ⟨((3 + 5 + stj) + 2) + 6, sf, stepN_trans (stepN_trans hrun_d0 (by rw [stepN_cons 1 d0 d1 hd1, stepN_cons 0 d1 d2 hd2, stepN_zero])) hrf, hpf, ?_, by rw [hx12f]; decide,
                  by change machineDomain specD (readOutWordsAt OUT_BASE _ 2); rw [houtf]; exact rl_domain_two tok lt htok_inv, ?_⟩
                · rw [hcf, hd2_c, hd1_c]; obtain ⟨ha, hm, hb, hd⟩ := hd0_c
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen] at ha hm hb hd ⊢ <;> omega
                · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame,
                    machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
                  right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
                  have h2 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero, hcost0] at h2
                  exact absurd h2 (by decide)
              · have heq0 : (d1.getReg .x14 == d1.getReg .x0) = false := by rw [hd1_r, hd0_x14]; simp [hcost0]
                rw [heq0] at hd1_br; simp only [Bool.false_eq_true, ↓reduceIte] at hd1_br
                obtain ⟨d2, hd2, hd2_pc', hd2_cd', _, hd2_c, hd2_r⟩ := mk_step_pc hd1_br
                have hd2_pc : d2.pc = CODE_BASE + 56#64 := by rw [hd2_pc', hd1_pc]; rfl
                have hd2_cd : d2.code = loadWords CODE_BASE candidateWords := by rw [hd2_cd', hd1_cd]
                have hd2_br := step_BLTU d2 .x29 .x14 32#13 (by rw [hd2_cd, hd2_pc]; exact hcode14) (by decide) (fun _ => by rw [hd2_pc]; rfl)
                cases hav_lt : BitVec.ult avail cost with
                | true =>
                  rw [hd2_r, hd2_r, hd1_r, hd1_r, hd0_x29, hd0_x14, hav_lt] at hd2_br; simp only [↓reduceIte] at hd2_br
                  obtain ⟨d3, hd3, hd3_pc', hd3_cd', _, hd3_c, hd3_r⟩ := mk_step_pc hd2_br
                  obtain ⟨sf, hrf, hpf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
                    hrej d3 (by rw [hd3_cd', hd2_cd]) (by rw [hd3_pc', hd2_pc]; rfl)
                      (by rw [hd3_r, hd2_r, hd1_r, hd0_x1]) (by rw [hd3_r, hd2_r, hd1_r, hd0_x5]) (by rw [hd3_r, hd2_r, hd1_r, hd0_x6]) (by rw [hd3_r, hd2_r, hd1_r, hd0_x16])
                  refine ⟨((3 + 5 + stj) + 3) + 6, sf, stepN_trans (stepN_trans hrun_d0 (by rw [stepN_cons 2 d0 d1 hd1, stepN_cons 1 d1 d2 hd2, stepN_cons 0 d2 d3 hd3, stepN_zero])) hrf, hpf, ?_, by rw [hx12f]; decide,
                    by change machineDomain specD (readOutWordsAt OUT_BASE _ 2); rw [houtf]; exact rl_domain_two tok lt htok_inv, ?_⟩
                  · rw [hcf, hd3_c, hd2_c, hd1_c]; obtain ⟨ha, hm, hb, hd⟩ := hd0_c
                    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen] at ha hm hb hd ⊢ <;> omega
                  · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame,
                      machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
                    right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
                    have h3 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                    simp only [evalPred, evalExpr, evalPredBool, evalCmp, evalArith, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero] at h3
                    have hf := (ult_false_iff_ule avail cost).mpr h3; rw [hav_lt] at hf; exact Bool.noConfusion hf
                | false =>
                  have hav_ge : BitVec.ule cost avail = true := (ult_false_iff_ule avail cost).mp hav_lt
                  rw [hd2_r, hd2_r, hd1_r, hd1_r, hd0_x29, hd0_x14, hav_lt] at hd2_br; simp only [Bool.false_eq_true, ↓reduceIte] at hd2_br
                  obtain ⟨d3, hd3, hd3_pc', hd3_cd', _, hd3_c, hd3_r⟩ := mk_step_pc hd2_br
                  have hd3_pc : d3.pc = CODE_BASE + 60#64 := by rw [hd3_pc', hd2_pc]; rfl
                  have hd3_cd : d3.code = loadWords CODE_BASE candidateWords := by rw [hd3_cd', hd2_cd]
                  obtain ⟨d4, hd4, hd4_pc', hd4_cd', _, hd4_c, hd4_r⟩ :=
                    mk_step_reg (by decide) (step_SUB d3 .x29 .x29 .x14 (by rw [hd3_cd, hd3_pc]; exact hcode15))
                  have hd4_x29 : d4.getReg .x29 = avail - cost := by rw [hd4_r]; simp only [↓reduceIte, hd3_r, hd2_r, hd1_r, hd0_x29, hd0_x14]
                  obtain ⟨sf, hrf, hpf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
                    hcommit d4 (avail - cost) (by rw [hd4_cd', hd3_cd]) (by rw [hd4_pc', hd3_pc]; rfl)
                      (by simp [hd4_r, hd3_r, hd2_r, hd1_r, hd0_x1]) (by simp [hd4_r, hd3_r, hd2_r, hd1_r, hd0_x13])
                      (by simp [hd4_r, hd3_r, hd2_r, hd1_r, hd0_x16]) hd4_x29
                  refine ⟨((3 + 5 + stj) + 4) + 6, sf, stepN_trans (stepN_trans hrun_d0 (by rw [stepN_cons 3 d0 d1 hd1, stepN_cons 2 d1 d2 hd2, stepN_cons 1 d2 d3 hd3, stepN_cons 0 d3 d4 hd4, stepN_zero])) hrf, hpf, ?_, by rw [hx12f]; decide,
                    by change machineDomain specD (readOutWordsAt OUT_BASE _ 2); rw [houtf]; exact rl_domain_two _ now (rl_sub_le_cap avail cost havail_le hav_ge), ?_⟩
                  · rw [hcf, hd4_c, hd3_c, hd2_c, hd1_c]; obtain ⟨ha, hm, hb, hd⟩ := hd0_c
                    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen] at ha hm hb hd ⊢ <;> omega
                  · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, List.find?_cons_of_pos, denoteHandlerStep, standardFrame,
                      machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
                    left
                    refine ⟨⟨?_, fun _ h => (by cases h), Nat.le_refl _⟩, trivial, ?_, rfl, ?_⟩
                    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                      rcases hp with rfl | rfl | rfl
                      · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero]; exact hnow_ge
                      · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero]
                        unfold BitVec.ult; have hpos : 0 < cost.toNat := by
                          have hne : cost.toNat ≠ 0 := fun h => hcost0 (BitVec.eq_of_toNat_eq h); omega
                        exact decide_eq_true hpos
                      · simp only [evalPred, evalExpr, evalPredBool, evalCmp, evalArith, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero]; exact hav_ge
                    · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalPredBool, evalCmp, evalArith, EvalEnv.ofMachine,
                        readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_zero, List.set_cons_succ]; rfl
                    · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalPredBool, evalCmp, evalArith, EvalEnv.ofMachine,
                        readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_zero, List.set_cons_succ]; rfl
            · have hcmd1_n : cmd.toNat = 1 := by
                have hne0 : cmd.toNat ≠ 0 := fun h => hcmd0 (BitVec.eq_of_toNat_eq h); omega
              have hc0f : (0 == cmd.toNat) = false := beq_false_of_ne (by omega)
              have hne0 : (d0.getReg .x12 != d0.getReg .x0) = true := by rw [hd0_x12]; simp [bne_iff_ne, hcmd0]
              rw [hne0] at hd0_br; simp only [↓reduceIte] at hd0_br
              obtain ⟨d1, hd1, hd1_pc', hd1_cd', _, hd1_c, hd1_r⟩ := mk_step_pc hd0_br
              obtain ⟨sf, hrf, hpf, hx10f, hx11f, hx12f, houtf, hcf⟩ :=
                hcommit d1 avail (by rw [hd1_cd', hd0_cd]) (by rw [hd1_pc', hd0_pc]; rfl)
                  (by rw [hd1_r, hd0_x1]) (by rw [hd1_r, hd0_x13]) (by rw [hd1_r, hd0_x16]) (by rw [hd1_r, hd0_x29])
              refine ⟨((3 + 5 + stj) + 1) + 6, sf, stepN_trans (stepN_trans hrun_d0 (by rw [stepN_one]; exact hd1)) hrf, hpf, ?_, by rw [hx12f]; decide,
                by change machineDomain specD (readOutWordsAt OUT_BASE _ 2); rw [houtf]; exact rl_domain_two avail now havail_le, ?_⟩
              · rw [hcf, hd1_c]; obtain ⟨ha, hm, hb, hd⟩ := hd0_c
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen] at ha hm hb hd ⊢ <;> omega
              · simp only [specD, denoteMachineValid, lookupHandler, hc0f, hcmd1_n, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, denoteHandlerStep, standardFrame,
                  machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hx10f, hx11f, hx12f, houtf]
                left
                refine ⟨⟨?_, fun _ h => (by cases h), Nat.le_refl _⟩, trivial, ?_, rfl, ?_⟩
                · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
                  simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero]; exact hnow_ge
                · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalPredBool, evalCmp, evalArith, EvalEnv.ofMachine,
                    readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_zero, List.set_cons_succ]; rfl
                · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalPredBool, evalCmp, evalArith, EvalEnv.ofMachine,
                    readStateField, fieldOffset, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getD_cons_succ, List.getD_cons_zero, List.set_cons_zero, List.set_cons_succ]; rfl
{machine_budget_thm(spec)}
theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} := by
  change NonVacuous (.machine specD)
  have hinit_dom : machineDomain specD [{cap}#64, 0#64] := rl_domain_two _ _ (by decide)
  have hreach0 : ReachableFromInit specD [{cap}#64, 0#64] := ReachableFromInit.init hinit_dom
  let outRef := denoteMachineDetStep specD [{cap}#64, 0#64] 1#64 10#64 0#64 0#64
  have hstepRef := denoteMachineDetStep_valid specD [{cap}#64, 0#64] 1#64 10#64 0#64 0#64
  have hreach1 : ReachableFromInit specD [{cap}#64, 10#64] :=
    @ReachableFromInit.step specD [{cap}#64, 0#64] [{cap}#64, 10#64] 1#64 {cap}#64 (10#64, 0#64, 0#64) [] hreach0
      ⟨rl_domain_two _ _ (by decide), Nat.zero_le _,
        (show denoteMachineValid specD [{cap}#64, 0#64] 1#64 10#64 0#64 0#64
          {{ status := 0#64, reply := {cap}#64, postState := [{cap}#64, 10#64], effects := [] }} from hstepRef)⟩
  let outA0 := denoteMachineDetStep specD [{cap}#64, 0#64] 0#64 0#64 1#64 0#64
  let outR0 := denoteMachineDetStep specD [{cap}#64, 0#64] 0#64 0#64 0#64 0#64
  let outR1 := denoteMachineDetStep specD [{cap}#64, 10#64] 1#64 5#64 0#64 0#64
  have hstepA0 := denoteMachineDetStep_valid specD [{cap}#64, 0#64] 0#64 0#64 1#64 0#64
  have hstepR0 := denoteMachineDetStep_valid specD [{cap}#64, 0#64] 0#64 0#64 0#64 0#64
  have hstepR1 := denoteMachineDetStep_valid specD [{cap}#64, 10#64] 1#64 5#64 0#64 0#64
  refine ⟨?_, hinit_dom, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, fun h hh => ?_⟩
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨[{cap}#64, 0#64], 0#64, 1#64, 0#64, outA0, hinit_dom, hstepA0, rfl⟩,
        fun _ => ⟨[{cap}#64, 0#64], 0#64, 0#64, 0#64, outR0, hinit_dom, hstepR0, rfl⟩,
        machineHandler_forbidden_of_accept specD _ [{cap}#64, 0#64] 0#64 1#64 0#64 outA0 hinit_dom hstepA0 rfl⟩
    · exact ⟨⟨[{cap}#64, 0#64], 10#64, 0#64, 0#64, outRef, hinit_dom, hstepRef, rfl⟩,
        fun _ => ⟨[{cap}#64, 10#64], 5#64, 0#64, 0#64, outR1, rl_domain_two _ _ (by decide), hstepR1, rfl⟩,
        machineHandler_forbidden_of_accept specD _ [{cap}#64, 0#64] 10#64 0#64 0#64 outRef hinit_dom hstepRef rfl⟩
  · intro h hh
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨[{cap}#64, 0#64], 0#64, 1#64, 0#64, outA0, hreach0, hstepA0, rfl, rl_domain_two _ _ (by decide), by decide⟩,
        fun _ => ⟨[{cap}#64, 0#64], 0#64, 0#64, 0#64, outR0, hreach0, hstepR0, rfl, hinit_dom, by decide⟩⟩
    · exact ⟨⟨[{cap}#64, 0#64], 10#64, 0#64, 0#64, outRef, hreach0, hstepRef, rfl, rl_domain_two _ _ (by decide), by decide⟩,
        fun _ => ⟨[{cap}#64, 10#64], 5#64, 0#64, 0#64, outR1, hreach1, hstepR1, rfl, rl_domain_two _ _ (by decide), by decide⟩⟩
"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Family 13: echo_ledger (Phase 2A/2B effectful machine, 60 words)
# ---------------------------------------------------------------------------

def compile_echo_ledger(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    accounts = int(spec.task_param)
    assert 2 <= accounts <= 64
    words = [
        # Copy loop (w0..w8, pc+0..32)
        ADDI(5, 10, 0),     # 0  (pc+0):   src_p = IN_BASE
        ADDI(6, 16, 0),     # 1  (pc+4):   dst_p = OUT_BASE
        SLLI(7, 11, 3),     # 2  (pc+8):   byte_len = accounts * 8
        ADD(7, 10, 7),      # 3  (pc+12):  end_p = IN_BASE + 8 * accounts
        LD(28, 5, 0),       # 4  (pc+16):  tmp = *src_p
        SD(6, 28, 0),       # 5  (pc+20):  *dst_p = tmp
        ADDI(5, 5, 8),      # 6  (pc+24):  src_p += 8
        ADDI(6, 6, 8),      # 7  (pc+28):  dst_p += 8
        BLTU(5, 7, -16),    # 8  (pc+32):  if src_p < end_p goto w4
        # Dispatch & transfer (cmd == 0)
        BNE(12, 0, 132),    # 9  (pc+36):  if cmd != 0 goto chk_balance (pc+168, w42)
        BGEU(13, 11, 184),  # 10 (pc+40):  if src >= accounts goto reject (pc+224, w56)
        BGEU(14, 11, 180),  # 11 (pc+44):  if dst >= accounts goto reject
        BEQ(13, 14, 176),   # 12 (pc+48):  if src == dst goto reject
        BEQ(15, 0, 172),    # 13 (pc+52):  if amt == 0 goto reject
        SLLI(5, 13, 3),     # 14 (pc+56):  off_src = src * 8
        ADD(28, 10, 5),     # 15 (pc+60):  in_src = IN_BASE + off_src
        LD(29, 28, 0),      # 16 (pc+64):  bal_src = *in_src
        BLTU(29, 15, 156),  # 17 (pc+68):  if bal_src < amt goto reject
        SLLI(6, 14, 3),     # 18 (pc+72):  off_dst = dst * 8
        ADD(28, 10, 6),     # 19 (pc+76):  in_dst = IN_BASE + off_dst
        LD(30, 28, 0),      # 20 (pc+80):  bal_dst = *in_dst
        ADD(31, 30, 15),    # 21 (pc+84):  new_dst = bal_dst + amt
        BLTU(31, 30, 136),  # 22 (pc+88):  if new_dst < bal_dst (ovf) goto reject
        SUB(29, 29, 15),    # 23 (pc+92):  new_src = bal_src - amt
        ADD(28, 16, 5),     # 24 (pc+96):  out_src = OUT_BASE + off_src
        SD(28, 29, 0),      # 25 (pc+100): *out_src = new_src
        ADD(28, 16, 6),     # 26 (pc+104): out_dst = OUT_BASE + off_dst
        SD(28, 31, 0),      # 27 (pc+108): *out_dst = new_dst
        # Emit effect 0: tcp_send (0, dst, new_dst, 0)
        SD(17, 0, 0),       # 28 (pc+112)
        SD(17, 14, 8),      # 29 (pc+116)
        SD(17, 31, 16),     # 30 (pc+120)
        SD(17, 0, 24),      # 31 (pc+124)
        # Emit effect 1: set_timer (1, 1000, src, 0)
        ADDI(28, 0, 1),     # 32 (pc+128)
        SD(17, 28, 32),     # 33 (pc+132)
        ADDI(28, 0, 1000),  # 34 (pc+136)
        SD(17, 28, 40),     # 35 (pc+140)
        SD(17, 13, 48),     # 36 (pc+144)
        SD(17, 0, 56),      # 37 (pc+148)
        # Return accept transfer
        ADDI(10, 0, 0),     # 38 (pc+152): status = 0
        ADDI(11, 31, 0),    # 39 (pc+156): reply = new_dst
        ADDI(12, 0, 2),     # 40 (pc+160): effect_count = 2
        JALR(0, 1, 0),      # 41 (pc+164): ret
        # === chk_balance (cmd == 1) (w42, pc+168) ===
        ADDI(28, 0, 1),     # 42 (pc+168): x28 = 1
        BNE(12, 28, 52),    # 43 (pc+172): if cmd != 1 goto reject (pc+224, w56)
        BGEU(13, 11, 48),   # 44 (pc+176): if acct >= accounts goto reject
        SLLI(5, 13, 3),     # 45 (pc+180): off = acct * 8
        ADD(28, 10, 5),     # 46 (pc+184): in_acct = IN_BASE + off
        LD(29, 28, 0),      # 47 (pc+188): bal_acct = *in_acct
        # Emit effect 0: tcp_send (0, acct, bal_acct, 0)
        SD(17, 0, 0),       # 48 (pc+192)
        SD(17, 13, 8),      # 49 (pc+196)
        SD(17, 29, 16),     # 50 (pc+200)
        SD(17, 0, 24),      # 51 (pc+204)
        # Return accept balance
        ADDI(10, 0, 0),     # 52 (pc+208): status = 0
        ADDI(11, 29, 0),    # 53 (pc+212): reply = bal_acct
        ADDI(12, 0, 1),     # 54 (pc+216): effect_count = 1
        JALR(0, 1, 0),      # 55 (pc+220): ret
        # === reject (w56, pc+224) ===
        ADDI(10, 0, 1),     # 56 (pc+224): status = 1
        ADDI(11, 0, 0),     # 57 (pc+228): reply = 0
        ADDI(12, 0, 0),     # 58 (pc+232): effect_count = 0
        JALR(0, 1, 0),      # 59 (pc+236): ret
    ]
    cost = CostBound.linear(2, 17, 2, 12, 1, 8, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    init_words = spec.extra.get("init_words", [0] * accounts)
    init_st_lean = "[" + ", ".join(f"{w}#64" for w in init_words) + "]"
    u64_max = (1 << 64) - 1
    nz_pair: Optional[Tuple[int, int]] = None
    for si in range(accounts):
        if init_words[si] >= 1:
            for di in range(accounts):
                if di != si and init_words[di] < u64_max:
                    nz_pair = (si, di)
                    break
            if nz_pair is not None:
                break
    init_acc = "[" + ", ".join(["10#64"] + ["0#64"] * (accounts - 1)) + "]"
    init_rej = "[" + ", ".join(["0#64"] * accounts) + "]"
    extra_lift_import = "" if nz_pair is not None else "import Wrela.Constitution.Lift\n"
    if nz_pair is not None:
        si, di = nz_pair
        echo_nonvac_block = f"""theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous {spec.lowered_lean} := by
  change NonVacuous (.machine specD)
  have hinit_dom : machineDomain specD (machineInitState specD) :=
    echo_domain_of_len _ (machineInitState_length specD)
  have hreach0 : ReachableFromInit specD (machineInitState specD) :=
    ReachableFromInit.init hinit_dom
  have hdom0 : machineDomain specD {init_st_lean} := echo_domain_of_len _ rfl
  let outA0 := denoteMachineDetStep specD {init_st_lean} 0#64 {si}#64 {di}#64 1#64
  let outR0 := denoteMachineDetStep specD {init_st_lean} 0#64 0#64 0#64 0#64
  let outA1 := denoteMachineDetStep specD {init_st_lean} 1#64 0#64 0#64 0#64
  let outR1 := denoteMachineDetStep specD {init_st_lean} 1#64 {accounts}#64 0#64 0#64
  have hstepA0 := denoteMachineDetStep_valid specD {init_st_lean} 0#64 {si}#64 {di}#64 1#64
  have hstepR0 := denoteMachineDetStep_valid specD {init_st_lean} 0#64 0#64 0#64 0#64
  have hstepA1 := denoteMachineDetStep_valid specD {init_st_lean} 1#64 0#64 0#64 0#64
  have hstepR1 := denoteMachineDetStep_valid specD {init_st_lean} 1#64 {accounts}#64 0#64 0#64
  refine ⟨?_, hinit_dom, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, fun h hh => ?_⟩
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨{init_st_lean}, {si}#64, {di}#64, 1#64, outA0, hdom0, hstepA0, rfl⟩,
        fun _ => ⟨{init_st_lean}, 0#64, 0#64, 0#64, outR0, hdom0, hstepR0, rfl⟩,
        machineHandler_forbidden_of_accept specD _ {init_st_lean} {si}#64 {di}#64 1#64 outA0 hdom0 hstepA0 rfl⟩
    · exact ⟨⟨{init_st_lean}, 0#64, 0#64, 0#64, outA1, hdom0, hstepA1, rfl⟩,
        fun _ => ⟨{init_st_lean}, {accounts}#64, 0#64, 0#64, outR1, hdom0, hstepR1, rfl⟩,
        machineHandler_forbidden_of_accept specD _ {init_st_lean} 0#64 0#64 0#64 outA1 hdom0 hstepA1 rfl⟩
  · intro h hh
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨{init_st_lean}, {si}#64, {di}#64, 1#64, outA0, hreach0, hstepA0, rfl, echo_domain_of_len _ rfl, by decide⟩,
        fun _ => ⟨{init_st_lean}, 0#64, 0#64, 0#64, outR0, hreach0, hstepR0, rfl, echo_domain_of_len _ rfl, by decide⟩⟩
    · exact ⟨⟨{init_st_lean}, 0#64, 0#64, 0#64, outA1, hreach0, hstepA1, rfl, echo_domain_of_len _ rfl, by decide⟩,
        fun _ => ⟨{init_st_lean}, {accounts}#64, 0#64, 0#64, outR1, hreach0, hstepR1, rfl, echo_domain_of_len _ rfl, by decide⟩⟩
"""
    else:
        echo_nonvac_block = f"""/-- Legacy v2 (non-init-reachability) non-vacuity holds on non-zero states. -/
theorem spec_non_vacuous_v2_legacy :
    Wrela.Semantics.machineSpecNonVacuous specD := by
  refine ⟨by decide, by decide, by decide, by decide, fun h hh => ?_⟩
  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · have hacc := machineDet_witness specD {init_acc} 0#64 0#64 1#64 5#64 0#64 (echo_domain_of_len _ rfl) rfl
    obtain ⟨out, hdom, hstep, hok⟩ := hacc
    exact ⟨⟨{init_acc}, 0#64, 1#64, 5#64, out, hdom, hstep, hok⟩,
      fun _ => ⟨{init_rej}, 0#64, 0#64, 0#64, machineDet_witness specD {init_rej} 0#64 0#64 0#64 0#64 1#64 (echo_domain_of_len _ rfl) rfl⟩,
      machineHandler_forbidden_of_accept specD _ {init_acc} 0#64 1#64 5#64 out hdom hstep hok⟩
  · have hacc := machineDet_witness specD {init_acc} 1#64 0#64 0#64 0#64 0#64 (echo_domain_of_len _ rfl) rfl
    obtain ⟨out, hdom, hstep, hok⟩ := hacc
    exact ⟨⟨{init_acc}, 0#64, 0#64, 0#64, out, hdom, hstep, hok⟩,
      fun _ => ⟨{init_rej}, {accounts}#64, 0#64, 0#64, machineDet_witness specD {init_rej} 1#64 {accounts}#64 0#64 0#64 1#64 (echo_domain_of_len _ rfl) rfl⟩,
      machineHandler_forbidden_of_accept specD _ {init_acc} 0#64 0#64 0#64 out hdom hstep hok⟩

/-- With all-zero `initWords` (`machineInitState = {init_rej}`), `transfer` requires
    `amt > 0 ∧ amt ≤ bal[src] = 0`, making `transfer` unreachable from `init` (Garden-of-Eden),
    so hardened `NonVacuous` (`machineSpecNonVacuousInit`) is provably false (`SpecImpossible`). -/
private theorem echo_all_zero_transfer_absurd (a0 a1 a2 : U64) (out : MachineOutput)
    (hval : denoteMachineValid specD {init_rej} 0#64 a0 a1 a2 out)
    (hst0 : out.status = 0#64) : False := by
  have hlu : lookupHandler specD.handlers (0#64 : Word).toNat = some (specD.handlers[0]'(by decide)) := rfl
  unfold denoteMachineValid at hval; rw [hlu] at hval; unfold denoteHandlerStep at hval
  simp only [specD, List.getElem_cons_zero] at hval
  rcases hval with ⟨⟨hreq, _, _⟩, _⟩ | ⟨_, hrej⟩
  · have hlt := hreq _ (List.mem_cons_self ..)
    have hgt := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    have hle := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset,
      List.getElem?_cons_zero, List.getD_cons_zero, List.getD_cons_succ, BitVec.ult, BitVec.ule,
      decide_eq_true_eq] at hlt hgt hle
    have ha0 : a0.toNat < {accounts} := by
      have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; omega
    have hbal0 : ({init_rej} : List U64).getD a0.toNat 0#64 = 0#64 := by
      have hrep : ({init_rej} : List U64) = List.replicate {accounts} 0#64 := rfl
      rw [hrep, List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [ha0]
    simp only [Nat.zero_add, ha0, ↓reduceIte] at hle
    rw [hbal0] at hle
    have h0n : (0#64 : Word).toNat = 0 := rfl
    omega
  · rw [hrej] at hst0; simp [machineReject] at hst0

private theorem echo_all_zero_reachable_inv (st : List U64) (h : ReachableFromInit specD st) :
    st = {init_rej} := by
  induction h with
  | init _ => rfl
  | @step st st' cmd rep args effs _ hstep ih =>
    subst ih
    have hval := hstep.2.2
    by_cases hc0 : cmd.toNat = 0
    · have hcmd0 : cmd = 0#64 := BitVec.eq_of_toNat_eq hc0
      subst hcmd0
      exact absurd (echo_all_zero_transfer_absurd args.1 args.2.1 args.2.2 _ hval rfl) False.elim
    · by_cases hc1 : cmd.toNat = 1
      · have hlu : lookupHandler specD.handlers cmd.toNat = some (specD.handlers[1]'(by decide)) := by rw [hc1]; rfl
        unfold denoteMachineValid at hval; rw [hlu] at hval; unfold denoteHandlerStep at hval
        simp only [specD, List.getElem_cons_succ, List.getElem_cons_zero] at hval
        rcases hval with ⟨_, _, hpost, _, _⟩ | ⟨_, hrej⟩
        · exact hpost
        · have hs := congrArg MachineOutput.status hrej; simp [machineReject] at hs
      · have hb0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 h.symm)
        have hb1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hc1 h.symm)
        have hlu : lookupHandler specD.handlers cmd.toNat = none := by
          unfold lookupHandler; simp [specD, hb0, hb1]
        unfold denoteMachineValid at hval; rw [hlu] at hval
        have hs := congrArg MachineOutput.status hval; simp [machineReject] at hs

theorem spec_impossible_all_zero_init :
    Wrela.Constitution.Lift.SpecImpossible (.machine specD) := by
  right
  intro hnv
  have hmem : specD.handlers[0] ∈ specD.handlers := List.getElem_mem (by decide)
  obtain ⟨⟨st, a0, a1, a2, out, hreach, hval, hst0, _, _⟩, _⟩ := hnv.2.2 _ hmem
  have hstEq := echo_all_zero_reachable_inv st hreach
  subst hstEq
  exact echo_all_zero_transfer_absurd a0 a1 a2 out hval hst0
"""
    if not spec.extra.get("invariants"):
        echo_domain_proof = (
            f"private theorem echo_domain_of_len (st : List Word) (hl : st.length = {accounts}) :\n"
            f"    machineDomain specD st :=\n"
            f"  ⟨hl, by decide, by decide, fun _ hinv => by simp only [specD, List.not_mem_nil] at hinv⟩"
        )
    else:
        echo_domain_proof = (
            f"private theorem echo_domain_of_len (st : List Word) (hl : st.length = {accounts}) :\n"
            f"    machineDomain specD st := by\n"
            f"  refine ⟨hl, by decide, by decide, fun inv hinv => ?_⟩\n"
            f"  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hinv; subst hinv\n"
            f"  simp only [evalPred, evalCmp, beq_self_eq_true]"
        )

    sol = f"""import Wrela.Constitution.Bridge
{extra_lift_import}

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}{COMMON_PURE_HELPERS}{LEDGER_MEM_HELPERS}
private theorem eff_toNat (k : Nat) (hk : k < 4 * MAX_EFFECTS) :
    (EFFECT_BASE + BitVec.ofNat 64 (8 * k)).toNat = EFFECT_BASE.toNat + 8 * k := by
  unfold MAX_EFFECTS at hk; have hb : EFFECT_BASE.toNat = 0x40006000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem write_eff_preserves_out (m : Word → BitVec 8) (ek oj : Nat) (v : Word)
    (hek : ek < 4 * MAX_EFFECTS) (hoj : oj < MAX_ARRAY_LEN) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * ek)) v) (OUT_BASE + BitVec.ofNat 64 (8 * oj)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * oj)) := by
  have h1 := eff_toNat ek hek; have h2 := out_toNat oj (Nat.le_of_lt hoj)
  have hbo : OUT_BASE.toNat = 0x40004000 := rfl; have hbe : EFFECT_BASE.toNat = 0x40006000 := rfl
  unfold MAX_EFFECTS at hek; unfold MAX_ARRAY_LEN at hoj
  exact readDword_writeDword_disjoint m _ _ v (by omega) (by omega) (Or.inr (by omega))

private theorem write_eff_preserves_eff_ne (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 4 * MAX_EFFECTS) (hj : j < 4 * MAX_EFFECTS) (hne : i ≠ j) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) v) (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have h1 := eff_toNat i hi; have h2 := eff_toNat j hj
  have hbe : EFFECT_BASE.toNat = 0x40006000 := rfl
  unfold MAX_EFFECTS at hi hj
  apply readDword_writeDword_disjoint m _ _ v (by omega) (by omega)
  by_cases hlt : i < j
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem readEffects_one_writes (m : Word → BitVec 8) (t a0 a1 a2 : Word) :
    let m1 := writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) t
    let m2 := writeDword m1 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) a0
    let m3 := writeDword m2 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) a1
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) a2
    readEffectsAt EFFECT_BASE m4 1 = [{{ tag := t, arg0 := a0, arg1 := a1, arg2 := a2 }}] := by
  dsimp only; unfold readEffectsAt readEffectAt; simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil]
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have e1 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  rw [e1, e2, e3, e0]
  rw [write_eff_preserves_eff_ne _ 3 0 _ (by decide) (by decide) (by decide),
      write_eff_preserves_eff_ne _ 2 0 _ (by decide) (by decide) (by decide),
      write_eff_preserves_eff_ne _ 1 0 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
  rw [write_eff_preserves_eff_ne _ 3 1 _ (by decide) (by decide) (by decide),
      write_eff_preserves_eff_ne _ 2 1 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
  rw [write_eff_preserves_eff_ne _ 3 2 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
  rw [readDword_writeDword_same]

private theorem readEffects_two_writes (m : Word → BitVec 8) (t0 a00 a01 a02 t1 a10 a11 a12 : Word) :
    let m1 := writeDword m  (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) t0
    let m2 := writeDword m1 (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) a00
    let m3 := writeDword m2 (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) a01
    let m4 := writeDword m3 (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) a02
    let m5 := writeDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * 4)) t1
    let m6 := writeDword m5 (EFFECT_BASE + BitVec.ofNat 64 (8 * 5)) a10
    let m7 := writeDword m6 (EFFECT_BASE + BitVec.ofNat 64 (8 * 6)) a11
    let m8 := writeDword m7 (EFFECT_BASE + BitVec.ofNat 64 (8 * 7)) a12
    readEffectsAt EFFECT_BASE m8 2 = [{{ tag := t0, arg0 := a00, arg1 := a01, arg2 := a02 }}, {{ tag := t1, arg0 := a10, arg1 := a11, arg2 := a12 }}] := by
  dsimp only; unfold readEffectsAt readEffectAt
  have hr2 : List.range 2 = [0, 1] := rfl
  rw [hr2]; simp only [List.map_cons, List.map_nil]
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have e1 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have e4 : EFFECT_BASE + BitVec.ofNat 64 (32 * 1) = EFFECT_BASE + BitVec.ofNat 64 (8 * 4) := rfl
  have e5 : EFFECT_BASE + BitVec.ofNat 64 (32 * 1) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 5) := rfl
  have e6 : EFFECT_BASE + BitVec.ofNat 64 (32 * 1) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 6) := rfl
  have e7 : EFFECT_BASE + BitVec.ofNat 64 (32 * 1) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 7) := rfl
  rw [e1, e2, e3, e0, e5, e6, e7, e4]
  congr 1
  · congr 1
    · rw [write_eff_preserves_eff_ne _ 7 0 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 6 0 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 5 0 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 4 0 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 3 0 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 2 0 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 1 0 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
    · rw [write_eff_preserves_eff_ne _ 7 1 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 6 1 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 5 1 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 4 1 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 3 1 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 2 1 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [write_eff_preserves_eff_ne _ 7 2 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 6 2 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 5 2 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 4 2 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 3 2 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
    · rw [write_eff_preserves_eff_ne _ 7 3 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 6 3 _ (by decide) (by decide) (by decide),
          write_eff_preserves_eff_ne _ 5 3 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 4 3 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
  · congr 1
    · congr 1
      · rw [write_eff_preserves_eff_ne _ 7 4 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 6 4 _ (by decide) (by decide) (by decide),
            write_eff_preserves_eff_ne _ 5 4 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
      · rw [write_eff_preserves_eff_ne _ 7 5 _ (by decide) (by decide) (by decide), write_eff_preserves_eff_ne _ 6 5 _ (by decide) (by decide) (by decide),
            readDword_writeDword_same]
      · rw [write_eff_preserves_eff_ne _ 7 6 _ (by decide) (by decide) (by decide), readDword_writeDword_same]
      · rw [readDword_writeDword_same]

private def specD : MachineSpecDef := {machine_inner_def(spec)}

{echo_domain_proof}

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect {spec.lowered_lean} candidateWords candidateCostBound := by
  change TotalCorrect (.machine specD) candidateWords candidateCostBound
  apply totalCorrectAtFrame_machine_of_noSeed (by decide) (by decide) (by decide) candidateWords_noSeed
  intro bal cmd src dst amt hdom
  rcases hdom with ⟨hlen, _, _, _⟩
  simp only [specD, machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlen
  have hmax : bal.length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
  have hcode0  := fetch_at 0  _ (.ADDI .x5  .x10 0#12) rfl rfl (by decide)
  have hcode1  := fetch_at 1  _ (.ADDI .x6  .x16 0#12) rfl rfl (by decide)
  have hcode2  := fetch_at 2  _ (.SLLI .x7  .x11 3#6)  rfl rfl (by decide)
  have hcode3  := fetch_at 3  _ (.ADD  .x7  .x10 .x7)  rfl rfl (by decide)
  have hcode4  := fetch_at 4  _ (.LD   .x28 .x5  0#12) rfl rfl (by decide)
  have hcode5  := fetch_at 5  _ (.SD   .x6  .x28 0#12) rfl rfl (by decide)
  have hcode6  := fetch_at 6  _ (.ADDI .x5  .x5  8#12) rfl rfl (by decide)
  have hcode7  := fetch_at 7  _ (.ADDI .x6  .x6  8#12) rfl rfl (by decide)
  have hcode8  := fetch_at 8  _ (.BLTU .x5  .x7  (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
  have hcode9  := fetch_at 9  _ (.BNE  .x12 .x0  132#13) rfl rfl (by decide)
  have hcode10 := fetch_at 10 _ (.BGEU .x13 .x11 184#13) rfl rfl (by decide)
  have hcode11 := fetch_at 11 _ (.BGEU .x14 .x11 180#13) rfl rfl (by decide)
  have hcode12 := fetch_at 12 _ (.BEQ  .x13 .x14 176#13) rfl rfl (by decide)
  have hcode13 := fetch_at 13 _ (.BEQ  .x15 .x0  172#13) rfl rfl (by decide)
  have hcode14 := fetch_at 14 _ (.SLLI .x5  .x13 3#6)  rfl rfl (by decide)
  have hcode15 := fetch_at 15 _ (.ADD  .x28 .x10 .x5)  rfl rfl (by decide)
  have hcode16 := fetch_at 16 _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
  have hcode17 := fetch_at 17 _ (.BLTU .x29 .x15 156#13) rfl rfl (by decide)
  have hcode18 := fetch_at 18 _ (.SLLI .x6  .x14 3#6)  rfl rfl (by decide)
  have hcode19 := fetch_at 19 _ (.ADD  .x28 .x10 .x6)  rfl rfl (by decide)
  have hcode20 := fetch_at 20 _ (.LD   .x30 .x28 0#12) rfl rfl (by decide)
  have hcode21 := fetch_at 21 _ (.ADD  .x31 .x30 .x15) rfl rfl (by decide)
  have hcode22 := fetch_at 22 _ (.BLTU .x31 .x30 136#13) rfl rfl (by decide)
  have hcode23 := fetch_at 23 _ (.SUB  .x29 .x29 .x15) rfl rfl (by decide)
  have hcode24 := fetch_at 24 _ (.ADD  .x28 .x16 .x5)  rfl rfl (by decide)
  have hcode25 := fetch_at 25 _ (.SD   .x28 .x29 0#12) rfl rfl (by decide)
  have hcode26 := fetch_at 26 _ (.ADD  .x28 .x16 .x6)  rfl rfl (by decide)
  have hcode27 := fetch_at 27 _ (.SD   .x28 .x31 0#12) rfl rfl (by decide)
  have hcode28 := fetch_at 28 _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
  have hcode29 := fetch_at 29 _ (.SD   .x17 .x14 8#12) rfl rfl (by decide)
  have hcode30 := fetch_at 30 _ (.SD   .x17 .x31 16#12) rfl rfl (by decide)
  have hcode31 := fetch_at 31 _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
  have hcode32 := fetch_at 32 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode33 := fetch_at 33 _ (.SD   .x17 .x28 32#12) rfl rfl (by decide)
  have hcode34 := fetch_at 34 _ (.ADDI .x28 .x0  1000#12) rfl rfl (by decide)
  have hcode35 := fetch_at 35 _ (.SD   .x17 .x28 40#12) rfl rfl (by decide)
  have hcode36 := fetch_at 36 _ (.SD   .x17 .x13 48#12) rfl rfl (by decide)
  have hcode37 := fetch_at 37 _ (.SD   .x17 .x0  56#12) rfl rfl (by decide)
  have hcode38 := fetch_at 38 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode39 := fetch_at 39 _ (.ADDI .x11 .x31 0#12) rfl rfl (by decide)
  have hcode40 := fetch_at 40 _ (.ADDI .x12 .x0  2#12) rfl rfl (by decide)
  have hcode41 := fetch_at 41 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode42 := fetch_at 42 _ (.ADDI .x28 .x0  1#12) rfl rfl (by decide)
  have hcode43 := fetch_at 43 _ (.BNE  .x12 .x28 52#13) rfl rfl (by decide)
  have hcode44 := fetch_at 44 _ (.BGEU .x13 .x11 48#13) rfl rfl (by decide)
  have hcode45 := fetch_at 45 _ (.SLLI .x5  .x13 3#6)  rfl rfl (by decide)
  have hcode46 := fetch_at 46 _ (.ADD  .x28 .x10 .x5)  rfl rfl (by decide)
  have hcode47 := fetch_at 47 _ (.LD   .x29 .x28 0#12) rfl rfl (by decide)
  have hcode48 := fetch_at 48 _ (.SD   .x17 .x0  0#12) rfl rfl (by decide)
  have hcode49 := fetch_at 49 _ (.SD   .x17 .x13 8#12) rfl rfl (by decide)
  have hcode50 := fetch_at 50 _ (.SD   .x17 .x29 16#12) rfl rfl (by decide)
  have hcode51 := fetch_at 51 _ (.SD   .x17 .x0  24#12) rfl rfl (by decide)
  have hcode52 := fetch_at 52 _ (.ADDI .x10 .x0  0#12) rfl rfl (by decide)
  have hcode53 := fetch_at 53 _ (.ADDI .x11 .x29 0#12) rfl rfl (by decide)
  have hcode54 := fetch_at 54 _ (.ADDI .x12 .x0  1#12) rfl rfl (by decide)
  have hcode55 := fetch_at 55 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hcode56 := fetch_at 56 _ (.ADDI .x10 .x0  1#12) rfl rfl (by decide)
  have hcode57 := fetch_at 57 _ (.ADDI .x11 .x0  0#12) rfl rfl (by decide)
  have hcode58 := fetch_at 58 _ (.ADDI .x12 .x0  0#12) rfl rfl (by decide)
  have hcode59 := fetch_at 59 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
  have hrej : ∀ (s : MachineState),
      s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 224#64 → s.getReg .x1 = HALT_ADDR →
      (∀ (j : Nat) (hj : j < bal.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) →
      ∃ s', stepN 4 s = some s' ∧ s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
        readOutWordsAt OUT_BASE s'.mem {accounts} = bal ∧
        s'.cost = s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }} := by
    intro s hsc hpc hx1 hout
    obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI s .x10 .x0 1#12 (by rw [hsc, hpc]; exact hcode56))
    have hr1_pc : r1.pc = CODE_BASE + 228#64 := by rw [hr1_pc', hpc]; rfl
    have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hsc]
    obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r1 .x11 .x0 0#12 (by rw [hr1_code, hr1_pc]; exact hcode57))
    have hr2_pc : r2.pc = CODE_BASE + 232#64 := by rw [hr2_pc', hr1_pc]; rfl
    have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
    obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
      mk_step_reg (by decide) (step_ADDI r2 .x12 .x0 0#12 (by rw [hr2_code, hr2_pc]; exact hcode58))
    have hr3_pc : r3.pc = CODE_BASE + 236#64 := by rw [hr3_pc', hr2_pc]; rfl
    have hr3_x1 : r3.getReg .x1 = HALT_ADDR := by simp [hr3_reg, hr2_reg, hr1_reg, hx1]
    have hr4_raw := step_JALR r3 .x0 .x1 0#12 (by rw [hr3_code', hr2_code, hr3_pc]; exact hcode59) (by rw [hr3_x1]; rfl)
    simp only [MachineState.setReg_x0] at hr4_raw
    obtain ⟨r4, hr4, hr4_pc', _, hr4_mem', hr4_cost, hr4_reg⟩ := mk_step_pc hr4_raw
    refine ⟨r4, by rw [stepN_cons 3 s r1 hr1, stepN_cons 2 r1 r2 hr2, stepN_cons 1 r2 r3 hr3, stepN_cons 0 r3 r4 hr4, stepN_zero],
      by rw [hr4_pc', hr3_x1]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, hr1_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, hr2_reg, reduceCtorEq, ↓reduceIte]; rfl,
      by simp only [hr4_reg, hr3_reg, ↓reduceIte]; rfl, ?_, ?_⟩
    · apply List.ext_getElem
      · simp [readOutWordsAt_length, hlen]
      · intro j hj1 hj2
        have hj_lt : j < {accounts} := by simp [readOutWordsAt_length] at hj1; exact hj1
        rw [readOutWordsAt_getElem OUT_BASE r4.mem {accounts} j hj_lt, hr4_mem', hr3_mem', hr2_mem', hr1_mem']
        exact hout j hj2
    · rw [hr4_cost, hr3_cost, hr2_cost, hr1_cost, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl
  have hcopy : ∀ (rem : Nat) (s : MachineState) (k : Nat)
      (_hsum : k + rem = bal.length) (_h1r : 1 ≤ rem),
      s.code = loadWords CODE_BASE candidateWords → s.pc = CODE_BASE + 16#64 →
      s.getReg .x1 = HALT_ADDR → s.getReg .x10 = IN_BASE → s.getReg .x11 = BitVec.ofNat 64 bal.length →
      s.getReg .x12 = cmd → s.getReg .x13 = src → s.getReg .x14 = dst → s.getReg .x15 = amt →
      s.getReg .x16 = OUT_BASE → s.getReg .x17 = EFFECT_BASE →
      s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * k) → s.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) →
      (∀ (j : Nat) (hj : j < bal.length), readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) →
      (∀ (j : Nat) (hj : j < k), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'(by omega)) →
      ∃ steps s', stepN steps s = some s' ∧ s'.pc = CODE_BASE + 36#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧ s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x10 = IN_BASE ∧ s'.getReg .x11 = BitVec.ofNat 64 bal.length ∧
        s'.getReg .x12 = cmd ∧ s'.getReg .x13 = src ∧ s'.getReg .x14 = dst ∧ s'.getReg .x15 = amt ∧
        s'.getReg .x16 = OUT_BASE ∧ s'.getReg .x17 = EFFECT_BASE ∧
        (∀ (j : Nat) (hj : j < bal.length), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) ∧
        (∀ (j : Nat) (hj : j < bal.length), readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj) ∧
        s'.cost.le (s.cost + {{ alu := 2 * rem, mem := 2 * rem, branch := rem, mulDiv := 0 }}) := by
    intro rem; induction rem with
    | zero => intro _ _ _ h1r; omega
    | succ rem' ih =>
      intro s k hsum _ hsc hpc hx1 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx5 hx6 hx7 hin hout
      have hk_lt : k < bal.length := by omega
      obtain ⟨s1, hs1, hs1_pc', hs1_code', hs1_mem', hs1_cost, hs1_reg⟩ :=
        mk_step_reg (by decide) (step_LD s .x28 .x5 0#12 (by rw [hsc, hpc]; exact hcode4) (by rw [hx5, add_zero_imm]; exact inBase_valid_dword k (by omega)))
      have hs1_pc : s1.pc = CODE_BASE + 20#64 := by rw [hs1_pc', hpc]; rfl
      have hs1_code : s1.code = loadWords CODE_BASE candidateWords := by rw [hs1_code', hsc]
      have hs1_x28 : s1.getReg .x28 = bal[k]'hk_lt := by rw [hs1_reg]; simp only [↓reduceIte, hx5, add_zero_imm]; exact hin k hk_lt
      have hs1_x6 : s1.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * k) := by rw [hs1_reg]; simp [hx6]
      obtain ⟨s2, hs2, hs2_pc', hs2_code', hs2_mem', hs2_cost, hs2_reg⟩ :=
        mk_step_mem (step_SD s1 .x6 .x28 0#12 (by rw [hs1_code, hs1_pc]; exact hcode5) (by rw [hs1_x6, add_zero_imm]; exact outBase_valid_dword k (by omega)))
      have hs2_pc : s2.pc = CODE_BASE + 24#64 := by rw [hs2_pc', hs1_pc]; rfl
      have hs2_code : s2.code = loadWords CODE_BASE candidateWords := by rw [hs2_code', hs1_code]
      have hs2_mem : s2.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (bal[k]'hk_lt) := by rw [hs2_mem', hs1_mem', hs1_x6, hs1_x28, add_zero_imm]
      obtain ⟨s3, hs3, hs3_pc', hs3_code', hs3_mem', hs3_cost, hs3_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s2 .x5 .x5 8#12 (by rw [hs2_code, hs2_pc]; exact hcode6))
      have hs3_pc : s3.pc = CODE_BASE + 28#64 := by rw [hs3_pc', hs2_pc]; rfl
      have hs3_code : s3.code = loadWords CODE_BASE candidateWords := by rw [hs3_code', hs2_code]
      obtain ⟨s4, hs4, hs4_pc', hs4_code', hs4_mem', hs4_cost, hs4_reg⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x6 .x6 8#12 (by rw [hs3_code, hs3_pc]; exact hcode7))
      have hs4_pc : s4.pc = CODE_BASE + 32#64 := by rw [hs4_pc', hs3_pc]; rfl
      have hs4_code : s4.code = loadWords CODE_BASE candidateWords := by rw [hs4_code', hs3_code]
      have hs4_x5 : s4.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        simp only [hs4_reg, hs3_reg, reduceCtorEq, ↓reduceIte]; simp only [hs2_reg, hs1_reg, reduceCtorEq, ↓reduceIte, hx5]; exact ptr_add8 k (by omega)
      have hs4_x6 : s4.getReg .x6 = OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [hs4_reg]; simp only [↓reduceIte]; simp only [hs3_reg, hs2_reg, reduceCtorEq, ↓reduceIte, hs1_x6]; exact out_add8 k (by omega)
      have hs4_x7 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) := by simp [hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx7]
      have hs5_raw := step_BLTU s4 .x5 .x7 (BitVec.ofNat 13 (8192 - 16)) (by rw [hs4_code, hs4_pc]; exact hcode8) (by decide) (fun _ => by rw [hs4_pc]; rfl)
      have hult_br : BitVec.ult (s4.getReg .x5) (s4.getReg .x7) = decide (k + 1 < bal.length) := by
        rw [hs4_x5, hs4_x7]; exact ptr_ult_iff (k + 1) bal.length (by omega) hmax
      obtain ⟨s5, hs5, hs5_pc', hs5_code', hs5_mem', hs5_cost, hs5_reg⟩ := mk_step_pc hs5_raw
      have hrun5 : stepN 5 s = some s5 := by
        rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]
      have hs5_mem : s5.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * k)) (bal[k]'hk_lt) := by rw [hs5_mem', hs4_mem', hs3_mem', hs2_mem]
      have hin1 : ∀ (j : Nat) (hj : j < bal.length), readDword s5.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'hj := by
        intro j hj; rw [hs5_mem, write_out_preserves_in s.mem k j _ (by omega) (by omega)]; exact hin j hj
      have hout1 : ∀ (j : Nat) (hj : j < k + 1), readDword s5.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = bal[j]'(by omega) := by
        intro j hj; rw [hs5_mem]
        by_cases hjk : j < k
        · rw [write_out_preserves_out_ne s.mem k j _ (by omega) (by omega) (by omega)]; exact hout j hjk
        · have hjeq : j = k := by omega
          subst hjeq; exact readDword_writeDword_same _ _ _
      cases rem' with
      | zero =>
        have hnotlt : ¬ (k + 1 < bal.length) := by omega
        refine ⟨5, s5, hrun5, by rw [hs5_pc', hult_br, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hs4_pc]; rfl,
          by rw [hs5_code', hs4_code], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx12], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx14], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx15],
          by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16], by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx17],
          hin1, fun j hj => hout1 j (by omega), by rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega⟩
      | succ rem'' =>
        have hlt_rem : k + 1 < bal.length := by omega
        obtain ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_x11, hend_x12, hend_x13, hend_x14, hend_x15, hend_x16, hend_x17, hend_in, hend_out, hend_cost⟩ :=
          ih s5 (k + 1) (by omega) (by omega) (by rw [hs5_code', hs4_code])
            (by rw [hs5_pc', hult_br, decide_eq_true hlt_rem]; simp only [↓reduceIte, hs4_pc]; rfl)
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx1]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx10])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx11]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx12])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx13]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx14])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx15]) (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx16])
            (by simp [hs5_reg, hs4_reg, hs3_reg, hs2_reg, hs1_reg, hx17])
            (by rw [hs5_reg, hs4_x5]) (by rw [hs5_reg, hs4_x6]) (by rw [hs5_reg, hs4_x7]) hin1 hout1
        refine ⟨5 + st_rest, s_end, stepN_trans hrun5 hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_x11, hend_x12, hend_x13, hend_x14, hend_x15, hend_x16, hend_x17, hend_in, hend_out, ?_⟩
        rw [hs5_cost, hs4_cost, hs3_cost, hs2_cost, hs1_cost] at hend_cost; obtain ⟨ha, hm, hb, hd⟩ := hend_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initMachineState candidateWords bal cmd src dst amt
  obtain ⟨p1, hp0, hp1_pc', hp1_code', hp1_mem', hp1_cost, hp1_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI s0 .x5 .x10 0#12 (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hcode0))
  have hp1_pc : p1.pc = CODE_BASE + 4#64 := by rw [hp1_pc']; rfl
  have hp1_code : p1.code = loadWords CODE_BASE candidateWords := by rw [hp1_code']; rfl
  obtain ⟨p2, hp1, hp2_pc', hp2_code', hp2_mem', hp2_cost, hp2_reg⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x6 .x16 0#12 (by rw [hp1_code, hp1_pc]; exact hcode1))
  have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
  have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
  obtain ⟨p3, hp2, hp3_pc', hp3_code', hp3_mem', hp3_cost, hp3_reg⟩ :=
    mk_step_reg (by decide) (step_SLLI p2 .x7 .x11 3#6 (by rw [hp2_code, hp2_pc]; exact hcode2))
  have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
  have hp3_code : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_code', hp2_code]
  obtain ⟨p4, hp3, hp4_pc', hp4_code', hp4_mem', hp4_cost, hp4_reg⟩ :=
    mk_step_reg (by decide) (step_ADD p3 .x7 .x10 .x7 (by rw [hp3_code, hp3_pc]; exact hcode3))
  have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
  have hp4_x7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * bal.length) := by
    rw [hp4_reg]; simp only [↓reduceIte]
    have h3_x10 : p3.getReg .x10 = IN_BASE := by simp only [hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
    have h3_x7 : p3.getReg .x7 = BitVec.ofNat 64 (8 * bal.length) := by
      rw [hp3_reg]; simp only [↓reduceIte]; have h2_x11 : p2.getReg .x11 = BitVec.ofNat 64 bal.length := by simp only [hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl
      rw [h2_x11]; exact sll3_mul8 bal.length hmax
    rw [h3_x10, h3_x7]
  have hrun_pro : stepN 4 s0 = some p4 := by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1, stepN_cons 1 p2 p3 hp2, stepN_cons 0 p3 p4 hp3, stepN_zero]
  have hp4_cost' : p4.cost = {{ alu := 4, mem := 0, branch := 0, mulDiv := 0 }} := by rw [hp4_cost, hp3_cost, hp2_cost, hp1_cost]; rfl
  obtain ⟨st_c, g0, hrun_c, hg0_pc, hg0_code, hg0_x1, hg0_x10, hg0_x11, hg0_x12, hg0_x13, hg0_x14, hg0_x15, hg0_x16, hg0_x17, hg0_in, hg0_out, hg0_cost⟩ :=
    hcopy bal.length p4 0 (by omega) (by omega) (by rw [hp4_code', hp3_code]) hp4_pc
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      (by simp only [hp4_reg, hp3_reg, hp2_reg, hp1_reg, reduceCtorEq, ↓reduceIte]; rfl)
      hp4_x7 (fun j hj => by rw [hp4_mem', hp3_mem', hp2_mem', hp1_mem']; exact readDword_initPureMem bal j hj hmax) (fun _ hj => by omega)
  have hrun_g0 : stepN (4 + st_c) s0 = some g0 := stepN_trans hrun_pro hrun_c
  rw [hp4_cost'] at hg0_cost
  have hg9_raw := step_BNE g0 .x12 .x0 132#13 (by rw [hg0_code, hg0_pc]; exact hcode9) (by decide) (fun _ => by rw [hg0_pc]; rfl)
  by_cases hcmd0 : cmd = 0#64
  · -- cmd == 0 (transfer)
    have hcmd0_n : cmd.toNat = 0 := by rw [hcmd0]; rfl
    have hne0 : (g0.getReg .x12 != g0.getReg .x0) = false := by rw [hg0_x12, hcmd0]; rfl
    rw [hne0] at hg9_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg9_raw
    obtain ⟨g1, hg9, hg1_pc', hg1_code', hg1_mem', hg1_cost, hg1_reg⟩ := mk_step_pc hg9_raw
    have hg1_pc : g1.pc = CODE_BASE + 40#64 := by rw [hg1_pc', hg0_pc]; rfl
    have hg1_code : g1.code = loadWords CODE_BASE candidateWords := by rw [hg1_code', hg0_code]
    have hult_src : BitVec.ult (g1.getReg .x13) (g1.getReg .x11) = decide (src.toNat < {accounts}) := by
      rw [hg1_reg, hg1_reg, hg0_x13, hg0_x11, hlen]; unfold BitVec.ult; have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl; rw [ha]
    have hg10_raw := step_BGEU g1 .x13 .x11 184#13 (by rw [hg1_code, hg1_pc]; exact hcode10) (by decide) (fun _ => by rw [hg1_pc]; rfl)
    by_cases hsrc : src.toNat < {accounts}
    · rw [hult_src, decide_eq_true hsrc] at hg10_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg10_raw
      obtain ⟨g2, hg10, hg2_pc', hg2_code', hg2_mem', hg2_cost, hg2_reg⟩ := mk_step_pc hg10_raw
      have hg2_pc : g2.pc = CODE_BASE + 44#64 := by rw [hg2_pc', hg1_pc]; rfl
      have hg2_code : g2.code = loadWords CODE_BASE candidateWords := by rw [hg2_code', hg1_code]
      have hult_dst : BitVec.ult (g2.getReg .x14) (g2.getReg .x11) = decide (dst.toNat < {accounts}) := by
        rw [hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x14, hg0_x11, hlen]; unfold BitVec.ult; have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl; rw [ha]
      have hg11_raw := step_BGEU g2 .x14 .x11 180#13 (by rw [hg2_code, hg2_pc]; exact hcode11) (by decide) (fun _ => by rw [hg2_pc]; rfl)
      by_cases hdst : dst.toNat < {accounts}
      · rw [hult_dst, decide_eq_true hdst] at hg11_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg11_raw
        obtain ⟨g3, hg11, hg3_pc', hg3_code', hg3_mem', hg3_cost, hg3_reg⟩ := mk_step_pc hg11_raw
        have hg3_pc : g3.pc = CODE_BASE + 48#64 := by rw [hg3_pc', hg2_pc]; rfl
        have hg3_code : g3.code = loadWords CODE_BASE candidateWords := by rw [hg3_code', hg2_code]
        have hg12_raw := step_BEQ g3 .x13 .x14 176#13 (by rw [hg3_code, hg3_pc]; exact hcode12) (by decide) (fun _ => by rw [hg3_pc]; rfl)
        by_cases hne_sd : src ≠ dst
        · have heq_sd : (g3.getReg .x13 == g3.getReg .x14) = false := by
            rw [hg3_reg, hg3_reg, hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x13, hg0_x14]; simp [hne_sd]
          rw [heq_sd] at hg12_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg12_raw
          obtain ⟨g4, hg12, hg4_pc', hg4_code', hg4_mem', hg4_cost, hg4_reg⟩ := mk_step_pc hg12_raw
          have hg4_pc : g4.pc = CODE_BASE + 52#64 := by rw [hg4_pc', hg3_pc]; rfl
          have hg4_code : g4.code = loadWords CODE_BASE candidateWords := by rw [hg4_code', hg3_code]
          have hg13_raw := step_BEQ g4 .x15 .x0 172#13 (by rw [hg4_code, hg4_pc]; exact hcode13) (by decide) (fun _ => by rw [hg4_pc]; rfl)
          by_cases hamt0 : amt = 0#64
          · have heq_a0 : (g4.getReg .x15 == g4.getReg .x0) = true := by rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x15, hamt0]; rfl
            rw [heq_a0] at hg13_raw; simp only [↓reduceIte] at hg13_raw
            obtain ⟨r0, hg13, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg13_raw
            obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
              hrej r0 (by rw [hr0_code', hg4_code]) (by rw [hr0_pc', hg4_pc]; rfl) (by rw [hr0_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                (fun j hj => by rw [hr0_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
            refine ⟨((4 + st_c) + 5) + 4, s_fin,
              stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 4 g0 g1 hg9, stepN_cons 3 g1 g2 hg10, stepN_cons 2 g2 g3 hg11, stepN_cons 1 g3 g4 hg12, stepN_cons 0 g4 r0 hg13, stepN_zero])) hrun_rej,
              hfin_pc, ?_, by rw [hfin_x12]; decide,
              echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
            · rw [hfin_cost, hr0_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
            · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
                List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
              right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
              have h4 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero, hamt0] at h4
              exact absurd h4 (by decide)
          · have heq_a0 : (g4.getReg .x15 == g4.getReg .x0) = false := by rw [hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x15]; simp [hamt0]
            rw [heq_a0] at hg13_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg13_raw
            obtain ⟨g5, hg13, hg5_pc', hg5_code', hg5_mem', hg5_cost, hg5_reg⟩ := mk_step_pc hg13_raw
            have hg5_pc : g5.pc = CODE_BASE + 56#64 := by rw [hg5_pc', hg4_pc]; rfl
            have hg5_code : g5.code = loadWords CODE_BASE candidateWords := by rw [hg5_code', hg4_code]
            obtain ⟨g6, hg14, hg6_pc', hg6_code', hg6_mem', hg6_cost, hg6_reg⟩ :=
              mk_step_reg (by decide) (step_SLLI g5 .x5 .x13 3#6 (by rw [hg5_code, hg5_pc]; exact hcode14))
            have hg6_pc : g6.pc = CODE_BASE + 60#64 := by rw [hg6_pc', hg5_pc]; rfl
            have hg6_code : g6.code = loadWords CODE_BASE candidateWords := by rw [hg6_code', hg5_code]
            have hg6_x5 : g6.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by
              rw [hg6_reg]; simp only [↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x13]; exact sll3_word_lt src (by unfold MAX_ARRAY_LEN; omega)
            obtain ⟨g7, hg15, hg7_pc', hg7_code', hg7_mem', hg7_cost, hg7_reg⟩ :=
              mk_step_reg (by decide) (step_ADD g6 .x28 .x10 .x5 (by rw [hg6_code, hg6_pc]; exact hcode15))
            have hg7_pc : g7.pc = CODE_BASE + 64#64 := by rw [hg7_pc', hg6_pc]; rfl
            have hg7_code : g7.code = loadWords CODE_BASE candidateWords := by rw [hg7_code', hg6_code]
            have hg7_x28 : g7.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * src.toNat) := by
              rw [hg7_reg]; simp only [↓reduceIte, hg6_x5]; rw [hg6_reg]; simp only [reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x10]
            obtain ⟨g8, hg16, hg8_pc', hg8_code', hg8_mem', hg8_cost, hg8_reg⟩ :=
              mk_step_reg (by decide) (step_LD g7 .x29 .x28 0#12 (by rw [hg7_code, hg7_pc]; exact hcode16) (by rw [hg7_x28, add_zero_imm]; exact inBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)))
            have hg8_pc : g8.pc = CODE_BASE + 68#64 := by rw [hg8_pc', hg7_pc]; rfl
            have hg8_code : g8.code = loadWords CODE_BASE candidateWords := by rw [hg8_code', hg7_code]
            have hg8_mem : g8.mem = g0.mem := by rw [hg8_mem', hg7_mem', hg6_mem', hg5_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem']
            have hget_src : bal.getD src.toNat 0#64 = bal[src.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
            have hg8_x29 : g8.getReg .x29 = bal.getD src.toNat 0#64 := by
              rw [hg8_reg]; simp only [↓reduceIte, hg7_x28, add_zero_imm]; rw [hg7_mem', hg6_mem', hg5_mem', hg4_mem', hg3_mem', hg2_mem', hg1_mem', hg0_in src.toNat (by omega), ← hget_src]
            have hg8_x15 : g8.getReg .x15 = amt := by simp only [hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x15]
            have hg17_raw := step_BLTU g8 .x29 .x15 156#13 (by rw [hg8_code, hg8_pc]; exact hcode17) (by decide) (fun _ => by rw [hg8_pc]; rfl)
            cases hbal_ok : BitVec.ult (bal.getD src.toNat 0#64) amt with
            | false =>
              rw [hg8_x29, hg8_x15, hbal_ok] at hg17_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg17_raw
              obtain ⟨g9, hg17, hg9_pc', hg9_code', hg9_mem', hg9_cost, hg9_reg⟩ := mk_step_pc hg17_raw
              have hg9_pc : g9.pc = CODE_BASE + 72#64 := by rw [hg9_pc', hg8_pc]; rfl
              have hg9_code : g9.code = loadWords CODE_BASE candidateWords := by rw [hg9_code', hg8_code]
              obtain ⟨g10, hg18, hg10_pc', hg10_code', hg10_mem', hg10_cost, hg10_reg⟩ :=
                mk_step_reg (by decide) (step_SLLI g9 .x6 .x14 3#6 (by rw [hg9_code, hg9_pc]; exact hcode18))
              have hg10_pc : g10.pc = CODE_BASE + 76#64 := by rw [hg10_pc', hg9_pc]; rfl
              have hg10_code : g10.code = loadWords CODE_BASE candidateWords := by rw [hg10_code', hg9_code]
              have hg10_x6 : g10.getReg .x6 = BitVec.ofNat 64 (8 * dst.toNat) := by
                rw [hg10_reg]; simp only [↓reduceIte]; simp only [hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x14]
                exact sll3_word_lt dst (by unfold MAX_ARRAY_LEN; omega)
              obtain ⟨g11, hg19, hg11_pc', hg11_code', hg11_mem', hg11_cost, hg11_reg⟩ :=
                mk_step_reg (by decide) (step_ADD g10 .x28 .x10 .x6 (by rw [hg10_code, hg10_pc]; exact hcode19))
              have hg11_pc : g11.pc = CODE_BASE + 80#64 := by rw [hg11_pc', hg10_pc]; rfl
              have hg11_code : g11.code = loadWords CODE_BASE candidateWords := by rw [hg11_code', hg10_code]
              have hg11_x28 : g11.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * dst.toNat) := by
                rw [hg11_reg]; simp only [↓reduceIte, hg10_x6]; simp only [hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x10]
              obtain ⟨g12, hg20, hg12_pc', hg12_code', hg12_mem', hg12_cost, hg12_reg⟩ :=
                mk_step_reg (by decide) (step_LD g11 .x30 .x28 0#12 (by rw [hg11_code, hg11_pc]; exact hcode20) (by rw [hg11_x28, add_zero_imm]; exact inBase_valid_dword dst.toNat (by unfold MAX_ARRAY_LEN; omega)))
              have hg12_pc : g12.pc = CODE_BASE + 84#64 := by rw [hg12_pc', hg11_pc]; rfl
              have hg12_code : g12.code = loadWords CODE_BASE candidateWords := by rw [hg12_code', hg11_code]
              have hget_dst : bal.getD dst.toNat 0#64 = bal[dst.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              have hg12_x30 : g12.getReg .x30 = bal.getD dst.toNat 0#64 := by
                rw [hg12_reg]; simp only [↓reduceIte, hg11_x28, add_zero_imm]; rw [hg11_mem', hg10_mem', hg9_mem', hg8_mem, hg0_in dst.toNat (by omega), ← hget_dst]
              obtain ⟨g13, hg21, hg13_pc', hg13_code', hg13_mem', hg13_cost, hg13_reg⟩ :=
                mk_step_reg (by decide) (step_ADD g12 .x31 .x30 .x15 (by rw [hg12_code, hg12_pc]; exact hcode21))
              have hg13_pc : g13.pc = CODE_BASE + 88#64 := by rw [hg13_pc', hg12_pc]; rfl
              have hg13_code : g13.code = loadWords CODE_BASE candidateWords := by rw [hg13_code', hg12_code]
              have hg13_mem : g13.mem = g0.mem := by rw [hg13_mem', hg12_mem', hg11_mem', hg10_mem', hg9_mem', hg8_mem]
              have hg13_x30 : g13.getReg .x30 = bal.getD dst.toNat 0#64 := by rw [hg13_reg]; simp [hg12_x30]
              have hg13_x31 : g13.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by
                rw [hg13_reg]; simp only [↓reduceIte, hg12_x30]; simp [hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_x15]
              have hg22_raw := step_BLTU g13 .x31 .x30 136#13 (by rw [hg13_code, hg13_pc]; exact hcode22) (by decide) (fun _ => by rw [hg13_pc]; rfl)
              cases hovf : BitVec.ult (bal.getD dst.toNat 0#64 + amt) (bal.getD dst.toNat 0#64) with
              | false =>
                rw [hg13_x31, hg13_x30, hovf] at hg22_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg22_raw
                obtain ⟨c0, hg22, hc0_pc', hc0_code', hc0_mem', hc0_cost, hc0_reg⟩ := mk_step_pc hg22_raw
                have hc0_pc : c0.pc = CODE_BASE + 92#64 := by rw [hc0_pc', hg13_pc]; rfl
                have hc0_code : c0.code = loadWords CODE_BASE candidateWords := by rw [hc0_code', hg13_code]
                have hc0_x1 : c0.getReg .x1 = HALT_ADDR := by simp only [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1]
                have hc0_x5 : c0.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by simp [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_x5]
                have hc0_x6 : c0.getReg .x6 = BitVec.ofNat 64 (8 * dst.toNat) := by simp [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_x6]
                have hc0_x13 : c0.getReg .x13 = src := by simp only [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x13]
                have hc0_x14 : c0.getReg .x14 = dst := by simp only [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x14]
                have hc0_x15 : c0.getReg .x15 = amt := by simp [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_x15]
                have hc0_x16 : c0.getReg .x16 = OUT_BASE := by simp only [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x16]
                have hc0_x17 : c0.getReg .x17 = EFFECT_BASE := by simp only [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x17]
                have hc0_x29 : c0.getReg .x29 = bal.getD src.toNat 0#64 := by simp [hc0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_x29]
                have hc0_x31 : c0.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by rw [hc0_reg, hg13_x31]
                -- State writes (w23..w27)
                obtain ⟨c1, hc23, hc1_pc', hc1_code', hc1_mem', hc1_cost, hc1_reg⟩ := mk_step_reg (by decide) (step_SUB c0 .x29 .x29 .x15 (by rw [hc0_code, hc0_pc]; exact hcode23))
                have hc1_pc : c1.pc = CODE_BASE + 96#64 := by rw [hc1_pc', hc0_pc]; rfl
                have hc1_code : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_code', hc0_code]
                have hc1_x29 : c1.getReg .x29 = bal.getD src.toNat 0#64 - amt := by rw [hc1_reg]; simp only [↓reduceIte, hc0_x29, hc0_x15]
                obtain ⟨c2, hc24, hc2_pc', hc2_code', hc2_mem', hc2_cost, hc2_reg⟩ := mk_step_reg (by decide) (step_ADD c1 .x28 .x16 .x5 (by rw [hc1_code, hc1_pc]; exact hcode24))
                have hc2_pc : c2.pc = CODE_BASE + 100#64 := by rw [hc2_pc', hc1_pc]; rfl
                have hc2_code : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_code', hc1_code]
                have hc2_x28 : c2.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * src.toNat) := by rw [hc2_reg]; simp only [↓reduceIte, hc1_reg, reduceCtorEq, hc0_x16, hc0_x5]
                obtain ⟨c3, hc25, hc3_pc', hc3_code', hc3_mem', hc3_cost, hc3_reg⟩ :=
                  mk_step_mem (step_SD c2 .x28 .x29 0#12 (by rw [hc2_code, hc2_pc]; exact hcode25) (by rw [hc2_x28, add_zero_imm]; exact outBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)))
                have hc3_pc : c3.pc = CODE_BASE + 104#64 := by rw [hc3_pc', hc2_pc]; rfl
                have hc3_code : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_code', hc2_code]
                have hc3_mem : c3.mem = writeDword g0.mem (OUT_BASE + BitVec.ofNat 64 (8 * src.toNat)) (bal.getD src.toNat 0#64 - amt) := by
                  rw [hc3_mem', hc2_mem', hc1_mem', hc0_mem', hg13_mem, hc2_x28, add_zero_imm, hc2_reg]; simp [hc1_x29]
                obtain ⟨c4, hc26, hc4_pc', hc4_code', hc4_mem', hc4_cost, hc4_reg⟩ := mk_step_reg (by decide) (step_ADD c3 .x28 .x16 .x6 (by rw [hc3_code, hc3_pc]; exact hcode26))
                have hc4_pc : c4.pc = CODE_BASE + 108#64 := by rw [hc4_pc', hc3_pc]; rfl
                have hc4_code : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_code', hc3_code]
                have hc4_x28 : c4.getReg .x28 = OUT_BASE + BitVec.ofNat 64 (8 * dst.toNat) := by rw [hc4_reg]; simp only [↓reduceIte, hc3_reg, hc2_reg, hc1_reg, reduceCtorEq, hc0_x16, hc0_x6]
                obtain ⟨c5, hc27, hc5_pc', hc5_code', hc5_mem', hc5_cost, hc5_reg⟩ :=
                  mk_step_mem (step_SD c4 .x28 .x31 0#12 (by rw [hc4_code, hc4_pc]; exact hcode27) (by rw [hc4_x28, add_zero_imm]; exact outBase_valid_dword dst.toNat (by unfold MAX_ARRAY_LEN; omega)))
                have hc5_pc : c5.pc = CODE_BASE + 112#64 := by rw [hc5_pc', hc4_pc]; rfl
                have hc5_code : c5.code = loadWords CODE_BASE candidateWords := by rw [hc5_code', hc4_code]
                have hc5_x17 : c5.getReg .x17 = EFFECT_BASE := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_x17]
                have hc5_x14 : c5.getReg .x14 = dst := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_x14]
                have hc5_x13 : c5.getReg .x13 = src := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_x13]
                have hc5_x31 : c5.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_x31]
                have hc5_x1 : c5.getReg .x1 = HALT_ADDR := by simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_x1]
                have hc5_mem : c5.mem = writeDword (writeDword g0.mem (OUT_BASE + BitVec.ofNat 64 (8 * src.toNat)) (bal.getD src.toNat 0#64 - amt)) (OUT_BASE + BitVec.ofNat 64 (8 * dst.toNat)) (bal.getD dst.toNat 0#64 + amt) := by
                  rw [hc5_mem', hc4_mem', hc3_mem, hc4_x28, add_zero_imm]; simp [hc4_reg, hc3_reg, hc2_reg, hc1_reg, hc0_x31]
                -- Effect writes (w28..w37) & return (w38..w41)
                obtain ⟨e1, he28, he1_pc', he1_cd', he1_m', he1_c, he1_r⟩ := mk_step_mem (step_SD c5 .x17 .x0 0#12 (by rw [hc5_code, hc5_pc]; exact hcode28) (by rw [hc5_x17]; rfl))
                have he1_pc : e1.pc = CODE_BASE + 116#64 := by rw [he1_pc', hc5_pc]; rfl
                have he1_cd : e1.code = loadWords CODE_BASE candidateWords := by rw [he1_cd', hc5_code]
                obtain ⟨e2, he29, he2_pc', he2_cd', he2_m', he2_c, he2_r⟩ := mk_step_mem (step_SD e1 .x17 .x14 8#12 (by rw [he1_cd, he1_pc]; exact hcode29) (by rw [he1_r, hc5_x17]; rfl))
                have he2_pc : e2.pc = CODE_BASE + 120#64 := by rw [he2_pc', he1_pc]; rfl
                have he2_cd : e2.code = loadWords CODE_BASE candidateWords := by rw [he2_cd', he1_cd]
                obtain ⟨e3, he30, he3_pc', he3_cd', he3_m', he3_c, he3_r⟩ := mk_step_mem (step_SD e2 .x17 .x31 16#12 (by rw [he2_cd, he2_pc]; exact hcode30) (by rw [he2_r, he1_r, hc5_x17]; rfl))
                have he3_pc : e3.pc = CODE_BASE + 124#64 := by rw [he3_pc', he2_pc]; rfl
                have he3_cd : e3.code = loadWords CODE_BASE candidateWords := by rw [he3_cd', he2_cd]
                obtain ⟨e4, he31, he4_pc', he4_cd', he4_m', he4_c, he4_r⟩ := mk_step_mem (step_SD e3 .x17 .x0 24#12 (by rw [he3_cd, he3_pc]; exact hcode31) (by rw [he3_r, he2_r, he1_r, hc5_x17]; rfl))
                have he4_pc : e4.pc = CODE_BASE + 128#64 := by rw [he4_pc', he3_pc]; rfl
                have he4_cd : e4.code = loadWords CODE_BASE candidateWords := by rw [he4_cd', he3_cd]
                obtain ⟨e5, he32, he5_pc', he5_cd', he5_m', he5_c, he5_r⟩ := mk_step_reg (by decide) (step_ADDI e4 .x28 .x0 1#12 (by rw [he4_cd, he4_pc]; exact hcode32))
                have he5_pc : e5.pc = CODE_BASE + 132#64 := by rw [he5_pc', he4_pc]; rfl
                have he5_cd : e5.code = loadWords CODE_BASE candidateWords := by rw [he5_cd', he4_cd]
                obtain ⟨e6, he33, he6_pc', he6_cd', he6_m', he6_c, he6_r⟩ := mk_step_mem (step_SD e5 .x17 .x28 32#12 (by rw [he5_cd, he5_pc]; exact hcode33) (by simp [he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]; rfl))
                have he6_pc : e6.pc = CODE_BASE + 136#64 := by rw [he6_pc', he5_pc]; rfl
                have he6_cd : e6.code = loadWords CODE_BASE candidateWords := by rw [he6_cd', he5_cd]
                obtain ⟨e7, he34, he7_pc', he7_cd', he7_m', he7_c, he7_r⟩ := mk_step_reg (by decide) (step_ADDI e6 .x28 .x0 1000#12 (by rw [he6_cd, he6_pc]; exact hcode34))
                have he7_pc : e7.pc = CODE_BASE + 140#64 := by rw [he7_pc', he6_pc]; rfl
                have he7_cd : e7.code = loadWords CODE_BASE candidateWords := by rw [he7_cd', he6_cd]
                obtain ⟨e8, he35, he8_pc', he8_cd', he8_m', he8_c, he8_r⟩ := mk_step_mem (step_SD e7 .x17 .x28 40#12 (by rw [he7_cd, he7_pc]; exact hcode35) (by simp [he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]; rfl))
                have he8_pc : e8.pc = CODE_BASE + 144#64 := by rw [he8_pc', he7_pc]; rfl
                have he8_cd : e8.code = loadWords CODE_BASE candidateWords := by rw [he8_cd', he7_cd]
                obtain ⟨e9, he36, he9_pc', he9_cd', he9_m', he9_c, he9_r⟩ := mk_step_mem (step_SD e8 .x17 .x13 48#12 (by rw [he8_cd, he8_pc]; exact hcode36) (by simp [he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]; rfl))
                have he9_pc : e9.pc = CODE_BASE + 148#64 := by rw [he9_pc', he8_pc]; rfl
                have he9_cd : e9.code = loadWords CODE_BASE candidateWords := by rw [he9_cd', he8_cd]
                obtain ⟨e10, he37, he10_pc', he10_cd', he10_m', he10_c, he10_r⟩ := mk_step_mem (step_SD e9 .x17 .x0 56#12 (by rw [he9_cd, he9_pc]; exact hcode37) (by simp [he9_r, he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]; rfl))
                have he10_pc : e10.pc = CODE_BASE + 152#64 := by rw [he10_pc', he9_pc]; rfl
                have he10_cd : e10.code = loadWords CODE_BASE candidateWords := by rw [he10_cd', he9_cd]
                obtain ⟨e11, he38, he11_pc', he11_cd', he11_m', he11_c, he11_r⟩ := mk_step_reg (by decide) (step_ADDI e10 .x10 .x0 0#12 (by rw [he10_cd, he10_pc]; exact hcode38))
                have he11_pc : e11.pc = CODE_BASE + 156#64 := by rw [he11_pc', he10_pc]; rfl
                have he11_cd : e11.code = loadWords CODE_BASE candidateWords := by rw [he11_cd', he10_cd]
                obtain ⟨e12, he39, he12_pc', he12_cd', he12_m', he12_c, he12_r⟩ := mk_step_reg (by decide) (step_ADDI e11 .x11 .x31 0#12 (by rw [he11_cd, he11_pc]; exact hcode39))
                have he12_pc : e12.pc = CODE_BASE + 160#64 := by rw [he12_pc', he11_pc]; rfl
                have he12_cd : e12.code = loadWords CODE_BASE candidateWords := by rw [he12_cd', he11_cd]
                obtain ⟨e13, he40, he13_pc', he13_cd', he13_m', he13_c, he13_r⟩ := mk_step_reg (by decide) (step_ADDI e12 .x12 .x0 2#12 (by rw [he12_cd, he12_pc]; exact hcode40))
                have he13_pc : e13.pc = CODE_BASE + 164#64 := by rw [he13_pc', he12_pc]; rfl
                have he13_x1 : e13.getReg .x1 = HALT_ADDR := by simp [he13_r, he12_r, he11_r, he10_r, he9_r, he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x1]
                have he41_raw := step_JALR e13 .x0 .x1 0#12 (by rw [he13_cd', he12_cd, he13_pc]; exact hcode41) (by rw [he13_x1]; rfl)
                simp only [MachineState.setReg_x0] at he41_raw
                obtain ⟨e14, he41, he14_pc', _, he14_m', he14_c, he14_r⟩ := mk_step_pc he41_raw
                have hrun_g : stepN 14 g0 = some c0 := by
                  rw [stepN_cons 13 g0 g1 hg9, stepN_cons 12 g1 g2 hg10, stepN_cons 11 g2 g3 hg11, stepN_cons 10 g3 g4 hg12,
                      stepN_cons 9 g4 g5 hg13, stepN_cons 8 g5 g6 hg14, stepN_cons 7 g6 g7 hg15, stepN_cons 6 g7 g8 hg16,
                      stepN_cons 5 g8 g9 hg17, stepN_cons 4 g9 g10 hg18, stepN_cons 3 g10 g11 hg19, stepN_cons 2 g11 g12 hg20,
                      stepN_cons 1 g12 g13 hg21, stepN_cons 0 g13 c0 hg22, stepN_zero]
                have hrun_sw : stepN 5 c0 = some c5 := by
                  rw [stepN_cons 4 c0 c1 hc23, stepN_cons 3 c1 c2 hc24, stepN_cons 2 c2 c3 hc25, stepN_cons 1 c3 c4 hc26, stepN_cons 0 c4 c5 hc27, stepN_zero]
                have hrun_ef : stepN 14 c5 = some e14 := by
                  rw [stepN_cons 13 c5 e1 he28, stepN_cons 12 e1 e2 he29, stepN_cons 11 e2 e3 he30, stepN_cons 10 e3 e4 he31,
                      stepN_cons 9 e4 e5 he32, stepN_cons 8 e5 e6 he33, stepN_cons 7 e6 e7 he34, stepN_cons 6 e7 e8 he35,
                      stepN_cons 5 e8 e9 he36, stepN_cons 4 e9 e10 he37, stepN_cons 3 e10 e11 he38, stepN_cons 2 e11 e12 he39,
                      stepN_cons 1 e12 e13 he40, stepN_cons 0 e13 e14 he41, stepN_zero]
                have he14_mem : e14.mem =
                    writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword (writeDword c5.mem
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) 0#64)
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) dst)
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) (bal.getD dst.toNat 0#64 + amt))
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) 0#64)
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 4)) 1#64)
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 5)) 1000#64)
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 6)) src)
                      (EFFECT_BASE + BitVec.ofNat 64 (8 * 7)) 0#64 := by
                  rw [he14_m', he13_m', he12_m', he11_m', he10_m', he9_m', he8_m', he7_m', he6_m', he5_m', he4_m', he3_m', he2_m', he1_m']
                  have hf0 : c5.getReg .x17 + BitVec.signExtend 64 0#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := by rw [hc5_x17]; rfl
                  have hf1 : e1.getReg .x17 + BitVec.signExtend 64 8#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := by rw [he1_r, hc5_x17]; rfl
                  have hf2 : e2.getReg .x17 + BitVec.signExtend 64 16#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := by rw [he2_r, he1_r, hc5_x17]; rfl
                  have hf3 : e3.getReg .x17 + BitVec.signExtend 64 24#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := by rw [he3_r, he2_r, he1_r, hc5_x17]; rfl
                  have hf4 : e5.getReg .x17 + BitVec.signExtend 64 32#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 4) := by simp [he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]
                  have hf5 : e7.getReg .x17 + BitVec.signExtend 64 40#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 5) := by simp [he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]
                  have hf6 : e8.getReg .x17 + BitVec.signExtend 64 48#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 6) := by simp [he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]
                  have hf7 : e9.getReg .x17 + BitVec.signExtend 64 56#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 7) := by simp [he9_r, he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x17]
                  have hv1 : e1.getReg .x14 = dst := by rw [he1_r, hc5_x14]
                  have hv2 : e2.getReg .x31 = bal.getD dst.toNat 0#64 + amt := by rw [he2_r, he1_r, hc5_x31]
                  have hv4 : e5.getReg .x28 = 1#64 := by rw [he5_r]; rfl
                  have hv5 : e7.getReg .x28 = 1000#64 := by rw [he7_r]; rfl
                  have hv6 : e8.getReg .x13 = src := by simp [he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, hc5_x13]
                  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hv1, hv2, hv4, hv5, hv6]; rfl
                have hne_sd_n : src.toNat ≠ dst.toNat := fun h => hne_sd (BitVec.eq_of_toNat_eq h)
                have hcur1_dst : (bal.set src.toNat (bal.getD src.toNat 0#64 - amt)).getD dst.toNat 0#64 = bal.getD dst.toNat 0#64 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; omega), Option.getD_some, List.getElem_set_ne hne_sd_n, ← hget_dst]
                have hout_e14 : readOutWordsAt OUT_BASE e14.mem {accounts} =
                    (bal.set src.toNat (bal.getD src.toNat 0#64 - amt)).set dst.toNat (bal.getD dst.toNat 0#64 + amt) := by
                  apply List.ext_getElem
                  · simp [readOutWordsAt_length, hlen]
                  · intro j hj1 hj2
                    have hj_lt : j < {accounts} := by simp [readOutWordsAt_length] at hj1; exact hj1
                    rw [readOutWordsAt_getElem OUT_BASE e14.mem {accounts} j hj_lt, he14_mem]
                    rw [write_eff_preserves_out _ 7 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 6 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 5 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 4 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 3 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 2 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 1 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                        write_eff_preserves_out _ 0 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega), hc5_mem]
                    by_cases hjd : j = dst.toNat
                    · subst hjd; rw [readDword_writeDword_same, List.getElem_set_self]
                    · rw [write_out_preserves_out_ne _ dst.toNat j _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega) (Ne.symm hjd), List.getElem_set_ne (Ne.symm hjd)]
                      by_cases hjs : j = src.toNat
                      · subst hjs; rw [readDword_writeDword_same, List.getElem_set_self]
                      · rw [write_out_preserves_out_ne _ src.toNat j _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega) (Ne.symm hjs), List.getElem_set_ne (Ne.symm hjs)]; exact hg0_out j (by omega)
                have heff_e14 : readEffectsAt EFFECT_BASE e14.mem 2 =
                    [{{ tag := 0#64, arg0 := dst, arg1 := bal.getD dst.toNat 0#64 + amt, arg2 := 0#64 }},
                     {{ tag := 1#64, arg0 := 1000#64, arg1 := src, arg2 := 0#64 }}] := by
                  rw [he14_mem]; exact readEffects_two_writes c5.mem 0#64 dst (bal.getD dst.toNat 0#64 + amt) 0#64 1#64 1000#64 src 0#64
                have hx12_e14 : e14.getReg .x12 = 2#64 := by simp only [he14_r, he13_r, ↓reduceIte]; rfl
                have hx11_e14 : e14.getReg .x11 = bal.getD dst.toNat 0#64 + amt := by
                  simp only [he14_r, he13_r, he12_r, reduceCtorEq, ↓reduceIte]
                  simp only [he11_r, he10_r, he9_r, he8_r, he7_r, he6_r, he5_r, he4_r, he3_r, he2_r, he1_r, reduceCtorEq, ↓reduceIte, hc5_x31, add_zero_imm]
                have hpost_dst : ((bal.set src.toNat (bal.getD src.toNat 0#64 - amt)).set dst.toNat (bal.getD dst.toNat 0#64 + amt)).getD dst.toNat 0#64 = bal.getD dst.toNat 0#64 + amt := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set, List.length_set]; omega), Option.getD_some, List.getElem_set_self]
                refine ⟨(((4 + st_c) + 14) + 5) + 14, e14, stepN_trans (stepN_trans (stepN_trans hrun_g0 hrun_g) hrun_sw) hrun_ef,
                  by rw [he14_pc', he13_x1]; rfl, ?_, by rw [hx12_e14]; decide,
                  echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
                · rw [he14_c, he13_c, he12_c, he11_c, he10_c, he9_c, he8_c, he7_c, he6_c, he5_c, he4_c, he3_c, he2_c, he1_c,
                      hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost, hc0_cost, hg13_cost, hg12_cost, hg11_cost, hg10_cost,
                      hg9_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
                  obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
                · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_e14, hx12_e14, hx11_e14]
                  left
                  refine ⟨⟨?_, fun _ h => (by cases h), by decide⟩, by simp only [he14_r, he13_r, he12_r, he11_r, reduceCtorEq, ↓reduceIte]; rfl, ?_, ?_, ?_⟩
                  · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
                    · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero]
                      unfold BitVec.ult; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha]; exact decide_eq_true hsrc
                    · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero]
                      unfold BitVec.ult; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha]; exact decide_eq_true hdst
                    · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero]; simp [bne_iff_ne, hne_sd]
                    · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero]
                      unfold BitVec.ult; have hpos : 0 < amt.toNat := by have hne : amt.toNat ≠ 0 := fun h => hamt0 (BitVec.eq_of_toNat_eq h); omega
                      exact decide_eq_true hpos
                    · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hsrc, ↓reduceIte, Nat.zero_add]
                      exact (ult_false_iff_ule _ _).mp hbal_ok
                    · simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hdst, ↓reduceIte, Nat.zero_add]
                      exact (ult_false_iff_ule _ _).mp hovf
                  · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalArith, EvalEnv.ofMachine,
                      readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hsrc, hdst, ↓reduceIte, Nat.zero_add, hcur1_dst]
                  · have h2n : (2#64 : Word).toNat = 2 := rfl; rw [h2n, heff_e14]
                    simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalEmits, evalEmit, evalExpr, evalArith, EvalEnv.ofMachine,
                      readStateField, fieldOffset, List.getElem?_cons_zero, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, hsrc, hdst, ↓reduceIte, Nat.zero_add, hcur1_dst, hpost_dst]
                  · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, evalArith, EvalEnv.ofMachine,
                      readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hsrc, hdst, ↓reduceIte, Nat.zero_add, hcur1_dst, hpost_dst]
              | true =>
                rw [hg13_x31, hg13_x30, hovf] at hg22_raw; simp only [↓reduceIte] at hg22_raw
                obtain ⟨r0, hg22, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg22_raw
                obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
                  hrej r0 (by rw [hr0_code', hg13_code]) (by rw [hr0_pc', hg13_pc]; rfl)
                    (by simp only [hr0_reg, hg13_reg, hg12_reg, hg11_reg, hg10_reg, hg9_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                    (fun j hj => by rw [hr0_mem', hg13_mem]; exact hg0_out j hj)
                have hrun_14 : stepN 14 g0 = some r0 := by
                  rw [stepN_cons 13 g0 g1 hg9, stepN_cons 12 g1 g2 hg10, stepN_cons 11 g2 g3 hg11, stepN_cons 10 g3 g4 hg12,
                      stepN_cons 9 g4 g5 hg13, stepN_cons 8 g5 g6 hg14, stepN_cons 7 g6 g7 hg15, stepN_cons 6 g7 g8 hg16,
                      stepN_cons 5 g8 g9 hg17, stepN_cons 4 g9 g10 hg18, stepN_cons 3 g10 g11 hg19, stepN_cons 2 g11 g12 hg20,
                      stepN_cons 1 g12 g13 hg21, stepN_cons 0 g13 r0 hg22, stepN_zero]
                refine ⟨((4 + st_c) + 14) + 4, s_fin, stepN_trans (stepN_trans hrun_g0 hrun_14) hrun_rej, hfin_pc, ?_, by rw [hfin_x12]; decide,
                  echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
                · rw [hfin_cost, hr0_cost, hg13_cost, hg12_cost, hg11_cost, hg10_cost, hg9_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]
                  obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
                · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
                    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
                  right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
                  have h6 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
                  simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hdst, ↓reduceIte, Nat.zero_add] at h6
                  have hf := (ult_false_iff_ule _ _).mpr h6; rw [hovf] at hf; exact Bool.noConfusion hf
            | true =>
              rw [hg8_x29, hg8_x15, hbal_ok] at hg17_raw; simp only [↓reduceIte] at hg17_raw
              obtain ⟨r0, hg17, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg17_raw
              obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
                hrej r0 (by rw [hr0_code', hg8_code]) (by rw [hr0_pc', hg8_pc]; rfl)
                  (by simp only [hr0_reg, hg8_reg, hg7_reg, hg6_reg, reduceCtorEq, ↓reduceIte]; rw [hg5_reg, hg4_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
                  (fun j hj => by rw [hr0_mem', hg8_mem]; exact hg0_out j hj)
              have hrun_9 : stepN 9 g0 = some r0 := by
                rw [stepN_cons 8 g0 g1 hg9, stepN_cons 7 g1 g2 hg10, stepN_cons 6 g2 g3 hg11, stepN_cons 5 g3 g4 hg12,
                    stepN_cons 4 g4 g5 hg13, stepN_cons 3 g5 g6 hg14, stepN_cons 2 g6 g7 hg15, stepN_cons 1 g7 g8 hg16,
                    stepN_cons 0 g8 r0 hg17, stepN_zero]
              refine ⟨((4 + st_c) + 9) + 4, s_fin, stepN_trans (stepN_trans hrun_g0 hrun_9) hrun_rej, hfin_pc, ?_, by rw [hfin_x12]; decide,
                echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
              · rw [hfin_cost, hr0_cost, hg8_cost, hg7_cost, hg6_cost, hg5_cost, hg4_cost, hg3_cost, hg2_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
                  List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
                right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
                have h5 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
                simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_succ, List.getD_cons_zero, hsrc, ↓reduceIte, Nat.zero_add] at h5
                have hf := (ult_false_iff_ule _ _).mpr h5; rw [hbal_ok] at hf; exact Bool.noConfusion hf
        · have heq_sd' : src = dst := Classical.byContradiction hne_sd
          have heq_sd : (g3.getReg .x13 == g3.getReg .x14) = true := by rw [hg3_reg, hg3_reg, hg2_reg, hg2_reg, hg1_reg, hg1_reg, hg0_x13, hg0_x14, heq_sd']; simp
          rw [heq_sd] at hg12_raw; simp only [↓reduceIte] at hg12_raw
          obtain ⟨r0, hg12, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg12_raw
          obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
            hrej r0 (by rw [hr0_code', hg3_code]) (by rw [hr0_pc', hg3_pc]; rfl) (by rw [hr0_reg, hg3_reg, hg2_reg, hg1_reg, hg0_x1])
              (fun j hj => by rw [hr0_mem', hg3_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
          refine ⟨((4 + st_c) + 4) + 4, s_fin,
            stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 3 g0 g1 hg9, stepN_cons 2 g1 g2 hg10, stepN_cons 1 g2 g3 hg11, stepN_cons 0 g3 r0 hg12, stepN_zero])) hrun_rej,
            hfin_pc, ?_, by rw [hfin_x12]; decide,
            echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
          · rw [hfin_cost, hr0_cost, hg3_cost, hg2_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
            right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
            have h3 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero, heq_sd', bne_self_eq_false] at h3
            exact Bool.noConfusion h3
      · rw [hult_dst, decide_eq_false hdst] at hg11_raw; simp only [Bool.not_false, ↓reduceIte] at hg11_raw
        obtain ⟨r0, hg11, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg11_raw
        obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
          hrej r0 (by rw [hr0_code', hg2_code]) (by rw [hr0_pc', hg2_pc]; rfl) (by rw [hr0_reg, hg2_reg, hg1_reg, hg0_x1])
            (fun j hj => by rw [hr0_mem', hg2_mem', hg1_mem']; exact hg0_out j hj)
        refine ⟨((4 + st_c) + 3) + 4, s_fin,
          stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 2 g0 g1 hg9, stepN_cons 1 g1 g2 hg10, stepN_cons 0 g2 r0 hg11, stepN_zero])) hrun_rej,
          hfin_pc, ?_, by rw [hfin_x12]; decide,
          echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
        · rw [hfin_cost, hr0_cost, hg2_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
        · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
          right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
          have h2 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_succ, List.getD_cons_zero] at h2
          unfold BitVec.ult at h2; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha] at h2; exact hdst (of_decide_eq_true h2)
    · rw [hult_src, decide_eq_false hsrc] at hg10_raw; simp only [Bool.not_false, ↓reduceIte] at hg10_raw
      obtain ⟨r0, hg10, hr0_pc', hr0_code', hr0_mem', hr0_cost, hr0_reg⟩ := mk_step_pc hg10_raw
      obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
        hrej r0 (by rw [hr0_code', hg1_code]) (by rw [hr0_pc', hg1_pc]; rfl) (by rw [hr0_reg, hg1_reg, hg0_x1])
          (fun j hj => by rw [hr0_mem', hg1_mem']; exact hg0_out j hj)
      refine ⟨((4 + st_c) + 2) + 4, s_fin,
        stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 1 g0 g1 hg9, stepN_cons 0 g1 r0 hg10, stepN_zero])) hrun_rej,
        hfin_pc, ?_, by rw [hfin_x12]; decide,
        echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
      · rw [hfin_cost, hr0_cost, hg1_cost]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
      · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
        right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
        have h1 := hreq _ (List.mem_cons_self ..); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero] at h1
        unfold BitVec.ult at h1; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha] at h1; exact hsrc (of_decide_eq_true h1)
  · -- cmd != 0 (chk_balance or reject)
    have hcmd0_n : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd0 (BitVec.eq_of_toNat_eq h.symm))
    have hne0 : (g0.getReg .x12 != g0.getReg .x0) = true := by rw [hg0_x12]; simp [bne_iff_ne, hcmd0]
    rw [hne0] at hg9_raw; simp only [↓reduceIte] at hg9_raw
    obtain ⟨b0, hg9, hb0_pc', hb0_cd', hb0_m', hb0_c, hb0_r⟩ := mk_step_pc hg9_raw
    have hb0_pc : b0.pc = CODE_BASE + 168#64 := by rw [hb0_pc', hg0_pc]; rfl
    have hb0_cd : b0.code = loadWords CODE_BASE candidateWords := by rw [hb0_cd', hg0_code]
    obtain ⟨b1, hb42, hb1_pc', hb1_cd', hb1_m', hb1_c, hb1_r⟩ := mk_step_reg (by decide) (step_ADDI b0 .x28 .x0 1#12 (by rw [hb0_cd, hb0_pc]; exact hcode42))
    have hb1_pc : b1.pc = CODE_BASE + 172#64 := by rw [hb1_pc', hb0_pc]; rfl
    have hb1_cd : b1.code = loadWords CODE_BASE candidateWords := by rw [hb1_cd', hb0_cd]
    have hb1_x28 : b1.getReg .x28 = 1#64 := by rw [hb1_r]; rfl
    have hb1_x12 : b1.getReg .x12 = cmd := by simp [hb1_r, hb0_r, hg0_x12]
    have hb43_raw := step_BNE b1 .x12 .x28 52#13 (by rw [hb1_cd, hb1_pc]; exact hcode43) (by decide) (fun _ => by rw [hb1_pc]; rfl)
    by_cases hcmd1 : cmd = 1#64
    · have hcmd1_n : cmd.toNat = 1 := by rw [hcmd1]; rfl
      have hne1 : (b1.getReg .x12 != b1.getReg .x28) = false := by rw [hb1_x12, hb1_x28, hcmd1]; rfl
      rw [hne1] at hb43_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hb43_raw
      obtain ⟨b2, hb43, hb2_pc', hb2_cd', hb2_m', hb2_c, hb2_r⟩ := mk_step_pc hb43_raw
      have hb2_pc : b2.pc = CODE_BASE + 176#64 := by rw [hb2_pc', hb1_pc]; rfl
      have hb2_cd : b2.code = loadWords CODE_BASE candidateWords := by rw [hb2_cd', hb1_cd]
      have hult_ac : BitVec.ult (b2.getReg .x13) (b2.getReg .x11) = decide (src.toNat < {accounts}) := by
        simp only [hb2_r, hb1_r, hb0_r, reduceCtorEq, ↓reduceIte, hg0_x13, hg0_x11, hlen]; unfold BitVec.ult; have ha : (BitVec.ofNat 64 {accounts}).toNat = {accounts} := rfl; rw [ha]
      have hb44_raw := step_BGEU b2 .x13 .x11 48#13 (by rw [hb2_cd, hb2_pc]; exact hcode44) (by decide) (fun _ => by rw [hb2_pc]; rfl)
      by_cases hacct : src.toNat < {accounts}
      · rw [hult_ac, decide_eq_true hacct] at hb44_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb44_raw
        obtain ⟨b3, hb44, hb3_pc', hb3_cd', hb3_m', hb3_c, hb3_r⟩ := mk_step_pc hb44_raw
        have hb3_pc : b3.pc = CODE_BASE + 180#64 := by rw [hb3_pc', hb2_pc]; rfl
        have hb3_cd : b3.code = loadWords CODE_BASE candidateWords := by rw [hb3_cd', hb2_cd]
        obtain ⟨b4, hb45, hb4_pc', hb4_cd', hb4_m', hb4_c, hb4_r⟩ := mk_step_reg (by decide) (step_SLLI b3 .x5 .x13 3#6 (by rw [hb3_cd, hb3_pc]; exact hcode45))
        have hb4_pc : b4.pc = CODE_BASE + 184#64 := by rw [hb4_pc', hb3_pc]; rfl
        have hb4_cd : b4.code = loadWords CODE_BASE candidateWords := by rw [hb4_cd', hb3_cd]
        have hb4_x5 : b4.getReg .x5 = BitVec.ofNat 64 (8 * src.toNat) := by
          rw [hb4_r]; simp only [↓reduceIte]; simp only [hb3_r, hb2_r, hb1_r, hb0_r, reduceCtorEq, ↓reduceIte, hg0_x13]; exact sll3_word_lt src (by unfold MAX_ARRAY_LEN; omega)
        obtain ⟨b5, hb46, hb5_pc', hb5_cd', hb5_m', hb5_c, hb5_r⟩ := mk_step_reg (by decide) (step_ADD b4 .x28 .x10 .x5 (by rw [hb4_cd, hb4_pc]; exact hcode46))
        have hb5_pc : b5.pc = CODE_BASE + 188#64 := by rw [hb5_pc', hb4_pc]; rfl
        have hb5_cd : b5.code = loadWords CODE_BASE candidateWords := by rw [hb5_cd', hb4_cd]
        have hb5_x28 : b5.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * src.toNat) := by
          rw [hb5_r]; simp only [↓reduceIte, hb4_x5]; simp only [hb4_r, hb3_r, hb2_r, hb1_r, hb0_r, reduceCtorEq, ↓reduceIte, hg0_x10]
        obtain ⟨b6, hb47, hb6_pc', hb6_cd', hb6_m', hb6_c, hb6_r⟩ :=
          mk_step_reg (by decide) (step_LD b5 .x29 .x28 0#12 (by rw [hb5_cd, hb5_pc]; exact hcode47) (by rw [hb5_x28, add_zero_imm]; exact inBase_valid_dword src.toNat (by unfold MAX_ARRAY_LEN; omega)))
        have hb6_pc : b6.pc = CODE_BASE + 192#64 := by rw [hb6_pc', hb5_pc]; rfl
        have hb6_cd : b6.code = loadWords CODE_BASE candidateWords := by rw [hb6_cd', hb5_cd]
        have hb6_mem : b6.mem = g0.mem := by rw [hb6_m', hb5_m', hb4_m', hb3_m', hb2_m', hb1_m', hb0_m']
        have hget_ac : bal.getD src.toNat 0#64 = bal[src.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hb6_x29 : b6.getReg .x29 = bal.getD src.toNat 0#64 := by
          rw [hb6_r]; simp only [↓reduceIte, hb5_x28, add_zero_imm]; rw [hb5_m', hb4_m', hb3_m', hb2_m', hb1_m', hb0_m', hg0_in src.toNat (by omega), ← hget_ac]
        have hb6_x17 : b6.getReg .x17 = EFFECT_BASE := by simp [hb6_r, hb5_r, hb4_r, hb3_r, hb2_r, hb1_r, hb0_r, hg0_x17]
        have hb6_x13 : b6.getReg .x13 = src := by simp [hb6_r, hb5_r, hb4_r, hb3_r, hb2_r, hb1_r, hb0_r, hg0_x13]
        have hb6_x1 : b6.getReg .x1 = HALT_ADDR := by simp [hb6_r, hb5_r, hb4_r, hb3_r, hb2_r, hb1_r, hb0_r, hg0_x1]
        obtain ⟨b7, hb48, hb7_pc', hb7_cd', hb7_m', hb7_c, hb7_r⟩ := mk_step_mem (step_SD b6 .x17 .x0 0#12 (by rw [hb6_cd, hb6_pc]; exact hcode48) (by rw [hb6_x17]; rfl))
        have hb7_pc : b7.pc = CODE_BASE + 196#64 := by rw [hb7_pc', hb6_pc]; rfl
        have hb7_cd : b7.code = loadWords CODE_BASE candidateWords := by rw [hb7_cd', hb6_cd]
        obtain ⟨b8, hb49, hb8_pc', hb8_cd', hb8_m', hb8_c, hb8_r⟩ := mk_step_mem (step_SD b7 .x17 .x13 8#12 (by rw [hb7_cd, hb7_pc]; exact hcode49) (by rw [hb7_r, hb6_x17]; rfl))
        have hb8_pc : b8.pc = CODE_BASE + 200#64 := by rw [hb8_pc', hb7_pc]; rfl
        have hb8_cd : b8.code = loadWords CODE_BASE candidateWords := by rw [hb8_cd', hb7_cd]
        obtain ⟨b9, hb50, hb9_pc', hb9_cd', hb9_m', hb9_c, hb9_r⟩ := mk_step_mem (step_SD b8 .x17 .x29 16#12 (by rw [hb8_cd, hb8_pc]; exact hcode50) (by rw [hb8_r, hb7_r, hb6_x17]; rfl))
        have hb9_pc : b9.pc = CODE_BASE + 204#64 := by rw [hb9_pc', hb8_pc]; rfl
        have hb9_cd : b9.code = loadWords CODE_BASE candidateWords := by rw [hb9_cd', hb8_cd]
        obtain ⟨b10, hb51, hb10_pc', hb10_cd', hb10_m', hb10_c, hb10_r⟩ := mk_step_mem (step_SD b9 .x17 .x0 24#12 (by rw [hb9_cd, hb9_pc]; exact hcode51) (by rw [hb9_r, hb8_r, hb7_r, hb6_x17]; rfl))
        have hb10_pc : b10.pc = CODE_BASE + 208#64 := by rw [hb10_pc', hb9_pc]; rfl
        have hb10_cd : b10.code = loadWords CODE_BASE candidateWords := by rw [hb10_cd', hb9_cd]
        obtain ⟨b11, hb52, hb11_pc', hb11_cd', hb11_m', hb11_c, hb11_r⟩ := mk_step_reg (by decide) (step_ADDI b10 .x10 .x0 0#12 (by rw [hb10_cd, hb10_pc]; exact hcode52))
        have hb11_pc : b11.pc = CODE_BASE + 212#64 := by rw [hb11_pc', hb10_pc]; rfl
        have hb11_cd : b11.code = loadWords CODE_BASE candidateWords := by rw [hb11_cd', hb10_cd]
        obtain ⟨b12, hb53, hb12_pc', hb12_cd', hb12_m', hb12_c, hb12_r⟩ := mk_step_reg (by decide) (step_ADDI b11 .x11 .x29 0#12 (by rw [hb11_cd, hb11_pc]; exact hcode53))
        have hb12_pc : b12.pc = CODE_BASE + 216#64 := by rw [hb12_pc', hb11_pc]; rfl
        have hb12_cd : b12.code = loadWords CODE_BASE candidateWords := by rw [hb12_cd', hb11_cd]
        obtain ⟨b13, hb54, hb13_pc', hb13_cd', hb13_m', hb13_c, hb13_r⟩ := mk_step_reg (by decide) (step_ADDI b12 .x12 .x0 1#12 (by rw [hb12_cd, hb12_pc]; exact hcode54))
        have hb13_pc : b13.pc = CODE_BASE + 220#64 := by rw [hb13_pc', hb12_pc]; rfl
        have hb13_x1 : b13.getReg .x1 = HALT_ADDR := by simp [hb13_r, hb12_r, hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, hb6_x1]
        have hb55_raw := step_JALR b13 .x0 .x1 0#12 (by rw [hb13_cd', hb12_cd, hb13_pc]; exact hcode55) (by rw [hb13_x1]; rfl)
        simp only [MachineState.setReg_x0] at hb55_raw
        obtain ⟨b14, hb55, hb14_pc', _, hb14_m', hb14_c, hb14_r⟩ := mk_step_pc hb55_raw
        have hb14_mem : b14.mem =
            writeDword (writeDword (writeDword (writeDword g0.mem
              (EFFECT_BASE + BitVec.ofNat 64 (8 * 0)) 0#64)
              (EFFECT_BASE + BitVec.ofNat 64 (8 * 1)) src)
              (EFFECT_BASE + BitVec.ofNat 64 (8 * 2)) (bal.getD src.toNat 0#64))
              (EFFECT_BASE + BitVec.ofNat 64 (8 * 3)) 0#64 := by
          rw [hb14_m', hb13_m', hb12_m', hb11_m', hb10_m', hb9_m', hb8_m', hb7_m', hb6_mem]
          have hf0 : b6.getReg .x17 + BitVec.signExtend 64 0#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := by rw [hb6_x17]; rfl
          have hf1 : b7.getReg .x17 + BitVec.signExtend 64 8#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := by rw [hb7_r, hb6_x17]; rfl
          have hf2 : b8.getReg .x17 + BitVec.signExtend 64 16#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := by rw [hb8_r, hb7_r, hb6_x17]; rfl
          have hf3 : b9.getReg .x17 + BitVec.signExtend 64 24#12 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := by rw [hb9_r, hb8_r, hb7_r, hb6_x17]; rfl
          have hv1 : b7.getReg .x13 = src := by rw [hb7_r, hb6_x13]
          have hv2 : b8.getReg .x29 = bal.getD src.toNat 0#64 := by rw [hb8_r, hb7_r, hb6_x29]
          rw [hf0, hf1, hf2, hf3, hv1, hv2]; rfl
        have hout_b14 : readOutWordsAt OUT_BASE b14.mem {accounts} = bal := by
          apply List.ext_getElem
          · simp [readOutWordsAt_length, hlen]
          · intro j hj1 hj2
            have hj_lt : j < {accounts} := by simp [readOutWordsAt_length] at hj1; exact hj1
            rw [readOutWordsAt_getElem OUT_BASE b14.mem {accounts} j hj_lt, hb14_mem]
            rw [write_eff_preserves_out _ 3 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                write_eff_preserves_out _ 2 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                write_eff_preserves_out _ 1 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega),
                write_eff_preserves_out _ 0 j _ (by decide) (by unfold MAX_ARRAY_LEN; omega)]
            exact hg0_out j hj2
        have heff_b14 : readEffectsAt EFFECT_BASE b14.mem 1 = [{{ tag := 0#64, arg0 := src, arg1 := bal.getD src.toNat 0#64, arg2 := 0#64 }}] := by
          rw [hb14_mem]; exact readEffects_one_writes g0.mem 0#64 src (bal.getD src.toNat 0#64) 0#64
        have hx12_b14 : b14.getReg .x12 = 1#64 := by simp only [hb14_r, hb13_r, ↓reduceIte]; rfl
        have hx11_b14 : b14.getReg .x11 = bal.getD src.toNat 0#64 := by
          simp only [hb14_r, hb13_r, hb12_r, reduceCtorEq, ↓reduceIte]
          simp only [hb11_r, hb10_r, hb9_r, hb8_r, hb7_r, reduceCtorEq, ↓reduceIte, hb6_x29, add_zero_imm]
        have hrun_b : stepN 15 g0 = some b14 := by
          rw [stepN_cons 14 g0 b0 hg9, stepN_cons 13 b0 b1 hb42, stepN_cons 12 b1 b2 hb43, stepN_cons 11 b2 b3 hb44,
              stepN_cons 10 b3 b4 hb45, stepN_cons 9 b4 b5 hb46, stepN_cons 8 b5 b6 hb47, stepN_cons 7 b6 b7 hb48,
              stepN_cons 6 b7 b8 hb49, stepN_cons 5 b8 b9 hb50, stepN_cons 4 b9 b10 hb51, stepN_cons 3 b10 b11 hb52,
              stepN_cons 2 b11 b12 hb53, stepN_cons 1 b12 b13 hb54, stepN_cons 0 b13 b14 hb55, stepN_zero]
        refine ⟨(4 + st_c) + 15, b14, stepN_trans hrun_g0 hrun_b, by rw [hb14_pc', hb13_x1]; rfl, ?_, by rw [hx12_b14]; decide,
          echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
        · rw [hb14_c, hb13_c, hb12_c, hb11_c, hb10_c, hb9_c, hb8_c, hb7_c, hb6_c, hb5_c, hb4_c, hb3_c, hb2_c, hb1_c, hb0_c]
          obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
        · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, beq_self_eq_true, denoteHandlerStep, standardFrame,
            machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_b14, hx12_b14, hx11_b14]
          left
          refine ⟨⟨?_, fun _ h => (by cases h), by decide⟩, by simp only [hb14_r, hb13_r, hb12_r, hb11_r, reduceCtorEq, ↓reduceIte]; rfl, rfl, ?_, ?_⟩
          · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero]
            unfold BitVec.ult; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha]; exact decide_eq_true hacct
          · have h1n : (1#64 : Word).toNat = 1 := rfl; rw [h1n, heff_b14]
            simp only [applyUpdates, List.foldl_nil, evalEmits, evalEmit, evalExpr, EvalEnv.ofMachine, readStateField, fieldOffset,
              List.getElem?_cons_zero, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, hacct, ↓reduceIte, Nat.zero_add]
          · simp only [applyUpdates, List.foldl_nil, evalExpr, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_zero, hacct, ↓reduceIte, Nat.zero_add]
      · rw [hult_ac, decide_eq_false hacct] at hb44_raw; simp only [Bool.not_false, ↓reduceIte] at hb44_raw
        obtain ⟨r0, hb44, hr0_pc', hr0_cd', hr0_m', hr0_c, hr0_r⟩ := mk_step_pc hb44_raw
        obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
          hrej r0 (by rw [hr0_cd', hb2_cd]) (by rw [hr0_pc', hb2_pc]; rfl) (by simp [hr0_r, hb2_r, hb1_r, hb0_r, hg0_x1])
            (fun j hj => by rw [hr0_m', hb2_m', hb1_m', hb0_m']; exact hg0_out j hj)
        refine ⟨((4 + st_c) + 4) + 4, s_fin,
          stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 3 g0 b0 hg9, stepN_cons 2 b0 b1 hb42, stepN_cons 1 b1 b2 hb43, stepN_cons 0 b2 r0 hb44, stepN_zero])) hrun_rej,
          hfin_pc, ?_, by rw [hfin_x12]; decide,
          echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
        · rw [hfin_cost, hr0_c, hb2_c, hb1_c, hb0_c]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
        · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, beq_self_eq_true, denoteHandlerStep, standardFrame,
            machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
          right; refine ⟨?_, rfl⟩; rintro ⟨hreq, _, _⟩
          have h1 := hreq _ (List.mem_cons_self ..); simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero] at h1
          unfold BitVec.ult at h1; have ha : ({accounts}#64 : Word).toNat = {accounts} := rfl; rw [ha] at h1; exact hacct (of_decide_eq_true h1)
    · have hcmd1_n : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd1 (BitVec.eq_of_toNat_eq h.symm))
      have hne1 : (b1.getReg .x12 != b1.getReg .x28) = true := by rw [hb1_x12, hb1_x28]; simp [bne_iff_ne, hcmd1]
      rw [hne1] at hb43_raw; simp only [↓reduceIte] at hb43_raw
      obtain ⟨r0, hb43, hr0_pc', hr0_cd', hr0_m', hr0_c, hr0_r⟩ := mk_step_pc hb43_raw
      obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
        hrej r0 (by rw [hr0_cd', hb1_cd]) (by rw [hr0_pc', hb1_pc]; rfl) (by simp [hr0_r, hb1_r, hb0_r, hg0_x1])
          (fun j hj => by rw [hr0_m', hb1_m', hb0_m']; exact hg0_out j hj)
      refine ⟨((4 + st_c) + 3) + 4, s_fin,
        stepN_trans (stepN_trans hrun_g0 (by rw [stepN_cons 2 g0 b0 hg9, stepN_cons 1 b0 b1 hb42, stepN_cons 0 b1 r0 hb43, stepN_zero])) hrun_rej,
        hfin_pc, ?_, by rw [hfin_x12]; decide,
        echo_domain_of_len _ (by rw [readOutWordsAt_length]; rfl), ?_⟩
      · rw [hfin_cost, hr0_c, hb1_c, hb0_c]; obtain ⟨ha, hm, hb, hd⟩ := hg0_cost
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, machineStateLen,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
      · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, hcmd1_n, List.find?_cons, List.find?_nil, standardFrame,
          machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]; rfl
{machine_budget_thm(spec)}
{echo_nonvac_block}"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# v3 ISA Target Dispatch (`rv64im_zbb`, `rv64imv`) reusing verified generators
# ---------------------------------------------------------------------------

def _load_v3_isa_module(filename: str, mod_name: str):
    root = find_repo_root()
    mod_path = root / "cas_seed" / "v3_isa" / filename
    if not mod_path.is_file():
        raise RuntimeError(f"v3 ISA generator not found at {mod_path}")
    spec = importlib.util.spec_from_file_location(mod_name, str(mod_path))
    if spec is None or spec.loader is None:
        raise RuntimeError(f"failed to load module spec from {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def compile_seats_zbb(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    cap = int(spec.task_param)
    if cap != 64:
        raise RuntimeError(
            f"--target rv64im_zbb seats backend requires cap=64 (got cap={cap}); "
            "refusing silent scalar rv64im fallback"
        )
    mod = _load_v3_isa_module("gen_zbb_seats.py", "_wrela_gen_zbb_seats")
    words, cost_csv, sol = mod.build_zbb_seats(spec.lowered_lean)
    # Upgrade returned Solution.lean to hardened Bridge.lean (`totalCorrectAtFrame_machine_of_noSeed`
    # + `NonVacuous := machineSpecNonVacuousInit`) without modifying files outside scope.
    old_tc = "  refine ⟨by decide, by decide, fun st cmd a0 a1 a2 hdom => ?_⟩"
    new_tc = (
        "  apply totalCorrectAtFrame_machine_of_noSeed (by decide) (by decide) (by decide) candidateWords_noSeed\n"
        "  intro st cmd a0 a1 a2 hdom"
    )
    if old_tc not in sol:
        raise RuntimeError("compile_seats_zbb: unexpected gen_zbb_seats.py TotalCorrect template")
    sol = sol.replace(old_tc, new_tc, 1)
    # Sync with hardened `Rv64.lean` where Zbb `step_CPOP`/`step_CTZ` clear `lrReservation`.
    ext_helper = """
private theorem mk_step_reg_ext {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some ((((s.setReg rd v).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩
"""
    sol = sol.replace(
        "private theorem mk_step_pc ",
        ext_helper + "\nprivate theorem mk_step_pc ",
        1,
    )
    sol = sol.replace("mk_step_reg (by decide) (step_CPOP ", "mk_step_reg_ext (by decide) (step_CPOP ")
    sol = sol.replace("mk_step_reg (by decide) (step_CTZ ", "mk_step_reg_ext (by decide) (step_CTZ ")
    nv_marker = "\ntheorem spec_non_vacuous :"
    nv_idx = sol.find(nv_marker)
    if nv_idx < 0:
        raise RuntimeError("compile_seats_zbb: missing spec_non_vacuous in gen_zbb_seats.py output")
    sol = sol[:nv_idx] + _seats_nonvacuous_lean(spec.lowered_lean, cap)
    return words, CostBound.from_csv(cost_csv), sol


def compile_dot_product_rvv(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    mod = _load_v3_isa_module("gen_rvv_dot_product.py", "_wrela_gen_rvv_dot_product")
    words, cost_csv, sol = mod.build_rvv_dot_product(spec.lowered_lean)
    # Upgrade returned Solution.lean to hardened Bridge.lean (`totalCorrectAtFrame_pure_of_noSeed`,
    # `clearLrReservation` on RVV ExtInstr steps, and `pureInputSize` max-length simplification).
    old_tc = "  refine ⟨by decide, by decide, fun inp hdom => ?_⟩"
    new_tc = (
        "  apply totalCorrectAtFrame_pure_of_noSeed (by decide) (by decide) (fun _ h => h.2.2.2.2.2.2.2.1) candidateWords_noSeed\n"
        "  intro inp hdom"
    )
    if old_tc not in sol:
        raise RuntimeError("compile_dot_product_rvv: unexpected gen_rvv_dot_product.py TotalCorrect template")
    sol = sol.replace(old_tc, new_tc, 1)
    rvv_reg_ext = """
private theorem mk_step_reg_ext {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some ((((s.setReg rd v).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩
"""
    sol = sol.replace(
        "private theorem mk_step_pc ",
        rvv_reg_ext + "\nprivate theorem mk_step_pc ",
        1,
    )
    sol = sol.replace(
        "(hstep : step s = some ((((s.setReg rd v).setVConfig vt newVl false).setPC pc').addCost c)) :",
        "(hstep : step s = some (((((s.setReg rd v).setVConfig vt newVl false).setPC pc').clearLrReservation).addCost c)) :",
        1,
    )
    sol = sol.replace(
        "(hstep : step s = some (((s.setVReg vd val).setPC pc').addCost c)) :",
        "(hstep : step s = some ((((s.setVReg vd val).setPC pc').clearLrReservation).addCost c)) :",
        1,
    )
    sol = sol.replace("mk_step_reg (by decide) (step_VMV_X_S ", "mk_step_reg_ext (by decide) (step_VMV_X_S ")
    sol = sol.replace(
        "simp [pureInputSize, CostBound.eval,",
        "simp [pureInputSize, hab_len, CostBound.eval,",
    )
    return words, CostBound.from_csv(cost_csv), sol


# ---------------------------------------------------------------------------
# v3 Stage-1 Emitters (`bytes_filter`, `rmq_pg_worker`, `sealed_auction`,
#                      `dbsp_running_sum`, `ml_scorer`, `online_bandit`)
# ---------------------------------------------------------------------------

def _v3_asm(ops: List[Any]) -> List[int]:
    """Tiny 2-pass RV64IM label assembler for v3 backends."""
    labels: dict = {}
    pc = 0
    for item in ops:
        if isinstance(item, str):
            labels[item] = pc
        else:
            pc += 4
    words: List[int] = []
    pc = 0
    for item in ops:
        if isinstance(item, str):
            continue
        if isinstance(item, int):
            words.append(item)
        else:
            fn, *args = item
            resolved = [labels[a] - pc if isinstance(a, str) else a for a in args]
            words.append(fn(*resolved))
        pc += 4
    return words


class _V3SymAsm:
    """Two-pass symbolic RV64IM assembler emitting raw u32 words + exact Lean `Instr` terms."""

    def __init__(self) -> None:
        self.ops: List[Tuple[str, Tuple[Any, ...]]] = []
        self.labels: dict = {}

    def label(self, name: str) -> int:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.ops)
        return len(self.ops)

    def emit(self, op: str, *args: Any) -> int:
        idx = len(self.ops)
        self.ops.append((op, args))
        return idx

    def resolve(self) -> Tuple[List[int], List[str]]:
        words: List[int] = []
        leans: List[str] = []
        for idx, (op, a) in enumerate(self.ops):
            if op in ("BEQ", "BNE", "BLT", "BGE", "BLTU", "BGEU"):
                off = (self.labels[a[2]] - idx) * 4 if isinstance(a[2], str) else int(a[2])
                fn = {"BEQ": BEQ, "BNE": BNE, "BLT": BLT, "BGE": BGE, "BLTU": BLTU, "BGEU": BGEU}[op]
                words.append(fn(a[0], a[1], off))
                leans.append(f".{op} .x{a[0]} .x{a[1]} {off & 0x1FFF}#13")
            elif op == "JAL":
                off = (self.labels[a[1]] - idx) * 4 if isinstance(a[1], str) else int(a[1])
                words.append(JAL(a[0], off))
                leans.append(f".JAL .x{a[0]} {off & 0x1FFFFF}#21")
            elif op in ("ADD", "SUB", "SLL", "SLT", "SLTU", "XOR", "SRL", "OR", "AND", "MUL", "DIV", "DIVU", "REMU"):
                fn = {"ADD": ADD, "SUB": SUB, "SLL": SLL, "SLT": SLT, "SLTU": SLTU, "XOR": XOR,
                      "SRL": SRL, "OR": OR, "AND": AND, "MUL": MUL, "DIV": DIV, "DIVU": DIVU, "REMU": REMU}[op]
                words.append(fn(a[0], a[1], a[2]))
                leans.append(f".{op} .x{a[0]} .x{a[1]} .x{a[2]}")
            elif op in ("ADDI", "SLTI", "SLTIU", "XORI", "ORI", "ANDI", "LD", "JALR"):
                fn = {"ADDI": ADDI, "SLTI": SLTI, "SLTIU": SLTIU, "XORI": XORI, "ORI": ORI,
                      "ANDI": ANDI, "LD": LD, "JALR": JALR}[op]
                words.append(fn(a[0], a[1], a[2]))
                leans.append(f".{op} .x{a[0]} .x{a[1]} {a[2] & 0xFFF}#12")
            elif op == "SD":
                words.append(SD(a[0], a[1], a[2]))
                leans.append(f".SD .x{a[0]} .x{a[1]} {a[2] & 0xFFF}#12")
            elif op in ("SLLI", "SRLI"):
                fn = {"SLLI": SLLI, "SRLI": SRLI}[op]
                words.append(fn(a[0], a[1], a[2]))
                leans.append(f".{op} .x{a[0]} .x{a[1]} {a[2] & 0x3F}#6")
            elif op == "LUI":
                words.append(LUI(a[0], a[1]))
                leans.append(f".LUI .x{a[0]} {a[1] & 0xFFFFF}#20")
            else:
                raise RuntimeError(f"unsupported v3 sym op: {op}")
        return words, leans

    @staticmethod
    def emit_fetch_lemmas(leans: List[str], include_fetch_at: bool = True) -> str:
        lines: List[str] = []
        if include_fetch_at:
            lines.extend([
                "private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)",
                "    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :",
                "    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by",
                "  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]",
                "",
            ])
        for k, ins in enumerate(leans):
            lines.append(
                f"private theorem hc_{k} : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * {k})) = some (encode ({ins})) :=\n"
                f"  fetch_at {k} _ ({ins}) rfl rfl (by decide)"
            )
        return "\n".join(lines) + "\n"


def compile_v3_bytes_filter(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    min_len = spec.min_len
    max_len = spec.max_len
    slope = spec.budget["linNum"]
    overhead = spec.budget["constVal"]

    words = [
        ADDI(5, 0, 0),       # 0  (pc+0):  x5 = out_len = 0
        # loop (w1, pc+4):
        LD(6, 10, 0),        # 1  (pc+4):  x6 = data[i]
        BLTU(6, 12, 16),     # 2  (pc+8):  if x6 < threshold goto skip (w6, pc+24)
        SD(16, 6, 0),        # 3  (pc+12): *ptr_out = x6
        ADDI(16, 16, 8),     # 4  (pc+16): ptr_out += 8
        ADDI(5, 5, 1),       # 5  (pc+20): out_len += 1
        # skip (w6, pc+24):
        ADDI(10, 10, 8),     # 6  (pc+24): ptr_in += 8
        ADDI(11, 11, -1),    # 7  (pc+28): rem -= 1
        BNE(11, 0, -28),     # 8  (pc+32): if rem != 0 goto loop (w1, pc+4)
        # epilogue (w9, pc+36):
        ADDI(10, 5, 0),      # 9  (pc+36): x10 = out_len
        JALR(0, 1, 0),       # 10 (pc+40): ret
    ]
    cost = CostBound.linear(4, 2, 2, 0, 2, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Core.DataAndStreams

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.DataAndStreams

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
{COMMON_PURE_HELPERS}

/-- Pure reference byte-buffer filter over `Wrela.Core.DataAndStreams.Bytes`. -/
def bytesFilter (bs : Bytes) (threshold : UInt8) : Bytes :=
  bs.filter (fun b => decide (threshold.toNat ≤ b.toNat))

/-- Architectural word-level filter matching `candidateWords` over `U64` byte slots. -/
def filterWords (xs : List Word) (threshold : Word) : List Word :=
  xs.filter (fun w => !BitVec.ult w threshold)

private theorem filterWords_length_le (xs : List Word) (t : Word) :
    (filterWords xs t).length ≤ xs.length :=
  List.length_filter_le _ _

/-- Spec `ensure` #1 & #2 on `Bytes`: exact count length, every output byte `≥ threshold`,
    and exact `Bytes ↔ List U64` round-trip via `unpackU64ToBytes_packBytesToU64`. -/
theorem bytesFilter_spec_ensures (bs : Bytes) (threshold : UInt8) (hlen : bs.length ≤ {max_len}) :
    (bytesFilter bs threshold).length = bs.countP (fun b => decide (threshold.toNat ≤ b.toNat)) ∧
    (∀ k (hk : k < (bytesFilter bs threshold).length),
      threshold.toNat ≤ (bytesFilter bs threshold)[k].toNat) ∧
    unpackU64ToBytes (packBytesToU64 (bytesFilter bs threshold)) = bytesFilter bs threshold := by
  refine ⟨by unfold bytesFilter; rw [List.countP_eq_length_filter], fun k hk => ?_, ?_⟩
  · have hmem : (bytesFilter bs threshold)[k] ∈ bytesFilter bs threshold := List.getElem_mem hk
    unfold bytesFilter at hmem
    rw [List.mem_filter] at hmem
    exact of_decide_eq_true hmem.2
  · have hle : (bytesFilter bs threshold).length ≤ bs.length := List.length_filter_le _ _
    exact unpackU64ToBytes_packBytesToU64 _ (by omega)

private theorem out_ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := by
  have h1 : 8 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hk) (by decide)
  have h2 : OUT_BASE.toNat + 8 * k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hk) _) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem out_ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have h2 : OUT_BASE.toNat + 8 * k + 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) _) 8) (by decide)
  rw [BitVec.toNat_add, out_ptr_toNat k (Nat.le_of_lt hk), h8, out_ptr_toNat (k + 1) hk, Nat.mod_eq_of_lt h2, Nat.mul_succ, Nat.add_assoc]

private theorem out_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 0#12) 8 = true := by
  rw [add_zero_imm, isValidAlignedAddr_eq_true, out_ptr_toNat k (Nat.le_of_lt hk)]
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hrb : RAM_BASE.toNat = 0x40000000 := rfl
  have hre : RAM_END.toNat = 0x40010000 := rfl
  unfold MAX_ARRAY_LEN at hk; omega

private theorem in_valid_dword_zero (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 0#12) 8 = true := by
  rw [add_zero_imm]
  exact inBase_valid_dword k hk

private theorem write_out_preserves_in (m : Word → BitVec 8) (outIdx inIdx : Nat) (v : Word)
    (ho : outIdx < MAX_ARRAY_LEN) (hi : inIdx < MAX_ARRAY_LEN) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * outIdx)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hinb : IN_BASE.toNat = 0x40000000 := rfl
  unfold MAX_ARRAY_LEN at ho hi
  apply readDword_writeDword_disjoint
  · rw [out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · right; rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega), out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega

private theorem write_out_preserves_earlier (m : Word → BitVec 8) (outIdx j : Nat) (v : Word)
    (ho : outIdx < MAX_ARRAY_LEN) (hj : j < outIdx) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * outIdx)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  unfold MAX_ARRAY_LEN at ho
  apply readDword_writeDword_disjoint
  · rw [out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [out_ptr_toNat j (by unfold MAX_ARRAY_LEN; omega)]; omega
  · right; rw [out_ptr_toNat j (by unfold MAX_ARRAY_LEN; omega), out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega

private theorem bv64_add_neg1 (k : Nat) (hk : 1 ≤ k) (hmax : k ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 0xfff#12 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_add, hm1, bv64_toNat_ofNat_lt k hmax, bv64_toNat_ofNat_lt (k - 1) (by omega)]
  unfold MAX_ARRAY_LEN at hmax; omega

private theorem bv64_add1 (k : Nat) (hmax : k < MAX_ARRAY_LEN) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1, bv64_toNat_ofNat_lt k (Nat.le_of_lt hmax), bv64_toNat_ofNat_lt (k + 1) hmax]
  unfold MAX_ARRAY_LEN at hmax; omega

private theorem filterWords_drop_succ (xs : List Word) (t : Word) (k : Nat) (hk : k < xs.length) :
    filterWords (xs.drop k) t =
      (if !BitVec.ult (xs[k]'hk) t then [xs[k]'hk] else []) ++ filterWords (xs.drop (k + 1)) t := by
  unfold filterWords
  rw [List.drop_eq_getElem_cons hk, List.filter_cons]
  cases (!BitVec.ult (xs[k]'hk) t) <;> simp

/-- Full RV64IM symbolic execution soundness for `bytes_filter`:
    for every input array `data` (`{min_len} ≤ data.length ≤ {max_len}`) and `threshold`,
    `candidateWords` halts at `HALT_ADDR` within `candidateCostBound`, returns the exact
    filtered length in `x10`, and writes the exact filtered sequence to `OUT_BASE`. -/
theorem candidate_v3_bytes_filter_correct
    (data : List Word) (threshold : Word)
    (hmin : {min_len} ≤ data.length) (hmax : data.length ≤ {max_len}) :
    candidateCostBound.valid ∧
    candidateWords.length ≤ MAX_V3_CODE_WORDS ∧
    ∃ steps s',
      stepN steps (initPureState candidateWords {{ arrays := [data], scalars := [threshold] }}) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval data.length) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (filterWords data threshold).length ∧
      readOutWordsAt OUT_BASE s'.mem (filterWords data threshold).length = filterWords data threshold := by
  have hmaxA : data.length ≤ MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
  refine ⟨by decide, by decide, ?_⟩
  have hc0  := fetch_at 0  _ (.ADDI .x5 .x0 0#12) rfl rfl (by decide)
  have hc1  := fetch_at 1  _ (.LD .x6 .x10 0#12) rfl rfl (by decide)
  have hc2  := fetch_at 2  _ (.BLTU .x6 .x12 16#13) rfl rfl (by decide)
  have hc3  := fetch_at 3  _ (.SD .x16 .x6 0#12) rfl rfl (by decide)
  have hc4  := fetch_at 4  _ (.ADDI .x16 .x16 8#12) rfl rfl (by decide)
  have hc5  := fetch_at 5  _ (.ADDI .x5 .x5 1#12) rfl rfl (by decide)
  have hc6  := fetch_at 6  _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
  have hc7  := fetch_at 7  _ (.ADDI .x11 .x11 0xfff#12) rfl rfl (by decide)
  have hc8  := fetch_at 8  _ (.BNE .x11 .x0 (BitVec.ofNat 13 (8192 - 28))) rfl rfl (by decide)
  have hc9  := fetch_at 9  _ (.ADDI .x10 .x5 0#12) rfl rfl (by decide)
  have hc10 := fetch_at 10 _ (.JALR .x0 .x1 0#12) rfl rfl (by decide)
  have hloop : ∀ (rem idx : Nat) (acc : List Word) (s : MachineState),
      1 ≤ rem → idx + rem = data.length → acc.length ≤ idx →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + 4#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = BitVec.ofNat 64 acc.length →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * idx) →
      s.getReg .x11 = BitVec.ofNat 64 rem →
      s.getReg .x12 = threshold →
      s.getReg .x16 = OUT_BASE + BitVec.ofNat 64 (8 * acc.length) →
      (∀ k (hk : k < data.length), idx ≤ k → readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = data[k]'hk) →
      (∀ j (hj : j < acc.length), readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = acc[j]'hj) →
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 36#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = BitVec.ofNat 64 (acc ++ filterWords (data.drop idx) threshold).length ∧
        (∀ j (hj : j < (acc ++ filterWords (data.drop idx) threshold).length),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
            (acc ++ filterWords (data.drop idx) threshold)[j]'hj) ∧
        s'.cost.le (s.cost + {{ alu := 4 * rem, mem := 2 * rem, branch := 2 * rem, mulDiv := 0 }}) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ hge; omega
    | succ r ih =>
      intro idx acc s _ hsum haccLe hsc hpc hx1 hx5 hx10 hx11 hx12 hx16 hin hout
      have hidx_lt : idx < data.length := by omega
      have hidx_max : idx < MAX_ARRAY_LEN := by omega
      have hacc_max : acc.length < MAX_ARRAY_LEN := by omega
      obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ :=
        mk_step_reg (by decide) (step_LD s .x6 .x10 0#12 (by rw [hsc, hpc]; exact hc1)
          (by rw [hx10]; exact in_valid_dword_zero idx hidx_max))
      have hp1 : s1.pc = CODE_BASE + 8#64 := by rw [hp1', hpc]; rfl
      have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
      have hs1_x6 : s1.getReg .x6 = data[idx]'hidx_lt := by
        rw [reg_eq hr1, hx10, add_zero_imm]; exact hin idx hidx_lt (Nat.le_refl _)
      have hs1_x12 : s1.getReg .x12 = threshold := by rw [reg_ne hr1 _ (by decide), hx12]
      -- Branch at w2 (BLTU x6, x12, 16) to reach w6 (skip)
      have hskip : ∀ (sm : MachineState) (acc' : List Word),
          acc' = acc ++ (if !BitVec.ult (data[idx]'hidx_lt) threshold then [data[idx]'hidx_lt] else []) →
          acc'.length ≤ idx + 1 →
          sm.code = loadWords CODE_BASE candidateWords →
          sm.pc = CODE_BASE + 24#64 →
          sm.getReg .x1 = HALT_ADDR →
          sm.getReg .x5 = BitVec.ofNat 64 acc'.length →
          sm.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * idx) →
          sm.getReg .x11 = BitVec.ofNat 64 (r + 1) →
          sm.getReg .x12 = threshold →
          sm.getReg .x16 = OUT_BASE + BitVec.ofNat 64 (8 * acc'.length) →
          (∀ k (hk : k < data.length), idx + 1 ≤ k → readDword sm.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = data[k]'hk) →
          (∀ j (hj : j < acc'.length), readDword sm.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = acc'[j]'hj) →
          ∃ steps s',
            stepN steps sm = some s' ∧
            s'.pc = CODE_BASE + 36#64 ∧
            s'.code = loadWords CODE_BASE candidateWords ∧
            s'.getReg .x1 = HALT_ADDR ∧
            s'.getReg .x5 = BitVec.ofNat 64 (acc ++ filterWords (data.drop idx) threshold).length ∧
            (∀ j (hj : j < (acc ++ filterWords (data.drop idx) threshold).length),
              readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
                (acc ++ filterWords (data.drop idx) threshold)[j]'hj) ∧
            s'.cost.le (sm.cost + {{ alu := 4 * r + 2, mem := 2 * r, branch := 2 * r + 1, mulDiv := 0 }}) := by
        intro sm acc' hacc' hacc'Le hscm hpcm hx1m hx5m hx10m hx11m hx12m hx16m hinm houtm
        obtain ⟨t1, ht1, htp1', htcd1', htm1', htco1, htr1⟩ :=
          mk_step_reg (by decide) (step_ADDI sm .x10 .x10 8#12 (by rw [hscm, hpcm]; exact hc6))
        have htp1 : t1.pc = CODE_BASE + 28#64 := by rw [htp1', hpcm]; rfl
        have htcd1 : t1.code = loadWords CODE_BASE candidateWords := by rw [htcd1', hscm]
        have ht1_x10 : t1.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (idx + 1)) := by
          rw [reg_eq htr1, hx10m]; exact ptr_add8 idx hidx_max
        obtain ⟨t2, ht2, htp2', htcd2', htm2', htco2, htr2⟩ :=
          mk_step_reg (by decide) (step_ADDI t1 .x11 .x11 0xfff#12 (by rw [htcd1, htp1]; exact hc7))
        have htp2 : t2.pc = CODE_BASE + 32#64 := by rw [htp2', htp1]; rfl
        have htcd2 : t2.code = loadWords CODE_BASE candidateWords := by rw [htcd2', htcd1]
        have ht2_x11 : t2.getReg .x11 = BitVec.ofNat 64 r := by
          rw [reg_eq htr2, reg_ne htr1 _ (by decide), hx11m]
          exact bv64_add_neg1 (r + 1) (by omega) (by omega)
        have ht3_raw := step_BNE t2 .x11 .x0 (BitVec.ofNat 13 (8192 - 28))
          (by rw [htcd2, htp2]; exact hc8) (by decide) (fun _ => by rw [htp2]; rfl)
        have hsplit : acc ++ filterWords (data.drop idx) threshold = acc' ++ filterWords (data.drop (idx + 1)) threshold := by
          rw [filterWords_drop_succ data threshold idx hidx_lt, hacc', List.append_assoc]
        cases r with
        | zero =>
          have hne_f : (t2.getReg .x11 != t2.getReg .x0) = false := by rw [ht2_x11]; rfl
          rw [hne_f] at ht3_raw; simp only [Bool.false_eq_true, ↓reduceIte] at ht3_raw
          obtain ⟨t3, ht3, htp3', htcd3', htm3', htco3, htr3⟩ := mk_step_pc ht3_raw
          have hdrop_nil : data.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
          have htot : acc ++ filterWords (data.drop idx) threshold = acc' := by
            rw [hsplit, hdrop_nil]; simp [filterWords]
          refine ⟨3, t3,
            by rw [stepN_cons 2 sm t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3, stepN_zero],
            by rw [htp3', htp2]; rfl, by rw [htcd3', htcd2],
            by rw [htr3, reg_ne htr2 _ (by decide), reg_ne htr1 _ (by decide), hx1m],
            by rw [htr3, reg_ne htr2 _ (by decide), reg_ne htr1 _ (by decide), hx5m, htot],
            fun j hj => by
              rw [htm3', htm2', htm1']
              have hj' : j < acc'.length := by simpa [htot] using hj
              have := houtm j hj'
              simpa [htot] using this, ?_⟩
          rw [htco3, htco2, htco1, CostVec.add_assoc, CostVec.add_assoc]
          exact CostVec.le_refl _
        | succ r' =>
          have hne_t : (t2.getReg .x11 != t2.getReg .x0) = true := by
            rw [ht2_x11, MachineState.getReg_x0, bne_iff_ne]
            intro hz
            have htn := congrArg BitVec.toNat hz
            rw [bv64_toNat_ofNat_lt (r' + 1) (by omega)] at htn
            have h0 : (0#64 : Word).toNat = 0 := rfl
            omega
          rw [hne_t] at ht3_raw; simp only [↓reduceIte] at ht3_raw
          obtain ⟨t3, ht3, htp3', htcd3', htm3', htco3, htr3⟩ := mk_step_pc ht3_raw
          obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, houte, hcoe⟩ :=
            ih (idx + 1) acc' t3 (by omega) (by omega) hacc'Le
              (by rw [htcd3', htcd2]) (by rw [htp3', htp2]; rfl)
              (by rw [htr3, reg_ne htr2 _ (by decide), reg_ne htr1 _ (by decide), hx1m])
              (by rw [htr3, reg_ne htr2 _ (by decide), reg_ne htr1 _ (by decide), hx5m])
              (by rw [htr3, reg_ne htr2 _ (by decide), ht1_x10])
              (by rw [htr3, ht2_x11])
              (by rw [htr3, reg_ne htr2 _ (by decide), reg_ne htr1 _ (by decide), hx12m])
              (by rw [htr3, reg_ne htr2 _ (by decide), reg_ne htr1 _ (by decide), hx16m])
              (fun k hk hle => by rw [htm3', htm2', htm1']; exact hinm k hk hle)
              (fun j hj => by rw [htm3', htm2', htm1']; exact houtm j hj)
          refine ⟨3 + str, se,
            stepN_trans (by rw [stepN_cons 2 sm t1 ht1, stepN_cons 1 t1 t2 ht2, stepN_cons 0 t2 t3 ht3, stepN_zero]) hrr,
            hpe, hce, hx1e, by rw [hsplit]; exact hx5e,
            fun j hj => by
              have hj' : j < (acc' ++ filterWords (data.drop (idx + 1)) threshold).length := by
                simpa [hsplit] using hj
              have := houte j hj'
              simpa [hsplit] using this, ?_⟩
          rw [htco3, htco2, htco1] at hcoe
          obtain ⟨ha, hm, hb, hd⟩ := hcoe
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      have hs2_raw := step_BLTU s1 .x6 .x12 16#13 (by rw [hcd1, hp1]; exact hc2) (by decide) (fun _ => by rw [hp1]; rfl)
      cases hlt : BitVec.ult (data[idx]'hidx_lt) threshold with
      | true =>
        have hbltu : BitVec.ult (s1.getReg .x6) (s1.getReg .x12) = true := by rw [hs1_x6, hs1_x12, hlt]
        rw [hbltu] at hs2_raw; simp only [↓reduceIte] at hs2_raw
        obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
        obtain ⟨st_sk, se, hsk, hpe, hce, hx1e, hx5e, houte, hcoe⟩ :=
          hskip s2 acc (by simp [hlt]) (by omega)
            (by rw [hcd2', hcd1]) (by rw [hp2', hp1]; rfl)
            (by rw [hr2, reg_ne hr1 _ (by decide), hx1])
            (by rw [hr2, reg_ne hr1 _ (by decide), hx5])
            (by rw [hr2, reg_ne hr1 _ (by decide), hx10])
            (by rw [hr2, reg_ne hr1 _ (by decide), hx11])
            (by rw [hr2, hs1_x12])
            (by rw [hr2, reg_ne hr1 _ (by decide), hx16])
            (fun k hk hle => by rw [hm2', hm1']; exact hin k hk (by omega))
            (fun j hj => by rw [hm2', hm1']; exact hout j hj)
        refine ⟨2 + st_sk, se,
          stepN_trans (by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero]) hsk,
          hpe, hce, hx1e, hx5e, houte, ?_⟩
        rw [hco2, hco1] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
      | false =>
        have hbltu : BitVec.ult (s1.getReg .x6) (s1.getReg .x12) = false := by rw [hs1_x6, hs1_x12, hlt]
        rw [hbltu] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
        obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
        have hp2 : s2.pc = CODE_BASE + 12#64 := by rw [hp2', hp1]; rfl
        have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        have hs2_x16 : s2.getReg .x16 = OUT_BASE + BitVec.ofNat 64 (8 * acc.length) := by
          rw [hr2, reg_ne hr1 _ (by decide), hx16]
        obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ :=
          mk_step_mem (step_SD s2 .x16 .x6 0#12 (by rw [hcd2, hp2]; exact hc3)
            (by rw [hs2_x16]; exact out_valid_dword acc.length hacc_max))
        have hp3 : s3.pc = CODE_BASE + 16#64 := by rw [hp3', hp2]; rfl
        have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
        obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
          mk_step_reg (by decide) (step_ADDI s3 .x16 .x16 8#12 (by rw [hcd3, hp3]; exact hc4))
        have hp4 : s4.pc = CODE_BASE + 20#64 := by rw [hp4', hp3]; rfl
        have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
        obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ :=
          mk_step_reg (by decide) (step_ADDI s4 .x5 .x5 1#12 (by rw [hcd4, hp4]; exact hc5))
        have hp5 : s5.pc = CODE_BASE + 24#64 := by rw [hp5', hp4]; rfl
        have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
        let acc' := acc ++ [data[idx]'hidx_lt]
        have hlen' : acc'.length = acc.length + 1 := by simp [acc']
        have hm_eq : s5.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * acc.length)) (data[idx]'hidx_lt) := by
          rw [hm5', hm4', hm3', hm2', hm1', hs2_x16, add_zero_imm, hr2, hs1_x6]
        obtain ⟨st_sk, se, hsk, hpe, hce, hx1e, hx5e, houte, hcoe⟩ :=
          hskip s5 acc' (by simp [acc', hlt]) (by omega)
            hcd5 hp5
            (by rw [reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), hr3, hr2, reg_ne hr1 _ (by decide), hx1])
            (by rw [reg_eq hr5, reg_ne hr4 _ (by decide), hr3, hr2, reg_ne hr1 _ (by decide), hx5, hlen']; exact bv64_add1 acc.length hacc_max)
            (by rw [reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), hr3, hr2, reg_ne hr1 _ (by decide), hx10])
            (by rw [reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), hr3, hr2, reg_ne hr1 _ (by decide), hx11])
            (by rw [reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), hr3, hr2, hs1_x12])
            (by rw [reg_ne hr5 _ (by decide), reg_eq hr4, hr3, hs2_x16, hlen']; exact out_ptr_add8 acc.length hacc_max)
            (fun k hk hle => by rw [hm_eq, write_out_preserves_in _ acc.length k _ hacc_max (by omega)]; exact hin k hk (by omega))
            (fun j hj => by
              rw [hm_eq]
              by_cases hjeq : j = acc.length
              · subst hjeq; rw [readDword_writeDword_same]; simp [acc']
              · have hjlt : j < acc.length := by omega
                rw [write_out_preserves_earlier _ acc.length j _ hacc_max hjlt, hout j hjlt]
                simp [acc', List.getElem_append_left hjlt])
        refine ⟨5 + st_sk, se,
          stepN_trans (by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]) hsk,
          hpe, hce, hx1e, hx5e, houte, ?_⟩
        rw [hco5, hco4, hco3, hco2, hco1] at hcoe; obtain ⟨ha, hm, hb, hd⟩ := hcoe
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initPureState candidateWords {{ arrays := [data], scalars := [threshold] }}
  obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hc0))
  obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, houtd, hcod⟩ :=
    hloop data.length 0 [] p1 (by omega) (by omega) (Nat.zero_le _)
      (by rw [hcd1']; rfl) (by rw [hp1']; rfl)
      (by rw [reg_ne hr1 _ (by decide)]; rfl)
      (by rw [reg_eq hr1]; rfl)
      (by rw [reg_ne hr1 _ (by decide)]; simp [s0])
      (by rw [reg_ne hr1 _ (by decide)]; simp [s0, pureMetaArgs])
      (by rw [reg_ne hr1 _ (by decide)]; simp [s0, pureMetaArgs])
      (by rw [reg_ne hr1 _ (by decide)]; simp [s0])
      (fun k hk _ => by rw [hm1']; simp only [s0, initPureState_mem, List.flatten_cons, List.flatten_nil, List.append_nil]; exact readDword_initPureMem data k hk hmaxA)
      (fun j hj => by simp at hj)
  obtain ⟨e1, he1, hep1', hecd1', hem1', heco1, her1⟩ :=
    mk_step_reg (by decide) (step_ADDI sd .x10 .x5 0#12 (by rw [hcd, hpd]; exact hc9))
  have hep1 : e1.pc = CODE_BASE + 40#64 := by rw [hep1', hpd]; rfl
  have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [reg_ne her1 _ (by decide), hx1d]
  have he2_raw := step_JALR e1 .x0 .x1 0#12 (by rw [hecd1', hcd, hep1]; exact hc10) (by rw [he1_x1]; rfl)
  simp only [MachineState.setReg_x0] at he2_raw
  obtain ⟨e2, he2, hep2', _, hem2', heco2, her2⟩ := mk_step_pc he2_raw
  refine ⟨(1 + stl) + 2, e2,
    stepN_trans (stepN_trans (by rw [stepN_cons 0 s0 p1 hp0, stepN_zero]) hrl)
      (by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 e2 he2, stepN_zero]),
    by rw [hep2', he1_x1]; rfl, ?_, ?_, ?_⟩
  · rw [heco2, heco1]; rw [hco1] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, s0] at ha hm hb hd ⊢ <;> omega
  · rw [her2, reg_eq her1, hx5d, add_zero_imm]; simp
  · apply List.ext_getElem
    · simp [readOutWordsAt_length]
    · intro j hj1 hj2
      rw [readOutWordsAt_getElem OUT_BASE e2.mem _ j hj2, hem2', hem1']
      simpa using houtd j (by simpa using hj2)

theorem candidate_v3_within_budget :
    candidateCostBound.valid ∧
    ∀ n, {min_len} ≤ n → n ≤ {max_len} →
      candidateCostBound.totalSteps n ≤ {slope} * n + {overhead} := by
  refine ⟨by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    candidateCostBound, ceilDiv_one]
  omega
"""
    return words, cost, sol


def compile_v3_rmq_pg_worker(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    budget_const = spec.budget["constVal"]
    max_effects = spec.extra.get("max_effects", 4)

    # 3-word machine state: [processed_mask, has_inflight, inflight_tag]
    # cmd 0: begin_delivery(a0=tag, a1=msg_id, a2=payload) -> emits 3 effects (pg_begin, pg_upsert, pg_commit)
    # cmd 1: ack_duplicate(a0=tag, a1=msg_id)              -> emits 1 effect  (rmq_ack), 0 DB writes
    # cmd 2: on_pg_commit_result(a0=tx_id, a1=outcome, a2=msg_id)
    #        outcome == 1 -> set bit(mask, msg_id), clear inflight, emit rmq_ack(3) (1 eff)
    #        outcome != 1 -> keep mask unchanged, clear inflight, emit pg_rollback(4) + rmq_nack_requeue(5) (2 eff)
    a = _V3SymAsm()
    # Prologue (0..2): load 3 state words
    a.emit("LD", 5, 10, 0)            # 0: x5 = processed_mask
    a.emit("LD", 6, 10, 8)            # 1: x6 = has_inflight
    a.emit("LD", 7, 10, 16)           # 2: x7 = inflight_tag
    a.emit("BNE", 12, 0, "chk1")      # 3: dispatch cmd == 0
    # === cmd 0: begin_delivery ===
    a.emit("BNE", 6, 0, "rej")        # 4: require !has_inflight
    a.emit("BEQ", 13, 0, "rej")       # 5: require delivery_tag > 0
    a.emit("ADDI", 28, 0, 64)         # 6
    a.emit("BGEU", 14, 28, "rej")     # 7: require msg_id < 64
    a.emit("SRL", 28, 5, 14)          # 8
    a.emit("ANDI", 28, 28, 1)         # 9
    a.emit("BNE", 28, 0, "rej")       # 10: require !bit(processed_mask, msg_id)
    a.emit("ADDI", 6, 0, 1)           # 11: has_inflight = 1
    a.emit("ADDI", 7, 13, 0)          # 12: inflight_tag = delivery_tag
    i_c0_st = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8)
    a.emit("SD", 16, 7, 16)
    # Emit 3 ordered effects: pg_begin(0), pg_upsert(1), pg_commit(2)
    i_c0_e0 = a.emit("ADDI", 28, 0, 0)
    a.emit("SD", 17, 28, 0); a.emit("SD", 17, 13, 8); a.emit("SD", 17, 0, 16); a.emit("SD", 17, 0, 24)
    i_c0_e1 = a.emit("ADDI", 28, 0, 1)
    a.emit("SD", 17, 28, 32); a.emit("SD", 17, 13, 40); a.emit("SD", 17, 14, 48); a.emit("SD", 17, 15, 56)
    i_c0_e2 = a.emit("ADDI", 28, 0, 2)
    a.emit("SD", 17, 28, 64); a.emit("SD", 17, 13, 72); a.emit("SD", 17, 0, 80); a.emit("SD", 17, 0, 88)
    i_c0_ep = a.emit("ADDI", 10, 0, 0)
    a.emit("ADDI", 11, 0, 0)
    a.emit("ADDI", 12, 0, 3)
    a.emit("JALR", 0, 1, 0)
    # === cmd 1: ack_duplicate ===
    i_chk1 = a.label("chk1")
    a.emit("ADDI", 28, 0, 1)
    a.emit("BNE", 12, 28, "chk2")
    a.emit("BEQ", 13, 0, "rej")       # require delivery_tag > 0
    a.emit("ADDI", 28, 0, 64)
    a.emit("BGEU", 14, 28, "rej")     # require msg_id < 64
    a.emit("SRL", 28, 5, 14)
    a.emit("ANDI", 28, 28, 1)
    a.emit("BEQ", 28, 0, "rej")       # require bit(processed_mask, msg_id) == 1
    i_c1_st = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8)
    a.emit("SD", 16, 7, 16)
    i_c1_e0 = a.emit("ADDI", 28, 0, 3)
    a.emit("SD", 17, 28, 0); a.emit("SD", 17, 13, 8); a.emit("SD", 17, 0, 16); a.emit("SD", 17, 0, 24)
    i_c1_ep = a.emit("ADDI", 10, 0, 0)
    a.emit("ADDI", 11, 0, 0)
    a.emit("ADDI", 12, 0, 1)
    a.emit("JALR", 0, 1, 0)
    # === cmd 2: on_pg_commit_result ===
    i_chk2 = a.label("chk2")
    a.emit("ADDI", 28, 0, 2)
    a.emit("BNE", 12, 28, "rej")
    a.emit("BEQ", 6, 0, "rej")        # require has_inflight
    a.emit("BNE", 13, 7, "rej")       # require tx_id == inflight_tag
    a.emit("ADDI", 28, 0, 64)
    a.emit("BGEU", 15, 28, "rej")     # require msg_id < 64
    a.emit("ADDI", 28, 0, 1)
    a.emit("BNE", 14, 28, "rollback")
    # Committed path
    a.emit("ADDI", 28, 0, 1)
    a.emit("SLL", 28, 28, 15)
    a.emit("OR", 5, 5, 28)
    a.emit("ADDI", 6, 0, 0)
    a.emit("ADDI", 7, 0, 0)
    i_cm_st = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8)
    a.emit("SD", 16, 7, 16)
    i_cm_e0 = a.emit("ADDI", 28, 0, 3)
    a.emit("SD", 17, 28, 0); a.emit("SD", 17, 13, 8); a.emit("SD", 17, 0, 16); a.emit("SD", 17, 0, 24)
    i_cm_ep = a.emit("ADDI", 10, 0, 0)
    a.emit("ADDI", 11, 0, 0)
    a.emit("ADDI", 12, 0, 1)
    a.emit("JALR", 0, 1, 0)
    # Rollback/timeout path
    i_rb = a.label("rollback")
    a.emit("ADDI", 6, 0, 0)
    a.emit("ADDI", 7, 0, 0)
    i_rb_st = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8)
    a.emit("SD", 16, 7, 16)
    i_rb_e0 = a.emit("ADDI", 28, 0, 4)
    a.emit("SD", 17, 28, 0); a.emit("SD", 17, 13, 8); a.emit("SD", 17, 0, 16); a.emit("SD", 17, 0, 24)
    i_rb_e1 = a.emit("ADDI", 28, 0, 5)
    a.emit("SD", 17, 28, 32); a.emit("SD", 17, 13, 40); a.emit("SD", 17, 0, 48); a.emit("SD", 17, 0, 56)
    i_rb_ep = a.emit("ADDI", 10, 0, 0)
    a.emit("ADDI", 11, 0, 0)
    a.emit("ADDI", 12, 0, 2)
    a.emit("JALR", 0, 1, 0)
    # === reject ===
    i_rej = a.label("rej")
    a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8)
    a.emit("SD", 16, 7, 16)
    i_rej_ep = a.emit("ADDI", 10, 0, 1)
    a.emit("ADDI", 11, 0, 0)
    a.emit("ADDI", 12, 0, 0)
    a.emit("JALR", 0, 1, 0)

    words, leans = a.resolve()
    cost = CostBound.linear(0, 24, 0, 20, 0, 10, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    fetch_block = _V3SymAsm.emit_fetch_lemmas(leans)

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Core.RelationsAndOwnership

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.RelationsAndOwnership

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
{fetch_block}
private theorem pc_add4 (k : Nat) (hk : k < 200) :
    (CODE_BASE + BitVec.ofNat 64 (4 * k)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  have h4 : (4#64 : Word).toNat = 4 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hcb, h4]; omega

private theorem sext12_small (v : Nat) (hv : v < 2048) :
    BitVec.signExtend 64 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 12 v).toNat = v := Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, hto]; exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, hto, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem out_valid_3 (j : Nat) (hj : j < 3) :
    isValidAlignedAddr (OUT_BASE + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * j))) 8 = true := by
  rw [sext12_small (8 * j) (by omega)]; exact outBase_valid_dword j (by unfold MAX_ARRAY_LEN; omega)

private theorem eff_valid_slot (w : Nat) (hw : w < 12) :
    isValidAlignedAddr (EFFECT_BASE + BitVec.signExtend 64 (BitVec.ofNat 12 (8 * w))) 8 = true := by
  rw [sext12_small (8 * w) (by omega)]; exact effectBase_valid_dword w (by unfold MAX_EFFECTS; omega)

private theorem write_eff_preserves_out3 (m : Word → BitVec 8) (w : Nat) (v : Word) (hw : w < 12) :
    readOutWordsAt OUT_BASE (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * w)) v) 3 =
      readOutWordsAt OUT_BASE m 3 := by
  apply List.ext_getElem
  · simp [readOutWordsAt_length]
  · intro j hj1 _
    have hj : j < 3 := by simpa [readOutWordsAt_length] using hj1
    rw [readOutWordsAt_getElem OUT_BASE _ 3 j hj, readOutWordsAt_getElem OUT_BASE _ 3 j hj]
    apply readDword_writeDword_disjoint
    · simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [OUT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · right; simp only [EFFECT_BASE, OUT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem write_eff_word_disjoint (m : Word → BitVec 8) (w1 w2 : Nat) (v : Word)
    (h1 : w1 < 12) (h2 : w2 < 12) (hne : w1 ≠ w2) :
    readDword (writeDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * w1)) v)
      (EFFECT_BASE + BitVec.ofNat 64 (8 * w2)) =
      readDword m (EFFECT_BASE + BitVec.ofNat 64 (8 * w2)) := by
  apply readDword_writeDword_disjoint
  · simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · by_cases hlt : w1 < w2
    · left; simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · right; simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Shared 3-step prologue loading `[mask, infl, tag]` into `(x5, x6, x7)`. -/
private theorem exec_prologue (mask infl tag cmd a0 a1 a2 : Word) :
    ∃ s3,
      stepN 3 (initMachineState candidateWords [mask, infl, tag] cmd a0 a1 a2) = some s3 ∧
      s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) ∧
      s3.code = loadWords CODE_BASE candidateWords ∧
      s3.cost = {{ mem := 3 }} ∧
      s3.getReg .x1 = HALT_ADDR ∧
      s3.getReg .x5 = mask ∧
      s3.getReg .x6 = infl ∧
      s3.getReg .x7 = tag ∧
      s3.getReg .x12 = cmd ∧
      s3.getReg .x13 = a0 ∧
      s3.getReg .x14 = a1 ∧
      s3.getReg .x15 = a2 ∧
      s3.getReg .x16 = OUT_BASE ∧
      s3.getReg .x17 = EFFECT_BASE := by
  let s0 := initMachineState candidateWords [mask, infl, tag] cmd a0 a1 a2
  obtain ⟨s1, h0, hp1', hcd1', hm1', hc1, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12
      (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hc_0)
      (by change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 0#12) 8 = true; decide))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  have hx5_1 : s1.getReg .x5 = mask := by
    rw [reg_eq hr1]
    change readDword (initMemWords IN_BASE [mask, infl, tag]) (IN_BASE + BitVec.ofNat 64 (8 * 0)) = mask
    rw [readDword_initPureMem [mask, infl, tag] 0 (by simp) (by simp [MAX_ARRAY_LEN])]; rfl
  obtain ⟨s2, h1, hp2', hcd2', hm2', hc2, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12 (by rw [hcd1', hp1]; exact hc_1)
      (by rw [reg_ne hr1 _ (by decide)]; change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 8#12) 8 = true; decide))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; decide
  have hx6_2 : s2.getReg .x6 = infl := by
    rw [reg_eq hr2, hm1', reg_ne hr1 _ (by decide)]
    change readDword (initMemWords IN_BASE [mask, infl, tag]) (IN_BASE + BitVec.ofNat 64 (8 * 1)) = infl
    rw [readDword_initPureMem [mask, infl, tag] 1 (by simp) (by simp [MAX_ARRAY_LEN])]; rfl
  obtain ⟨s3, h2, hp3', hcd3', _, hc3, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12 (by rw [hcd2', hcd1', hp2]; exact hc_2)
      (by rw [reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 16#12) 8 = true; decide))
  have hx7_3 : s3.getReg .x7 = tag := by
    rw [reg_eq hr3, hm2', hm1', reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]
    change readDword (initMemWords IN_BASE [mask, infl, tag]) (IN_BASE + BitVec.ofNat 64 (8 * 2)) = tag
    rw [readDword_initPureMem [mask, infl, tag] 2 (by simp) (by simp [MAX_ARRAY_LEN])]; rfl
  refine ⟨s3,
    by rw [stepN_cons 2 s0 s1 h0, stepN_cons 1 s1 s2 h1, stepN_cons 0 s2 s3 h2, stepN_zero],
    by rw [hp3', hp2]; decide,
    by rw [hcd3', hcd2', hcd1']; rfl,
    by rw [hc3, hc2, hc1]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), hx5_1],
    by rw [reg_ne hr3 _ (by decide), hx6_2],
    hx7_3,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl⟩

private theorem out_slot3_disjoint (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) v) (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hpi : (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat = OUT_BASE.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpj : (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat = OUT_BASE.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply readDword_writeDword_disjoint
  · rw [hpi]; omega
  · rw [hpj]; omega
  · rw [hpi, hpj]; omega

/-- Shared 3-step state store writing `(x5, x6, x7)` to `OUT_BASE[0..2]`. -/
private theorem exec_store3 (s : MachineState) (k : Nat) (hk : k < 150)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hf0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode (.SD .x16 .x5 0#12)))
    (hf1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) = some (encode (.SD .x16 .x6 8#12)))
    (hf2 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) = some (encode (.SD .x16 .x7 16#12))) :
    ∃ s',
      stepN 3 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s.cost + {{ mem := 3 }} ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [s.getReg .x5, s.getReg .x6, s.getReg .x7] := by
  obtain ⟨s1, h0, hp1', hcd1', hm1', hc1, hr1⟩ :=
    mk_step_mem (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hf0) (by rw [hx16]; decide))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc]; exact pc_add4 k (by omega)
  obtain ⟨s2, h1, hp2', hcd2', hm2', hc2, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 .x6 8#12 (by rw [hcd1', hsc, hp1]; exact hf1) (by rw [hr1, hx16]; decide))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1]; exact pc_add4 (k + 1) (by omega)
  obtain ⟨s3, h2, hp3', hcd3', hm3', hc3, hr3⟩ :=
    mk_step_mem (step_SD s2 .x16 .x7 16#12 (by rw [hcd2', hcd1', hsc, hp2]; exact hf2) (by rw [hr2, hr1, hx16]; decide))
  have hm3 : s3.mem = writeDword (writeDword (writeDword s.mem
      (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (s.getReg .x5))
      (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (s.getReg .x6))
      (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (s.getReg .x7) := by
    simp only [hm3', hm2', hm1', hr2, hr1, hx16]; rfl
  refine ⟨s3,
    by rw [stepN_cons 2 s s1 h0, stepN_cons 1 s1 s2 h1, stepN_cons 0 s2 s3 h2, stepN_zero],
    by rw [hp3', hp2]; exact pc_add4 (k + 2) (by omega),
    by rw [hcd3', hcd2', hcd1', hsc],
    by rw [hc3, hc2, hc1, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    fun r => by rw [hr3, hr2, hr1], ?_⟩
  change [readDword s3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword s3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword s3.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2))] = _
  rw [hm3]
  rw [out_slot3_disjoint _ 2 0 _ (by decide) (by decide) (by decide),
      out_slot3_disjoint _ 1 0 _ (by decide) (by decide) (by decide),
      readDword_writeDword_same,
      out_slot3_disjoint _ 2 1 _ (by decide) (by decide) (by decide),
      readDword_writeDword_same,
      readDword_writeDword_same]

/-- Shared 5-step effect emitter writing one `EffectRecord` to `EFFECT_BASE + 32 * slot`
    while strictly preserving `OUT_BASE[0..2]` and all earlier effect slots `< slot`. -/
private theorem exec_emit_eff (s : MachineState) (k slot tag : Nat) (r1 r2 r3 : Reg)
    (hk : k < 150) (hslot : slot < 3) (htag : tag < 64)
    (hr1ne : r1 ≠ .x28) (hr2ne : r2 ≠ .x28) (hr3ne : r3 ≠ .x28)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hf0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
           some (encode (.ADDI .x28 .x0 (BitVec.ofNat 12 tag))))
    (hf1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) =
           some (encode (.SD .x17 .x28 (BitVec.ofNat 12 (32 * slot)))))
    (hf2 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) =
           some (encode (.SD .x17 r1 (BitVec.ofNat 12 (32 * slot + 8)))))
    (hf3 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) =
           some (encode (.SD .x17 r2 (BitVec.ofNat 12 (32 * slot + 16)))))
    (hf4 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 4))) =
           some (encode (.SD .x17 r3 (BitVec.ofNat 12 (32 * slot + 24))))) :
    ∃ s',
      stepN 5 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s.cost + {{ alu := 1, mem := 4 }} ∧
      (∀ r, r ≠ .x28 → s'.getReg r = s.getReg r) ∧
      readOutWordsAt OUT_BASE s'.mem 3 = readOutWordsAt OUT_BASE s.mem 3 ∧
      readEffectAt EFFECT_BASE s'.mem slot =
        {{ tag := BitVec.ofNat 64 tag, arg0 := s.getReg r1, arg1 := s.getReg r2, arg2 := s.getReg r3 }} ∧
      (∀ j, j < slot → readEffectAt EFFECT_BASE s'.mem j = readEffectAt EFFECT_BASE s.mem j) := by
  have hs0 : BitVec.signExtend 64 (BitVec.ofNat 12 (32 * slot)) = BitVec.ofNat 64 (8 * (4 * slot)) := by
    rw [sext12_small (32 * slot) (by omega)]; congr 1; omega
  have hs1 : BitVec.signExtend 64 (BitVec.ofNat 12 (32 * slot + 8)) = BitVec.ofNat 64 (8 * (4 * slot + 1)) := by
    rw [sext12_small (32 * slot + 8) (by omega)]; congr 1; omega
  have hs2 : BitVec.signExtend 64 (BitVec.ofNat 12 (32 * slot + 16)) = BitVec.ofNat 64 (8 * (4 * slot + 2)) := by
    rw [sext12_small (32 * slot + 16) (by omega)]; congr 1; omega
  have hs3 : BitVec.signExtend 64 (BitVec.ofNat 12 (32 * slot + 24)) = BitVec.ofNat 64 (8 * (4 * slot + 3)) := by
    rw [sext12_small (32 * slot + 24) (by omega)]; congr 1; omega
  obtain ⟨s1, h0, hp1', hcd1', hm1', hc1, hr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s .x28 .x0 (BitVec.ofNat 12 tag) (by rw [hsc, hpc]; exact hf0))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc]; exact pc_add4 k (by omega)
  have hx28_1 : s1.getReg .x28 = BitVec.ofNat 64 tag := by
    rw [reg_eq hr1, MachineState.getReg_x0, BitVec.zero_add]; exact sext12_small tag (by omega)
  have hx17_1 : s1.getReg .x17 = EFFECT_BASE := by rw [reg_ne hr1 _ (by decide), hx17]
  obtain ⟨s2, h1, hp2', hcd2', hm2', hc2, hr2⟩ :=
    mk_step_mem (step_SD s1 .x17 .x28 (BitVec.ofNat 12 (32 * slot)) (by rw [hcd1', hsc, hp1]; exact hf1)
      (by rw [hx17_1, hs0]; exact effectBase_valid_dword (4 * slot) (by unfold MAX_EFFECTS; omega)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1]; exact pc_add4 (k + 1) (by omega)
  obtain ⟨s3, h2, hp3', hcd3', hm3', hc3, hr3⟩ :=
    mk_step_mem (step_SD s2 .x17 r1 (BitVec.ofNat 12 (32 * slot + 8)) (by rw [hcd2', hcd1', hsc, hp2]; exact hf2)
      (by rw [hr2, hx17_1, hs1]; exact effectBase_valid_dword (4 * slot + 1) (by unfold MAX_EFFECTS; omega)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2]; exact pc_add4 (k + 2) (by omega)
  obtain ⟨s4, h3, hp4', hcd4', hm4', hc4, hr4⟩ :=
    mk_step_mem (step_SD s3 .x17 r2 (BitVec.ofNat 12 (32 * slot + 16)) (by rw [hcd3', hcd2', hcd1', hsc, hp3]; exact hf3)
      (by rw [hr3, hr2, hx17_1, hs2]; exact effectBase_valid_dword (4 * slot + 2) (by unfold MAX_EFFECTS; omega)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3]; exact pc_add4 (k + 3) (by omega)
  obtain ⟨s5, h4, hp5', hcd5', hm5', hc5, hr5⟩ :=
    mk_step_mem (step_SD s4 .x17 r3 (BitVec.ofNat 12 (32 * slot + 24)) (by rw [hcd4', hcd3', hcd2', hcd1', hsc, hp4]; exact hf4)
      (by rw [hr4, hr3, hr2, hx17_1, hs3]; exact effectBase_valid_dword (4 * slot + 3) (by unfold MAX_EFFECTS; omega)))
  have hm5 : s5.mem = writeDword (writeDword (writeDword (writeDword s.mem
      (EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * slot))) (BitVec.ofNat 64 tag))
      (EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * slot + 1))) (s.getReg r1))
      (EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * slot + 2))) (s.getReg r2))
      (EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * slot + 3))) (s.getReg r3) := by
    simp only [hm5', hm4', hm3', hm2', hm1', hr4, hr3, hr2, hx17_1, hx28_1, hs0, hs1, hs2, hs3,
        reg_ne hr1 r1 hr1ne, reg_ne hr1 r2 hr2ne, reg_ne hr1 r3 hr3ne]
  have heff_a1 : ∀ (s' : Nat), EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * s')) + 8#64 =
      EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * s' + 1)) := by
    intro s'; apply BitVec.eq_of_toNat_eq; simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have heff_a2 : ∀ (s' : Nat), EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * s')) + 16#64 =
      EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * s' + 2)) := by
    intro s'; apply BitVec.eq_of_toNat_eq; simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have heff_a3 : ∀ (s' : Nat), EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * s')) + 24#64 =
      EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * s' + 3)) := by
    intro s'; apply BitVec.eq_of_toNat_eq; simp only [EFFECT_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨s5,
    by rw [stepN_cons 4 s s1 h0, stepN_cons 3 s1 s2 h1, stepN_cons 2 s2 s3 h2, stepN_cons 1 s3 s4 h3, stepN_cons 0 s4 s5 h4, stepN_zero],
    by rw [hp5', hp4]; exact pc_add4 (k + 4) (by omega),
    by rw [hcd5', hcd4', hcd3', hcd2', hcd1', hsc],
    by rw [hc5, hc4, hc3, hc2, hc1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    fun r hne => by rw [hr5, hr4, hr3, hr2, reg_ne hr1 r hne],
    by rw [hm5, write_eff_preserves_out3 _ _ _ (by omega), write_eff_preserves_out3 _ _ _ (by omega),
           write_eff_preserves_out3 _ _ _ (by omega), write_eff_preserves_out3 _ _ _ (by omega)],
    ?_, ?_⟩
  · unfold readEffectAt; dsimp only
    have a0 : EFFECT_BASE + BitVec.ofNat 64 (32 * slot) = EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * slot)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hm5, a0, heff_a1 slot, heff_a2 slot, heff_a3 slot]
    rw [write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readDword_writeDword_same,
        write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readDword_writeDword_same,
        write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
        readDword_writeDword_same,
        readDword_writeDword_same]
  · intro j hj
    unfold readEffectAt; dsimp only
    have a0 : EFFECT_BASE + BitVec.ofNat 64 (32 * j) = EFFECT_BASE + BitVec.ofNat 64 (8 * (4 * j)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hm5, a0, heff_a1 j, heff_a2 j, heff_a3 j]
    simp only [EffectRecord.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
          write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
          write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega),
          write_eff_word_disjoint _ _ _ _ (by omega) (by omega) (by omega)]

/-- Shared 4-step epilogue setting `(x10, x11, x12)` and halting at `HALT_ADDR`. -/
private theorem exec_epilogue (s : MachineState) (k stVal effVal : Nat)
    (hk : k < 150) (hst : stVal < 64) (heff : effVal < 64)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hf0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) =
           some (encode (.ADDI .x10 .x0 (BitVec.ofNat 12 stVal))))
    (hf1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) =
           some (encode (.ADDI .x11 .x0 0#12)))
    (hf2 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) =
           some (encode (.ADDI .x12 .x0 (BitVec.ofNat 12 effVal))))
    (hf3 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) =
           some (encode (.JALR .x0 .x1 0#12))) :
    ∃ s',
      stepN 4 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 stVal ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = BitVec.ofNat 64 effVal ∧
      s'.cost = s.cost + {{ alu := 3, branch := 1 }} := by
  obtain ⟨s1, h0, hp1', hcd1', hm1', hc1, hr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s .x10 .x0 (BitVec.ofNat 12 stVal) (by rw [hsc, hpc]; exact hf0))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc]; exact pc_add4 k (by omega)
  obtain ⟨s2, h1, hp2', hcd2', hm2', hc2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADDI s1 .x11 .x0 0#12 (by rw [hcd1', hsc, hp1]; exact hf1))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1]; exact pc_add4 (k + 1) (by omega)
  obtain ⟨s3, h2, hp3', hcd3', hm3', hc3, hr3⟩ :=
    mk_step_reg (by decide) (step_ADDI s2 .x12 .x0 (BitVec.ofNat 12 effVal) (by rw [hcd2', hcd1', hsc, hp2]; exact hf2))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2]; exact pc_add4 (k + 2) (by omega)
  have hx1_3 : s3.getReg .x1 = HALT_ADDR := by
    rw [reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx1]
  have h3_raw := step_JALR s3 .x0 .x1 0#12 (by rw [hcd3', hcd2', hcd1', hsc, hp3]; exact hf3) (by rw [hx1_3]; decide)
  simp only [MachineState.setReg_x0] at h3_raw
  obtain ⟨s4, h3, hp4', _, hm4', hc4, hr4⟩ := mk_step_pc h3_raw
  refine ⟨s4,
    by rw [stepN_cons 3 s s1 h0, stepN_cons 2 s1 s2 h1, stepN_cons 1 s2 s3 h2, stepN_cons 0 s3 s4 h3, stepN_zero],
    by rw [hp4', hx1_3]; decide,
    by rw [hm4', hm3', hm2', hm1'],
    by rw [hr4, reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_eq hr1, MachineState.getReg_x0, BitVec.zero_add]; exact sext12_small stVal (by omega),
    by rw [hr4, reg_ne hr3 _ (by decide), reg_eq hr2, MachineState.getReg_x0]; decide,
    by rw [hr4, reg_eq hr3, MachineState.getReg_x0, BitVec.zero_add]; exact sext12_small effVal (by omega),
    by rw [hc4, hc3, hc2, hc1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩

/-- Shared 7-step reject tail at `i_rej`: preserves state `[x5, x6, x7]` and returns `(status=1, reply=0, eff=0)`. -/
private theorem exec_reject_tail (s : MachineState)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej}))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE) :
    ∃ s',
      stepN 7 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [s.getReg .x5, s.getReg .x6, s.getReg .x7] ∧
      s'.cost = s.cost + {{ alu := 3, mem := 3, branch := 1 }} := by
  obtain ⟨st, hst, hpst, hcdst, hcostst, hrst, houtst⟩ :=
    exec_store3 s {i_rej} (by decide) hsc hpc hx16 hc_{i_rej} hc_{i_rej + 1} hc_{i_rej + 2}
  obtain ⟨sf, hsf, hpf, hmf, hx10, hx11, hx12, hcostf⟩ :=
    exec_epilogue st {i_rej_ep} 1 0 (by decide) (by decide) (by decide)
      hcdst hpst (by rw [hrst, hx1]) hc_{i_rej_ep} hc_{i_rej_ep + 1} hc_{i_rej_ep + 2} hc_{i_rej_ep + 3}
  refine ⟨sf, stepN_trans hst hsf, hpf, hx10, hx11, hx12, by rw [hmf, houtst],
    by rw [hcostf, hcostst, CostVec.add_assoc]; rfl⟩

/-- Core #4 `[PROVED]` worker safety directly under `[ASSUMED]` `rmqExternContract`:
    zero double-writes (`NoDoubleWrite`) and strict commit-before-ACK ordering (`CommitBeforeAck`)
    for EVERY delivery trace (including duplicates, committed timeouts, and rolled-back timeouts). -/
theorem candidate_v3_rmq_pg_worker_protocol_safety :
    rmqExternContract.isAssumed ∧
    (∀ trace : List DeliveryEvent,
      let finalSt := rmqPgRunTrace RmqPgState.init trace
      NoDoubleWrite finalSt ∧ CommitBeforeAck finalSt.emittedLog) ∧
    (∀ m : WorkerMsg,
      let trace := [.rollbackTimeout m, .duplicate m, .commitTimeout m, .duplicate m]
      let finalSt := rmqPgRunTrace RmqPgState.init trace
      finalSt.dbWrites = [(m.msgId, m.payload)] ∧
      finalSt.emittedLog = [.pgCommit m.msgId m.payload, .rmqAck m.msgId, .rmqAck m.msgId] ∧
      NoDoubleWrite finalSt ∧
      CommitBeforeAck finalSt.emittedLog) :=
  ⟨rmqExternContract_assumed,
   rmq_pg_worker_no_double_write,
   rmq_pg_worker_rollback_and_commit_timeout_exact⟩

/-- CostBound validity, v3 code capacity (`MAX_V3_CODE_WORDS`), step budget, and effect budget. -/
theorem candidate_v3_rmq_pg_worker_binary_valid :
    candidateCostBound.valid ∧
    candidateWords.length ≤ MAX_V3_CODE_WORDS ∧
    candidateCostBound.totalSteps 3 ≤ {budget_const} ∧
    (3 : Nat) ≤ {max_effects} :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Real RV64IM `stepN` proof #1: `cmd = 0` (`begin_delivery`) ACCEPT path on `candidateWords`!
    For any unseen message (`has_inflight = 0`, `tag ≠ 0`, `msgId < 64`, `bit(mask, msgId) = 0`),
    sets `has_inflight = 1`, `inflight_tag = tag`, and emits ALL 3 ordered Postgres effects
    `[pg_begin(tag), pg_upsert(tag, msgId, payload), pg_commit(tag)]` (zero `rmq_ack`!) within budget. -/
theorem candidate_v3_rmq_pg_worker_exec_begin_delivery_ok
    (mask itag tag msgId payload : Word)
    (htag : tag ≠ 0#64) (hmsg : BitVec.ult msgId 64#64 = true)
    (hunseen : (BitVec.ushiftRight mask (msgId.toNat % 64) &&& 1#64) = 0#64) :
    ∃ steps s',
      stepN steps (initMachineState candidateWords [mask, 0#64, itag] 0#64 tag msgId payload) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 3#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [mask, 1#64, tag] ∧
      readEffectsAt EFFECT_BASE s'.mem 3 =
        [ {{ tag := 0#64, arg0 := tag, arg1 := 0#64, arg2 := 0#64 }}
        , {{ tag := 1#64, arg0 := tag, arg1 := msgId, arg2 := payload }}
        , {{ tag := 2#64, arg0 := tag, arg1 := 0#64, arg2 := 0#64 }} ] ∧
      s'.cost.le (candidateCostBound.eval 3) := by
  obtain ⟨s3, hp3, hpc3, hcd3, hco3, hx1_3, hx5_3, hx6_3, hx7_3, hx12_3, hx13_3, hx14_3, hx15_3, hx16_3, hx17_3⟩ :=
    exec_prologue mask 0#64 itag 0#64 tag msgId payload
  obtain ⟨s4, h3, hp4', hcd4', _, hc4, hr4⟩ :=
    mk_step_pc (step_BNE s3 .x12 .x0 {((i_chk1 - 3) * 4) & 0x1FFF}#13 (by rw [hcd3, hpc3]; exact hc_3) (by decide) (fun _ => by rw [hpc3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hx12_3, MachineState.getReg_x0, hpc3]; decide
  obtain ⟨s5, h4, hp5', hcd5', _, hc5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x6 .x0 {((i_rej - 4) * 4) & 0x1FFF}#13 (by rw [hcd4', hcd3, hp4]; exact hc_4) (by decide) (fun _ => by rw [hp4]; decide))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hr4, hx6_3, MachineState.getReg_x0, hp4]; decide
  have htag_beq : (tag == 0#64) = false := beq_false_of_ne htag
  obtain ⟨s6, h5, hp6', hcd6', _, hc6, hr6⟩ :=
    mk_step_pc (step_BEQ s5 .x13 .x0 {((i_rej - 5) * 4) & 0x1FFF}#13 (by rw [hcd5', hcd4', hcd3, hp5]; exact hc_5) (by decide) (fun _ => by rw [hp5]; decide))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by
    rw [hp6', hr5, hr4, hx13_3, MachineState.getReg_x0, htag_beq, hp5]; decide
  obtain ⟨s7, h6, hp7', hcd7', _, hc7, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x28 .x0 64#12 (by rw [hcd6', hcd5', hcd4', hcd3, hp6]; exact hc_6))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp7', hp6]; decide
  have hx28_7 : s7.getReg .x28 = 64#64 := by rw [reg_eq hr7, MachineState.getReg_x0]; decide
  have hx14_7 : s7.getReg .x14 = msgId := by rw [reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx14_3]
  obtain ⟨s8, h7, hp8', hcd8', _, hc8, hr8⟩ :=
    mk_step_pc (step_BGEU s7 .x14 .x28 {((i_rej - 7) * 4) & 0x1FFF}#13 (by rw [hcd7', hcd6', hcd5', hcd4', hcd3, hp7]; exact hc_7) (by decide) (fun _ => by rw [hp7]; decide))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by
    rw [hp8', hx14_7, hx28_7, hmsg, hp7]; decide
  obtain ⟨s9, h8, hp9', hcd9', _, hc9, hr9⟩ :=
    mk_step_reg (by decide) (step_SRL s8 .x28 .x5 .x14 (by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp8]; exact hc_8))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp9', hp8]; decide
  obtain ⟨s10, h9, hp10', hcd10', _, hc10, hr10⟩ :=
    mk_step_reg (by decide) (step_ANDI s9 .x28 .x28 1#12 (by rw [hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp9]; exact hc_9))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp10', hp9]; decide
  have hx28_10 : s10.getReg .x28 = 0#64 := by
    simp only [reg_eq hr10, reg_eq hr9, hr8, reg_ne hr7 .x5 (by decide), reg_ne hr7 .x14 (by decide),
      hr6, hr5, hr4, hx5_3, hx14_3]
    exact hunseen
  obtain ⟨s11, h10, hp11', hcd11', _, hc11, hr11⟩ :=
    mk_step_pc (step_BNE s10 .x28 .x0 {((i_rej - 10) * 4) & 0x1FFF}#13 (by rw [hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp10]; exact hc_10) (by decide) (fun _ => by rw [hp10]; decide))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by rw [hp11', hx28_10, MachineState.getReg_x0, hp10]; decide
  obtain ⟨s12, h11, hp12', hcd12', _, hc12, hr12⟩ :=
    mk_step_reg (by decide) (step_ADDI s11 .x6 .x0 1#12 (by rw [hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp11]; exact hc_11))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp12', hp11]; decide
  obtain ⟨s13, h12, hp13', hcd13', _, hc13, hr13⟩ :=
    mk_step_reg (by decide) (step_ADDI s12 .x7 .x13 0#12 (by rw [hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp12]; exact hc_12))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_c0_st}) := by rw [hp13', hp12]; decide
  have hcd13 : s13.code = loadWords CODE_BASE candidateWords := by
    rw [hcd13', hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3]
  have hx5_13 : s13.getReg .x5 = mask := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx5_3]
  have hx6_13 : s13.getReg .x6 = 1#64 := by rw [reg_ne hr13 _ (by decide), reg_eq hr12, MachineState.getReg_x0]; decide
  have hx7_13 : s13.getReg .x7 = tag := by
    rw [reg_eq hr13, reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx13_3]
    exact BitVec.add_zero tag
  have hx1_13 : s13.getReg .x1 = HALT_ADDR := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx1_3]
  have hx13_13 : s13.getReg .x13 = tag := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx13_3]
  have hx14_13 : s13.getReg .x14 = msgId := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, hx14_7]
  have hx15_13 : s13.getReg .x15 = payload := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx15_3]
  have hx16_13 : s13.getReg .x16 = OUT_BASE := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx16_3]
  have hx17_13 : s13.getReg .x17 = EFFECT_BASE := by
    rw [reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx17_3]
  obtain ⟨st, hst, hpst, hcdst, hcostst, hrst, houtst⟩ :=
    exec_store3 s13 {i_c0_st} (by decide) hcd13 hp13 hx16_13 hc_{i_c0_st} hc_{i_c0_st + 1} hc_{i_c0_st + 2}
  obtain ⟨se0, hse0, hpse0, hcdse0, hcoste0, hrse0, houte0, heff0, _⟩ :=
    exec_emit_eff st {i_c0_e0} 0 0 .x13 .x0 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdst hpst (by rw [hrst, hx17_13]) hc_{i_c0_e0} hc_{i_c0_e0 + 1} hc_{i_c0_e0 + 2} hc_{i_c0_e0 + 3} hc_{i_c0_e0 + 4}
  obtain ⟨se1, hse1, hpse1, hcdse1, hcoste1, hrse1, houte1, heff1, hpres1⟩ :=
    exec_emit_eff se0 {i_c0_e1} 1 1 .x13 .x14 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdse0 hpse0 (by rw [hrse0 _ (by decide), hrst, hx17_13]) hc_{i_c0_e1} hc_{i_c0_e1 + 1} hc_{i_c0_e1 + 2} hc_{i_c0_e1 + 3} hc_{i_c0_e1 + 4}
  obtain ⟨se2, hse2, hpse2, hcdse2, hcoste2, hrse2, houte2, heff2, hpres2⟩ :=
    exec_emit_eff se1 {i_c0_e2} 2 2 .x13 .x0 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdse1 hpse1 (by rw [hrse1 _ (by decide), hrse0 _ (by decide), hrst, hx17_13]) hc_{i_c0_e2} hc_{i_c0_e2 + 1} hc_{i_c0_e2 + 2} hc_{i_c0_e2 + 3} hc_{i_c0_e2 + 4}
  obtain ⟨sf, hsf, hpf, hmf, hx10, hx11, hx12, hcostf⟩ :=
    exec_epilogue se2 {i_c0_ep} 0 3 (by decide) (by decide) (by decide)
      hcdse2 hpse2 (by rw [hrse2 _ (by decide), hrse1 _ (by decide), hrse0 _ (by decide), hrst, hx1_13])
      hc_{i_c0_ep} hc_{i_c0_ep + 1} hc_{i_c0_ep + 2} hc_{i_c0_ep + 3}
  have hmid : stepN 10 s3 = some s13 := by
    rw [stepN_cons 9 s3 s4 h3, stepN_cons 8 s4 s5 h4, stepN_cons 7 s5 s6 h5, stepN_cons 6 s6 s7 h6,
        stepN_cons 5 s7 s8 h7, stepN_cons 4 s8 s9 h8, stepN_cons 3 s9 s10 h9, stepN_cons 2 s10 s11 h10,
        stepN_cons 1 s11 s12 h11, stepN_cons 0 s12 s13 h12, stepN_zero]
  refine ⟨3 + 10 + 3 + 5 + 5 + 5 + 4, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hp3 hmid) hst) hse0) hse1) hse2) hsf,
    hpf, hx10, hx11, hx12,
    by rw [hmf, houte2, houte1, houte0, houtst, hx5_13, hx6_13, hx7_13], ?_, ?_⟩
  · change [readEffectAt EFFECT_BASE sf.mem 0, readEffectAt EFFECT_BASE sf.mem 1, readEffectAt EFFECT_BASE sf.mem 2] = _
    rw [hmf, hpres2 0 (by decide), hpres1 0 (by decide), heff0, hpres2 1 (by decide), heff1, heff2]
    simp only [hrse1 .x13 (by decide), hrse1 .x0 (by decide), hrse0 .x13 (by decide), hrse0 .x14 (by decide),
      hrse0 .x15 (by decide), hrse0 .x0 (by decide), hrst, hx13_13, hx14_13, hx15_13, MachineState.getReg_x0]
  · rw [hcostf, hcoste2, hcoste1, hcoste0, hcostst, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hco3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]

/-- Real RV64IM `stepN` proof #2: `cmd = 0` (`begin_delivery`) REJECT on already-processed duplicate! -/
theorem candidate_v3_rmq_pg_worker_exec_begin_delivery_reject_dup
    (mask itag tag msgId payload : Word)
    (htag : tag ≠ 0#64) (hmsg : BitVec.ult msgId 64#64 = true)
    (hseen : (BitVec.ushiftRight mask (msgId.toNat % 64) &&& 1#64) ≠ 0#64) :
    ∃ steps s',
      stepN steps (initMachineState candidateWords [mask, 0#64, itag] 0#64 tag msgId payload) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [mask, 0#64, itag] ∧
      s'.cost.le (candidateCostBound.eval 3) := by
  obtain ⟨s3, hp3, hpc3, hcd3, hco3, hx1_3, hx5_3, hx6_3, hx7_3, hx12_3, hx13_3, hx14_3, _, hx16_3, _⟩ :=
    exec_prologue mask 0#64 itag 0#64 tag msgId payload
  obtain ⟨s4, h3, hp4', hcd4', _, hc4, hr4⟩ :=
    mk_step_pc (step_BNE s3 .x12 .x0 {((i_chk1 - 3) * 4) & 0x1FFF}#13 (by rw [hcd3, hpc3]; exact hc_3) (by decide) (fun _ => by rw [hpc3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hx12_3, MachineState.getReg_x0, hpc3]; decide
  obtain ⟨s5, h4, hp5', hcd5', _, hc5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x6 .x0 {((i_rej - 4) * 4) & 0x1FFF}#13 (by rw [hcd4', hcd3, hp4]; exact hc_4) (by decide) (fun _ => by rw [hp4]; decide))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hr4, hx6_3, MachineState.getReg_x0, hp4]; decide
  have htag_beq : (tag == 0#64) = false := beq_false_of_ne htag
  obtain ⟨s6, h5, hp6', hcd6', _, hc6, hr6⟩ :=
    mk_step_pc (step_BEQ s5 .x13 .x0 {((i_rej - 5) * 4) & 0x1FFF}#13 (by rw [hcd5', hcd4', hcd3, hp5]; exact hc_5) (by decide) (fun _ => by rw [hp5]; decide))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hr5, hr4, hx13_3, MachineState.getReg_x0, htag_beq, hp5]; decide
  obtain ⟨s7, h6, hp7', hcd7', _, hc7, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x28 .x0 64#12 (by rw [hcd6', hcd5', hcd4', hcd3, hp6]; exact hc_6))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp7', hp6]; decide
  have hx28_7 : s7.getReg .x28 = 64#64 := by rw [reg_eq hr7, MachineState.getReg_x0]; decide
  have hx14_7 : s7.getReg .x14 = msgId := by rw [reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx14_3]
  obtain ⟨s8, h7, hp8', hcd8', _, hc8, hr8⟩ :=
    mk_step_pc (step_BGEU s7 .x14 .x28 {((i_rej - 7) * 4) & 0x1FFF}#13 (by rw [hcd7', hcd6', hcd5', hcd4', hcd3, hp7]; exact hc_7) (by decide) (fun _ => by rw [hp7]; decide))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp8', hx14_7, hx28_7, hmsg, hp7]; decide
  obtain ⟨s9, h8, hp9', hcd9', _, hc9, hr9⟩ :=
    mk_step_reg (by decide) (step_SRL s8 .x28 .x5 .x14 (by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp8]; exact hc_8))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp9', hp8]; decide
  obtain ⟨s10, h9, hp10', hcd10', _, hc10, hr10⟩ :=
    mk_step_reg (by decide) (step_ANDI s9 .x28 .x28 1#12 (by rw [hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp9]; exact hc_9))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by rw [hp10', hp9]; decide
  have hseen_bne : (s10.getReg .x28 != 0#64) = true := by
    simp only [bne_iff_ne, reg_eq hr10, reg_eq hr9, hr8, reg_ne hr7 .x5 (by decide), reg_ne hr7 .x14 (by decide),
      hr6, hr5, hr4, hx5_3, hx14_3]
    exact hseen
  obtain ⟨s11, h10, hp11', hcd11', _, hc11, hr11⟩ :=
    mk_step_pc (step_BNE s10 .x28 .x0 {((i_rej - 10) * 4) & 0x1FFF}#13 (by rw [hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp10]; exact hc_10) (by decide) (fun _ => by rw [hp10]; decide))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej}) := by rw [hp11', MachineState.getReg_x0, hseen_bne, hp10]; decide
  obtain ⟨sf, hsf, hpf, hx10, hx11, hx12, houtf, hcostf⟩ :=
    exec_reject_tail s11 (by rw [hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3]) hp11
      (by rw [hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx1_3])
      (by rw [hr11, reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8, reg_ne hr7 _ (by decide), hr6, hr5, hr4, hx16_3])
  have hmid : stepN 8 s3 = some s11 := by
    rw [stepN_cons 7 s3 s4 h3, stepN_cons 6 s4 s5 h4, stepN_cons 5 s5 s6 h5, stepN_cons 4 s6 s7 h6,
        stepN_cons 3 s7 s8 h7, stepN_cons 2 s8 s9 h8, stepN_cons 1 s9 s10 h9, stepN_cons 0 s10 s11 h10, stepN_zero]
  refine ⟨3 + 8 + 7, sf, stepN_trans (stepN_trans hp3 hmid) hsf, hpf, hx10, hx11, hx12, ?_, ?_⟩
  · simp only [houtf, hr11, reg_ne hr10 .x5 (by decide), reg_ne hr10 .x6 (by decide), reg_ne hr10 .x7 (by decide),
      reg_ne hr9 .x5 (by decide), reg_ne hr9 .x6 (by decide), reg_ne hr9 .x7 (by decide), hr8,
      reg_ne hr7 .x5 (by decide), reg_ne hr7 .x6 (by decide), reg_ne hr7 .x7 (by decide),
      hr6, hr5, hr4, hx5_3, hx6_3, hx7_3]
  · rw [hcostf, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hco3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]

/-- Real RV64IM `stepN` proof #3: `cmd = 1` (`ack_duplicate`) ACCEPT path on `candidateWords`!
    Idempotently ACKs already-processed duplicate deliveries with ZERO state change & ZERO DB writes. -/
theorem candidate_v3_rmq_pg_worker_exec_ack_duplicate_ok
    (mask infl itag tag msgId a2 : Word)
    (htag : tag ≠ 0#64) (hmsg : BitVec.ult msgId 64#64 = true)
    (hseen : (BitVec.ushiftRight mask (msgId.toNat % 64) &&& 1#64) ≠ 0#64) :
    ∃ steps s',
      stepN steps (initMachineState candidateWords [mask, infl, itag] 1#64 tag msgId a2) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 1#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [mask, infl, itag] ∧
      readEffectsAt EFFECT_BASE s'.mem 1 =
        [ {{ tag := 3#64, arg0 := tag, arg1 := 0#64, arg2 := 0#64 }} ] ∧
      s'.cost.le (candidateCostBound.eval 3) := by
  obtain ⟨s3, hp3, hpc3, hcd3, hco3, hx1_3, hx5_3, hx6_3, hx7_3, hx12_3, hx13_3, hx14_3, _, hx16_3, hx17_3⟩ :=
    exec_prologue mask infl itag 1#64 tag msgId a2
  obtain ⟨s4, h3, hp4', hcd4', _, hc4, hr4⟩ :=
    mk_step_pc (step_BNE s3 .x12 .x0 {((i_chk1 - 3) * 4) & 0x1FFF}#13 (by rw [hcd3, hpc3]; exact hc_3) (by decide) (fun _ => by rw [hpc3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1}) := by rw [hp4', hx12_3, MachineState.getReg_x0, hpc3]; decide
  obtain ⟨s5, h4, hp5', hcd5', _, hc5, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x28 .x0 1#12 (by rw [hcd4', hcd3, hp4]; exact hc_{i_chk1}))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 1}) := by rw [hp5', hp4]; decide
  have hx12_5 : s5.getReg .x12 = 1#64 := by rw [reg_ne hr5 _ (by decide), hr4, hx12_3]
  have hx28_5 : s5.getReg .x28 = 1#64 := by rw [reg_eq hr5, MachineState.getReg_x0]; decide
  obtain ⟨s6, h5, hp6', hcd6', _, hc6, hr6⟩ :=
    mk_step_pc (step_BNE s5 .x12 .x28 {((i_chk2 - (i_chk1 + 1)) * 4) & 0x1FFF}#13 (by rw [hcd5', hcd4', hcd3, hp5]; exact hc_{i_chk1 + 1}) (by decide) (fun _ => by rw [hp5]; decide))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 2}) := by rw [hp6', hx12_5, hx28_5, hp5]; decide
  have htag_beq : (tag == 0#64) = false := beq_false_of_ne htag
  obtain ⟨s7, h6, hp7', hcd7', _, hc7, hr7⟩ :=
    mk_step_pc (step_BEQ s6 .x13 .x0 {((i_rej - (i_chk1 + 2)) * 4) & 0x1FFF}#13 (by rw [hcd6', hcd5', hcd4', hcd3, hp6]; exact hc_{i_chk1 + 2}) (by decide) (fun _ => by rw [hp6]; decide))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 3}) := by
    rw [hp7', hr6, reg_ne hr5 _ (by decide), hr4, hx13_3, MachineState.getReg_x0, htag_beq, hp6]; decide
  obtain ⟨s8, h7, hp8', hcd8', _, hc8, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x28 .x0 64#12 (by rw [hcd7', hcd6', hcd5', hcd4', hcd3, hp7]; exact hc_{i_chk1 + 3}))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 4}) := by rw [hp8', hp7]; decide
  have hx28_8 : s8.getReg .x28 = 64#64 := by rw [reg_eq hr8, MachineState.getReg_x0]; decide
  have hx14_8 : s8.getReg .x14 = msgId := by rw [reg_ne hr8 _ (by decide), hr7, hr6, reg_ne hr5 _ (by decide), hr4, hx14_3]
  obtain ⟨s9, h8, hp9', hcd9', _, hc9, hr9⟩ :=
    mk_step_pc (step_BGEU s8 .x14 .x28 {((i_rej - (i_chk1 + 4)) * 4) & 0x1FFF}#13 (by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp8]; exact hc_{i_chk1 + 4}) (by decide) (fun _ => by rw [hp8]; decide))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 5}) := by rw [hp9', hx14_8, hx28_8, hmsg, hp8]; decide
  obtain ⟨s10, h9, hp10', hcd10', _, hc10, hr10⟩ :=
    mk_step_reg (by decide) (step_SRL s9 .x28 .x5 .x14 (by rw [hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp9]; exact hc_{i_chk1 + 5}))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 6}) := by rw [hp10', hp9]; decide
  obtain ⟨s11, h10, hp11', hcd11', _, hc11, hr11⟩ :=
    mk_step_reg (by decide) (step_ANDI s10 .x28 .x28 1#12 (by rw [hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp10]; exact hc_{i_chk1 + 6}))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 7}) := by rw [hp11', hp10]; decide
  have hseen_beq : (s11.getReg .x28 == 0#64) = false := by
    apply beq_false_of_ne
    simp only [reg_eq hr11, reg_eq hr10, hr9, reg_ne hr8 .x5 (by decide), reg_ne hr8 .x14 (by decide),
      hr7, hr6, reg_ne hr5 .x5 (by decide), reg_ne hr5 .x14 (by decide), hr4, hx5_3, hx14_3]
    exact hseen
  obtain ⟨s12, h11, hp12', hcd12', _, hc12, hr12⟩ :=
    mk_step_pc (step_BEQ s11 .x28 .x0 {((i_rej - (i_chk1 + 7)) * 4) & 0x1FFF}#13 (by rw [hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp11]; exact hc_{i_chk1 + 7}) (by decide) (fun _ => by rw [hp11]; decide))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_c1_st}) := by rw [hp12', MachineState.getReg_x0, hseen_beq, hp11]; decide
  have hcd12 : s12.code = loadWords CODE_BASE candidateWords := by
    rw [hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3]
  obtain ⟨st, hst, hpst, hcdst, hcostst, hrst, houtst⟩ :=
    exec_store3 s12 {i_c1_st} (by decide) hcd12 hp12
      (by rw [hr12, reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hr6, reg_ne hr5 _ (by decide), hr4, hx16_3])
      hc_{i_c1_st} hc_{i_c1_st + 1} hc_{i_c1_st + 2}
  obtain ⟨se0, hse0, hpse0, hcdse0, hcoste0, hrse0, houte0, heff0, _⟩ :=
    exec_emit_eff st {i_c1_e0} 0 3 .x13 .x0 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdst hpst
      (by rw [hrst, hr12, reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hr6, reg_ne hr5 _ (by decide), hr4, hx17_3])
      hc_{i_c1_e0} hc_{i_c1_e0 + 1} hc_{i_c1_e0 + 2} hc_{i_c1_e0 + 3} hc_{i_c1_e0 + 4}
  obtain ⟨sf, hsf, hpf, hmf, hx10, hx11, hx12, hcostf⟩ :=
    exec_epilogue se0 {i_c1_ep} 0 1 (by decide) (by decide) (by decide)
      hcdse0 hpse0
      (by rw [hrse0 _ (by decide), hrst, hr12, reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hr6, reg_ne hr5 _ (by decide), hr4, hx1_3])
      hc_{i_c1_ep} hc_{i_c1_ep + 1} hc_{i_c1_ep + 2} hc_{i_c1_ep + 3}
  have hmid : stepN 9 s3 = some s12 := by
    rw [stepN_cons 8 s3 s4 h3, stepN_cons 7 s4 s5 h4, stepN_cons 6 s5 s6 h5, stepN_cons 5 s6 s7 h6,
        stepN_cons 4 s7 s8 h7, stepN_cons 3 s8 s9 h8, stepN_cons 2 s9 s10 h9, stepN_cons 1 s10 s11 h10,
        stepN_cons 0 s11 s12 h11, stepN_zero]
  refine ⟨3 + 9 + 3 + 5 + 4, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans hp3 hmid) hst) hse0) hsf,
    hpf, hx10, hx11, hx12, ?_, ?_, ?_⟩
  · simp only [hmf, houte0, houtst, hr12,
      reg_ne hr11 .x5 (by decide), reg_ne hr11 .x6 (by decide), reg_ne hr11 .x7 (by decide),
      reg_ne hr10 .x5 (by decide), reg_ne hr10 .x6 (by decide), reg_ne hr10 .x7 (by decide), hr9,
      reg_ne hr8 .x5 (by decide), reg_ne hr8 .x6 (by decide), reg_ne hr8 .x7 (by decide), hr7, hr6,
      reg_ne hr5 .x5 (by decide), reg_ne hr5 .x6 (by decide), reg_ne hr5 .x7 (by decide), hr4,
      hx5_3, hx6_3, hx7_3]
  · change [readEffectAt EFFECT_BASE sf.mem 0] = _
    rw [hmf, heff0, hrst, hr12, reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hr6, reg_ne hr5 _ (by decide), hr4, hx13_3]; rfl
  · rw [hcostf, hcoste0, hcostst, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hco3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]

/-- Shared `cmd = 2` (`on_pg_commit_result`) validated guard prefix reaching the `outcome == 1` branch. -/
private theorem exec_cmd2_guards (mask infl txId outcome msgId : Word)
    (hinfl : infl ≠ 0#64) (hmsg : BitVec.ult msgId 64#64 = true) :
    ∃ s13,
      stepN 13 (initMachineState candidateWords [mask, infl, txId] 2#64 txId outcome msgId) = some s13 ∧
      s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 7}) ∧
      s13.code = loadWords CODE_BASE candidateWords ∧
      s13.cost = {{ alu := 4, mem := 3, branch := 6 }} ∧
      s13.getReg .x1 = HALT_ADDR ∧
      s13.getReg .x5 = mask ∧
      s13.getReg .x13 = txId ∧
      s13.getReg .x14 = outcome ∧
      s13.getReg .x15 = msgId ∧
      s13.getReg .x16 = OUT_BASE ∧
      s13.getReg .x17 = EFFECT_BASE ∧
      s13.getReg .x28 = 1#64 := by
  obtain ⟨s3, hp3, hpc3, hcd3, hco3, hx1_3, hx5_3, hx6_3, hx7_3, hx12_3, hx13_3, hx14_3, hx15_3, hx16_3, hx17_3⟩ :=
    exec_prologue mask infl txId 2#64 txId outcome msgId
  obtain ⟨s4, h3, hp4', hcd4', _, hc4, hr4⟩ :=
    mk_step_pc (step_BNE s3 .x12 .x0 {((i_chk1 - 3) * 4) & 0x1FFF}#13 (by rw [hcd3, hpc3]; exact hc_3) (by decide) (fun _ => by rw [hpc3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1}) := by rw [hp4', hx12_3, MachineState.getReg_x0, hpc3]; decide
  obtain ⟨s5, h4, hp5', hcd5', _, hc5, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x28 .x0 1#12 (by rw [hcd4', hcd3, hp4]; exact hc_{i_chk1}))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 1}) := by rw [hp5', hp4]; decide
  have hx12_5 : s5.getReg .x12 = 2#64 := by rw [reg_ne hr5 _ (by decide), hr4, hx12_3]
  have hx28_5 : s5.getReg .x28 = 1#64 := by rw [reg_eq hr5, MachineState.getReg_x0]; decide
  obtain ⟨s6, h5, hp6', hcd6', _, hc6, hr6⟩ :=
    mk_step_pc (step_BNE s5 .x12 .x28 {((i_chk2 - (i_chk1 + 1)) * 4) & 0x1FFF}#13 (by rw [hcd5', hcd4', hcd3, hp5]; exact hc_{i_chk1 + 1}) (by decide) (fun _ => by rw [hp5]; decide))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2}) := by rw [hp6', hx12_5, hx28_5, hp5]; decide
  obtain ⟨s7, h6, hp7', hcd7', _, hc7, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x28 .x0 2#12 (by rw [hcd6', hcd5', hcd4', hcd3, hp6]; exact hc_{i_chk2}))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 1}) := by rw [hp7', hp6]; decide
  have hx12_7 : s7.getReg .x12 = 2#64 := by rw [reg_ne hr7 _ (by decide), hr6, hx12_5]
  have hx28_7 : s7.getReg .x28 = 2#64 := by rw [reg_eq hr7, MachineState.getReg_x0]; decide
  obtain ⟨s8, h7, hp8', hcd8', _, hc8, hr8⟩ :=
    mk_step_pc (step_BNE s7 .x12 .x28 {((i_rej - (i_chk2 + 1)) * 4) & 0x1FFF}#13 (by rw [hcd7', hcd6', hcd5', hcd4', hcd3, hp7]; exact hc_{i_chk2 + 1}) (by decide) (fun _ => by rw [hp7]; decide))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 2}) := by rw [hp8', hx12_7, hx28_7, hp7]; decide
  have hinfl_beq : (infl == 0#64) = false := beq_false_of_ne hinfl
  obtain ⟨s9, h8, hp9', hcd9', _, hc9, hr9⟩ :=
    mk_step_pc (step_BEQ s8 .x6 .x0 {((i_rej - (i_chk2 + 2)) * 4) & 0x1FFF}#13 (by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp8]; exact hc_{i_chk2 + 2}) (by decide) (fun _ => by rw [hp8]; decide))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 3}) := by
    rw [hp9', hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx6_3, MachineState.getReg_x0, hinfl_beq, hp8]; decide
  obtain ⟨s10, h9, hp10', hcd10', _, hc10, hr10⟩ :=
    mk_step_pc (step_BNE s9 .x13 .x7 {((i_rej - (i_chk2 + 3)) * 4) & 0x1FFF}#13 (by rw [hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp9]; exact hc_{i_chk2 + 3}) (by decide) (fun _ => by rw [hp9]; decide))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 4}) := by
    have htx : (s9.getReg .x13 != s9.getReg .x7) = false := by
      simp only [hr9, hr8, reg_ne hr7 .x13 (by decide), reg_ne hr7 .x7 (by decide), hr6,
        reg_ne hr5 .x13 (by decide), reg_ne hr5 .x7 (by decide), hr4, hx13_3, hx7_3]; simp
    rw [hp10', htx, hp9]; decide
  obtain ⟨s11, h10, hp11', hcd11', _, hc11, hr11⟩ :=
    mk_step_reg (by decide) (step_ADDI s10 .x28 .x0 64#12 (by rw [hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp10]; exact hc_{i_chk2 + 4}))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 5}) := by rw [hp11', hp10]; decide
  have hx15_11 : s11.getReg .x15 = msgId := by
    rw [reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx15_3]
  have hx28_11 : s11.getReg .x28 = 64#64 := by rw [reg_eq hr11, MachineState.getReg_x0]; decide
  obtain ⟨s12, h11, hp12', hcd12', _, hc12, hr12⟩ :=
    mk_step_pc (step_BGEU s11 .x15 .x28 {((i_rej - (i_chk2 + 5)) * 4) & 0x1FFF}#13 (by rw [hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp11]; exact hc_{i_chk2 + 5}) (by decide) (fun _ => by rw [hp11]; decide))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 6}) := by rw [hp12', hx15_11, hx28_11, hmsg, hp11]; decide
  obtain ⟨s13, h12, hp13', hcd13', _, hc13, hr13⟩ :=
    mk_step_reg (by decide) (step_ADDI s12 .x28 .x0 1#12 (by rw [hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3, hp12]; exact hc_{i_chk2 + 6}))
  have hmid : stepN 10 s3 = some s13 := by
    rw [stepN_cons 9 s3 s4 h3, stepN_cons 8 s4 s5 h4, stepN_cons 7 s5 s6 h5, stepN_cons 6 s6 s7 h6,
        stepN_cons 5 s7 s8 h7, stepN_cons 4 s8 s9 h8, stepN_cons 3 s9 s10 h9, stepN_cons 2 s10 s11 h10,
        stepN_cons 1 s11 s12 h11, stepN_cons 0 s12 s13 h12, stepN_zero]
  refine ⟨s13, stepN_trans hp3 hmid,
    by rw [hp13', hp12]; decide,
    by rw [hcd13', hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3],
    by rw [hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hco3]; rfl,
    by rw [reg_ne hr13 _ (by decide), hr12, reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx1_3],
    by rw [reg_ne hr13 _ (by decide), hr12, reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx5_3],
    by rw [reg_ne hr13 _ (by decide), hr12, reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx13_3],
    by rw [reg_ne hr13 _ (by decide), hr12, reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx14_3],
    by rw [reg_ne hr13 _ (by decide), hr12, hx15_11],
    by rw [reg_ne hr13 _ (by decide), hr12, reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx16_3],
    by rw [reg_ne hr13 _ (by decide), hr12, reg_ne hr11 _ (by decide), hr10, hr9, hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx17_3],
    by rw [reg_eq hr13, MachineState.getReg_x0]; decide⟩

/-- Real RV64IM `stepN` proof #4: `cmd = 2` (`on_pg_commit_result`) COMMIT path (`outcome = 1`)!
    Sets bit `msgId` in `processed_mask`, clears `has_inflight` & `inflight_tag`, emits `rmq_ack(txId)`. -/
"""

    sol += f"""theorem candidate_v3_rmq_pg_worker_exec_commit_ok
    (mask infl txId msgId : Word)
    (hinfl : infl ≠ 0#64) (hmsg : BitVec.ult msgId 64#64 = true) :
    ∃ steps s',
      stepN steps (initMachineState candidateWords [mask, infl, txId] 2#64 txId 1#64 msgId) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 1#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [mask ||| (1#64 <<< (msgId.toNat % 64)), 0#64, 0#64] ∧
      readEffectsAt EFFECT_BASE s'.mem 1 =
        [ {{ tag := 3#64, arg0 := txId, arg1 := 0#64, arg2 := 0#64 }} ] ∧
      s'.cost.le (candidateCostBound.eval 3) := by
  obtain ⟨s13, hp13, hpc13, hcd13, hco13, hx1, hx5, hx13, hx14, hx15, hx16, hx17, hx28⟩ :=
    exec_cmd2_guards mask infl txId 1#64 msgId hinfl hmsg
  obtain ⟨s14, h0, hp14', hcd14', _, hc14, hr14⟩ :=
    mk_step_pc (step_BNE s13 .x14 .x28 {((i_rb - (i_chk2 + 7)) * 4) & 0x1FFF}#13 (by rw [hcd13, hpc13]; exact hc_{i_chk2 + 7}) (by decide) (fun _ => by rw [hpc13]; decide))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 8}) := by rw [hp14', hx14, hx28, hpc13]; decide
  obtain ⟨s15, h1, hp15', hcd15', _, hc15, hr15⟩ :=
    mk_step_reg (by decide) (step_ADDI s14 .x28 .x0 1#12 (by rw [hcd14', hcd13, hp14]; exact hc_{i_chk2 + 8}))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 9}) := by rw [hp15', hp14]; decide
  obtain ⟨s16, h2, hp16', hcd16', _, hc16, hr16⟩ :=
    mk_step_reg (by decide) (step_SLL s15 .x28 .x28 .x15 (by rw [hcd15', hcd14', hcd13, hp15]; exact hc_{i_chk2 + 9}))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 10}) := by rw [hp16', hp15]; decide
  obtain ⟨s17, h3, hp17', hcd17', _, hc17, hr17⟩ :=
    mk_step_reg (by decide) (step_OR s16 .x5 .x5 .x28 (by rw [hcd16', hcd15', hcd14', hcd13, hp16]; exact hc_{i_chk2 + 10}))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 11}) := by rw [hp17', hp16]; decide
  obtain ⟨s18, h4, hp18', hcd18', _, hc18, hr18⟩ :=
    mk_step_reg (by decide) (step_ADDI s17 .x6 .x0 0#12 (by rw [hcd17', hcd16', hcd15', hcd14', hcd13, hp17]; exact hc_{i_chk2 + 11}))
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 12}) := by rw [hp18', hp17]; decide
  obtain ⟨s19, h5, hp19', hcd19', _, hc19, hr19⟩ :=
    mk_step_reg (by decide) (step_ADDI s18 .x7 .x0 0#12 (by rw [hcd18', hcd17', hcd16', hcd15', hcd14', hcd13, hp18]; exact hc_{i_chk2 + 12}))
  have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_cm_st}) := by rw [hp19', hp18]; decide
  have hcd19 : s19.code = loadWords CODE_BASE candidateWords := by rw [hcd19', hcd18', hcd17', hcd16', hcd15', hcd14', hcd13]
  have hx5_19 : s19.getReg .x5 = mask ||| (1#64 <<< (msgId.toNat % 64)) := by
    rw [reg_ne hr19 _ (by decide), reg_ne hr18 _ (by decide), reg_eq hr17,
        reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx5,
        reg_eq hr16, reg_eq hr15, MachineState.getReg_x0, reg_ne hr15 _ (by decide), hr14, hx15]; rfl
  have hx6_19 : s19.getReg .x6 = 0#64 := by rw [reg_ne hr19 _ (by decide), reg_eq hr18, MachineState.getReg_x0]; decide
  have hx7_19 : s19.getReg .x7 = 0#64 := by rw [reg_eq hr19, MachineState.getReg_x0]; decide
  obtain ⟨st, hst, hpst, hcdst, hcostst, hrst, houtst⟩ :=
    exec_store3 s19 {i_cm_st} (by decide) hcd19 hp19
      (by rw [reg_ne hr19 _ (by decide), reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx16])
      hc_{i_cm_st} hc_{i_cm_st + 1} hc_{i_cm_st + 2}
  obtain ⟨se0, hse0, hpse0, hcdse0, hcoste0, hrse0, houte0, heff0, _⟩ :=
    exec_emit_eff st {i_cm_e0} 0 3 .x13 .x0 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdst hpst
      (by rw [hrst, reg_ne hr19 _ (by decide), reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx17])
      hc_{i_cm_e0} hc_{i_cm_e0 + 1} hc_{i_cm_e0 + 2} hc_{i_cm_e0 + 3} hc_{i_cm_e0 + 4}
  obtain ⟨sf, hsf, hpf, hmf, hx10, hx11, hx12, hcostf⟩ :=
    exec_epilogue se0 {i_cm_ep} 0 1 (by decide) (by decide) (by decide)
      hcdse0 hpse0
      (by rw [hrse0 _ (by decide), hrst, reg_ne hr19 _ (by decide), reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx1])
      hc_{i_cm_ep} hc_{i_cm_ep + 1} hc_{i_cm_ep + 2} hc_{i_cm_ep + 3}
  have hmid : stepN 6 s13 = some s19 := by
    rw [stepN_cons 5 s13 s14 h0, stepN_cons 4 s14 s15 h1, stepN_cons 3 s15 s16 h2,
        stepN_cons 2 s16 s17 h3, stepN_cons 1 s17 s18 h4, stepN_cons 0 s18 s19 h5, stepN_zero]
  refine ⟨13 + 6 + 3 + 5 + 4, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans hp13 hmid) hst) hse0) hsf,
    hpf, hx10, hx11, hx12,
    by rw [hmf, houte0, houtst, hx5_19, hx6_19, hx7_19], ?_, ?_⟩
  · change [readEffectAt EFFECT_BASE sf.mem 0] = _
    rw [hmf, heff0, hrst, reg_ne hr19 _ (by decide), reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx13]; rfl
  · rw [hcostf, hcoste0, hcostst, hc19, hc18, hc17, hc16, hc15, hc14, hco13]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]

/-- Real RV64IM `stepN` proof #5: `cmd = 2` (`on_pg_commit_result`) ROLLBACK/TIMEOUT path (`outcome ≠ 1`)!
    Leaves `processed_mask` STRICTLY UNCHANGED, clears `has_inflight` & `inflight_tag`,
    and emits BOTH `[pg_rollback(txId), rmq_nack_requeue(txId)]` (zero `rmq_ack`!). -/
theorem candidate_v3_rmq_pg_worker_exec_rollback_ok
    (mask infl txId outcome msgId : Word)
    (hinfl : infl ≠ 0#64) (hmsg : BitVec.ult msgId 64#64 = true) (hneq : outcome ≠ 1#64) :
    ∃ steps s',
      stepN steps (initMachineState candidateWords [mask, infl, txId] 2#64 txId outcome msgId) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 2#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [mask, 0#64, 0#64] ∧
      readEffectsAt EFFECT_BASE s'.mem 2 =
        [ {{ tag := 4#64, arg0 := txId, arg1 := 0#64, arg2 := 0#64 }}
        , {{ tag := 5#64, arg0 := txId, arg1 := 0#64, arg2 := 0#64 }} ] ∧
      s'.cost.le (candidateCostBound.eval 3) := by
  obtain ⟨s13, hp13, hpc13, hcd13, hco13, hx1, hx5, hx13, hx14, _, hx16, hx17, hx28⟩ :=
    exec_cmd2_guards mask infl txId outcome msgId hinfl hmsg
  have hne_b : (outcome != 1#64) = true := bne_iff_ne.mpr hneq
  obtain ⟨s14, h0, hp14', hcd14', _, hc14, hr14⟩ :=
    mk_step_pc (step_BNE s13 .x14 .x28 {((i_rb - (i_chk2 + 7)) * 4) & 0x1FFF}#13 (by rw [hcd13, hpc13]; exact hc_{i_chk2 + 7}) (by decide) (fun _ => by rw [hpc13]; decide))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rb}) := by rw [hp14', hx14, hx28, hne_b, hpc13]; decide
  obtain ⟨s15, h1, hp15', hcd15', _, hc15, hr15⟩ :=
    mk_step_reg (by decide) (step_ADDI s14 .x6 .x0 0#12 (by rw [hcd14', hcd13, hp14]; exact hc_{i_rb}))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rb + 1}) := by rw [hp15', hp14]; decide
  obtain ⟨s16, h2, hp16', hcd16', _, hc16, hr16⟩ :=
    mk_step_reg (by decide) (step_ADDI s15 .x7 .x0 0#12 (by rw [hcd15', hcd14', hcd13, hp15]; exact hc_{i_rb + 1}))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rb_st}) := by rw [hp16', hp15]; decide
  have hcd16 : s16.code = loadWords CODE_BASE candidateWords := by rw [hcd16', hcd15', hcd14', hcd13]
  obtain ⟨st, hst, hpst, hcdst, hcostst, hrst, houtst⟩ :=
    exec_store3 s16 {i_rb_st} (by decide) hcd16 hp16
      (by rw [reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx16])
      hc_{i_rb_st} hc_{i_rb_st + 1} hc_{i_rb_st + 2}
  obtain ⟨se0, hse0, hpse0, hcdse0, hcoste0, hrse0, houte0, heff0, _⟩ :=
    exec_emit_eff st {i_rb_e0} 0 4 .x13 .x0 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdst hpst (by rw [hrst, reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx17])
      hc_{i_rb_e0} hc_{i_rb_e0 + 1} hc_{i_rb_e0 + 2} hc_{i_rb_e0 + 3} hc_{i_rb_e0 + 4}
  obtain ⟨se1, hse1, hpse1, hcdse1, hcoste1, hrse1, houte1, heff1, hpres1⟩ :=
    exec_emit_eff se0 {i_rb_e1} 1 5 .x13 .x0 .x0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcdse0 hpse0 (by rw [hrse0 _ (by decide), hrst, reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx17])
      hc_{i_rb_e1} hc_{i_rb_e1 + 1} hc_{i_rb_e1 + 2} hc_{i_rb_e1 + 3} hc_{i_rb_e1 + 4}
  obtain ⟨sf, hsf, hpf, hmf, hx10, hx11, hx12, hcostf⟩ :=
    exec_epilogue se1 {i_rb_ep} 0 2 (by decide) (by decide) (by decide)
      hcdse1 hpse1 (by rw [hrse1 _ (by decide), hrse0 _ (by decide), hrst, reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx1])
      hc_{i_rb_ep} hc_{i_rb_ep + 1} hc_{i_rb_ep + 2} hc_{i_rb_ep + 3}
  have hmid : stepN 3 s13 = some s16 := by
    rw [stepN_cons 2 s13 s14 h0, stepN_cons 1 s14 s15 h1, stepN_cons 0 s15 s16 h2, stepN_zero]
  refine ⟨13 + 3 + 3 + 5 + 5 + 4, sf,
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hp13 hmid) hst) hse0) hse1) hsf,
    hpf, hx10, hx11, hx12, ?_, ?_, ?_⟩
  · rw [hmf, houte1, houte0, houtst, reg_ne hr16 _ (by decide), reg_ne hr15 _ (by decide), hr14, hx5,
        reg_ne hr16 _ (by decide), reg_eq hr15, reg_eq hr16, MachineState.getReg_x0]; rfl
  · change [readEffectAt EFFECT_BASE sf.mem 0, readEffectAt EFFECT_BASE sf.mem 1] = _
    rw [hmf, hpres1 0 (by decide), heff0, heff1]
    simp only [hrse0 .x13 (by decide), hrse0 .x0 (by decide), hrst, reg_ne hr16 .x13 (by decide),
      reg_ne hr15 .x13 (by decide), hr14, hx13, MachineState.getReg_x0]
  · rw [hcostf, hcoste1, hcoste0, hcostst, hc16, hc15, hc14, hco13]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]

/-- Real RV64IM `stepN` proof #6: ANY unknown command (`cmd ≠ 0, 1, 2`) cleanly rejects with
    unchanged state `[mask, infl, tag]` and zero effects! -/
theorem candidate_v3_rmq_pg_worker_exec_reject (mask infl tag cmd a0 a1 a2 : Word)
    (hc0 : cmd ≠ 0#64) (hc1 : cmd ≠ 1#64) (hc2 : cmd ≠ 2#64) :
    ∃ steps s',
      stepN steps (initMachineState candidateWords [mask, infl, tag] cmd a0 a1 a2) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 3 = [mask, infl, tag] ∧
      s'.cost.le (candidateCostBound.eval 3) := by
  obtain ⟨s3, hp3, hpc3, hcd3, hco3, hx1_3, hx5_3, hx6_3, hx7_3, hx12_3, _, _, _, hx16_3, _⟩ :=
    exec_prologue mask infl tag cmd a0 a1 a2
  have hb0 : (cmd != 0#64) = true := bne_iff_ne.mpr hc0
  have hb1 : (cmd != 1#64) = true := bne_iff_ne.mpr hc1
  have hb2 : (cmd != 2#64) = true := bne_iff_ne.mpr hc2
  obtain ⟨s4, h3, hp4', hcd4', _, hc4, hr4⟩ :=
    mk_step_pc (step_BNE s3 .x12 .x0 {((i_chk1 - 3) * 4) & 0x1FFF}#13 (by rw [hcd3, hpc3]; exact hc_3) (by decide) (fun _ => by rw [hpc3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1}) := by rw [hp4', hx12_3, MachineState.getReg_x0, hb0, hpc3]; decide
  obtain ⟨s5, h4, hp5', hcd5', _, hc5, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x28 .x0 1#12 (by rw [hcd4', hcd3, hp4]; exact hc_{i_chk1}))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk1 + 1}) := by rw [hp5', hp4]; decide
  have hx12_5 : s5.getReg .x12 = cmd := by rw [reg_ne hr5 _ (by decide), hr4, hx12_3]
  have hx28_5 : s5.getReg .x28 = 1#64 := by rw [reg_eq hr5, MachineState.getReg_x0]; decide
  obtain ⟨s6, h5, hp6', hcd6', _, hc6, hr6⟩ :=
    mk_step_pc (step_BNE s5 .x12 .x28 {((i_chk2 - (i_chk1 + 1)) * 4) & 0x1FFF}#13 (by rw [hcd5', hcd4', hcd3, hp5]; exact hc_{i_chk1 + 1}) (by decide) (fun _ => by rw [hp5]; decide))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2}) := by rw [hp6', hx12_5, hx28_5, hb1, hp5]; decide
  obtain ⟨s7, h6, hp7', hcd7', _, hc7, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x28 .x0 2#12 (by rw [hcd6', hcd5', hcd4', hcd3, hp6]; exact hc_{i_chk2}))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_chk2 + 1}) := by rw [hp7', hp6]; decide
  have hx12_7 : s7.getReg .x12 = cmd := by rw [reg_ne hr7 _ (by decide), hr6, hx12_5]
  have hx28_7 : s7.getReg .x28 = 2#64 := by rw [reg_eq hr7, MachineState.getReg_x0]; decide
  obtain ⟨s8, h7, hp8', hcd8', _, hc8, hr8⟩ :=
    mk_step_pc (step_BNE s7 .x12 .x28 {((i_rej - (i_chk2 + 1)) * 4) & 0x1FFF}#13 (by rw [hcd7', hcd6', hcd5', hcd4', hcd3, hp7]; exact hc_{i_chk2 + 1}) (by decide) (fun _ => by rw [hp7]; decide))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej}) := by rw [hp8', hx12_7, hx28_7, hb2, hp7]; decide
  obtain ⟨sf, hsf, hpf, hx10, hx11, hx12, houtf, hcostf⟩ :=
    exec_reject_tail s8 (by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3]) hp8
      (by rw [hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx1_3])
      (by rw [hr8, reg_ne hr7 _ (by decide), hr6, reg_ne hr5 _ (by decide), hr4, hx16_3])
  have hmid : stepN 5 s3 = some s8 := by
    rw [stepN_cons 4 s3 s4 h3, stepN_cons 3 s4 s5 h4, stepN_cons 2 s5 s6 h5, stepN_cons 1 s6 s7 h6, stepN_cons 0 s7 s8 h7, stepN_zero]
  refine ⟨3 + 5 + 7, sf, stepN_trans (stepN_trans hp3 hmid) hsf, hpf, hx10, hx11, hx12, ?_, ?_⟩
  · simp only [houtf, hr8, reg_ne hr7 .x5 (by decide), reg_ne hr7 .x6 (by decide), reg_ne hr7 .x7 (by decide),
      hr6, reg_ne hr5 .x5 (by decide), reg_ne hr5 .x6 (by decide), reg_ne hr5 .x7 (by decide),
      hr4, hx5_3, hx6_3, hx7_3]
  · rw [hcostf, hc8, hc7, hc6, hc5, hc4, hco3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]
"""
    return words, cost, sol


def compile_v3_sealed_auction(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    budget_const = spec.budget["constVal"]
    # Full `V3Semantics` 4-slot map state (`V3_MAP_SLOTS = 4`):
    # 6 words at IN_BASE[0..5]: [b0, b1, b2, b3, closed, winner] -> registers (x5, x6, x7, x8, x9, x18)
    # 100% branchless, constant-memory-trace, constant-cost on ALL secret bids & secret `amount`!
    a = _V3SymAsm()
    # Prologue (0..5): load 6 state words
    a.emit("LD", 5, 10, 0)            # 0: x5  = b0 (secret)
    a.emit("LD", 6, 10, 8)            # 1: x6  = b1 (secret)
    a.emit("LD", 7, 10, 16)           # 2: x7  = b2 (secret)
    a.emit("LD", 8, 10, 24)           # 3: x8  = b3 (secret)
    a.emit("LD", 9, 10, 32)           # 4: x9  = closed (public)
    a.emit("LD", 18, 10, 40)          # 5: x18 = winner (public)
    a.emit("BNE", 12, 0, "chk_close") # 6: dispatch cmd == 0

    # === cmd 0: bid(a0=user [public < 4], a1=amount [secret]) ===
    a.emit("BNE", 9, 0, "rej")        # 7: public branch on closed
    a.emit("ADDI", 28, 0, 4)          # 8
    a.emit("BGEU", 13, 28, "rej")     # 9: public branch on user >= 4
    i_bid_slots: List[int] = []
    for slot, reg in ((0, 5), (1, 6), (2, 7), (3, 8)):
        i_bid_slots.append(a.emit("XORI", 28, 13, slot))
        a.emit("SLTIU", 28, 28, 1)
        a.emit("SUB", 28, 0, 28)
        a.emit("XORI", 29, 28, -1)
        a.emit("AND", 30, 14, 28)
        a.emit("AND", 31, reg, 29)
        a.emit("OR", reg, 30, 31)
    i_bid_ep = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8); a.emit("SD", 16, 7, 16); a.emit("SD", 16, 8, 24)
    a.emit("SD", 16, 9, 32); a.emit("SD", 16, 18, 40)
    a.emit("ADDI", 10, 0, 0); a.emit("ADDI", 11, 0, 0); a.emit("ADDI", 12, 0, 0)
    a.emit("JALR", 0, 1, 0)

    # === cmd 1: close() -> branchless 4-slot argmax matching `V3Semantics.v3ArgExtremum true` ===
    i_close = a.label("chk_close")
    a.emit("ADDI", 28, 0, 1)
    a.emit("BNE", 12, 28, "chk_rec")
    a.emit("BNE", 9, 0, "rej")        # public branch on closed
    a.emit("ADDI", 28, 5, 0)          # best_v = b0
    a.emit("ADDI", 18, 0, 0)          # winner = 0
    i_arg_steps: List[int] = []
    for slot, reg in ((1, 6), (2, 7), (3, 8)):
        i_arg_steps.append(a.emit("SLTU", 29, 28, reg))
        a.emit("SUB", 29, 0, 29)
        a.emit("XORI", 30, 29, -1)
        a.emit("AND", 31, reg, 29)
        a.emit("AND", 24, 28, 30)
        a.emit("OR", 28, 31, 24)
        a.emit("ADDI", 25, 0, slot)
        a.emit("AND", 31, 25, 29)
        a.emit("AND", 24, 18, 30)
        a.emit("OR", 18, 31, 24)
    i_close_set = a.emit("ADDI", 9, 0, 1)  # closed = 1
    i_close_ep = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8); a.emit("SD", 16, 7, 16); a.emit("SD", 16, 8, 24)
    a.emit("SD", 16, 9, 32); a.emit("SD", 16, 18, 40)
    a.emit("ADDI", 10, 0, 0); a.emit("ADDI", 11, 18, 0); a.emit("ADDI", 12, 0, 0)
    a.emit("JALR", 0, 1, 0)

    # === cmd 2: recover() -> branchless 1-step self-stabilization ===
    i_rec = a.label("chk_rec")
    a.emit("ADDI", 28, 0, 2)
    a.emit("BNE", 12, 28, "rej")
    a.emit("SLTU", 9, 0, 9)           # normalize closed ∈ {0, 1}
    a.emit("SUB", 28, 0, 9)           # mask = allOnes if closed == 1 else 0
    a.emit("AND", 18, 18, 28)         # (!closed) -> (winner == 0) in 1 step!
    i_rec_ep = a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8); a.emit("SD", 16, 7, 16); a.emit("SD", 16, 8, 24)
    a.emit("SD", 16, 9, 32); a.emit("SD", 16, 18, 40)
    a.emit("ADDI", 10, 0, 0); a.emit("ADDI", 11, 0, 0); a.emit("ADDI", 12, 0, 0)
    a.emit("JALR", 0, 1, 0)

    # === reject ===
    i_rej = a.label("rej")
    a.emit("SD", 16, 5, 0)
    a.emit("SD", 16, 6, 8); a.emit("SD", 16, 7, 16); a.emit("SD", 16, 8, 24)
    a.emit("SD", 16, 9, 32); a.emit("SD", 16, 18, 40)
    a.emit("ADDI", 10, 0, 1); a.emit("ADDI", 11, 0, 0); a.emit("ADDI", 12, 0, 0)
    a.emit("JALR", 0, 1, 0)

    words, leans = a.resolve()
    # Worst path is close(): 37 alu, 12 mem, 4 branch = 53 steps << 256!
    cost = CostBound.linear(0, 40, 0, 12, 0, 5, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    fetch_block = _V3SymAsm.emit_fetch_lemmas(leans)

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Constitution.V3Semantics
import Wrela.Core.RelationsAndOwnership
import Wrela.Core.HyperProbReflect

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Constitution.V3Semantics
open Wrela.Core.RelationsAndOwnership
open Wrela.Core.HyperProbReflect

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{fetch_block}
private theorem reg_eq {{s s' : MachineState}} {{rd : Reg}} {{v : Word}}
    (hr : ∀ r, s'.getReg r = if r = rd then v else s.getReg r) : s'.getReg rd = v :=
  (hr rd).trans (ite_eq_left_of_eq_true _ _ (eq_true rfl))

private theorem reg_ne {{s s' : MachineState}} {{rd : Reg}} {{v : Word}}
    (hr : ∀ r, s'.getReg r = if r = rd then v else s.getReg r) (r : Reg) (hne : r ≠ rd) :
    s'.getReg r = s.getReg r :=
  (hr r).trans (ite_eq_right_of_eq_false _ _ (eq_false hne))

private theorem pc_add4 (k : Nat) (hk : k < 200) :
    (CODE_BASE + BitVec.ofNat 64 (4 * k)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hcb : CODE_BASE.toNat = 0x80000000 := rfl
  have h4 : (4#64 : Word).toNat = 4 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hcb, h4]; omega

private theorem sext12_small (v : Nat) (hv : v < 2048) :
    BitVec.signExtend 64 (BitVec.ofNat 12 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hto : (BitVec.ofNat 12 v).toNat = v := Nat.mod_eq_of_lt (by omega)
  have hmsb : (BitVec.ofNat 12 v).msb = false := by
    rw [BitVec.msb_eq_decide, hto]; exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth, hto, Nat.add_zero,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bsel64_one (a b : Word) :
    ((a &&& (0#64 - 1#64)) ||| (b &&& ((0#64 - 1#64) ^^^ BitVec.signExtend 64 0xfff#12))) = a := by
  have hm : (0#64 - 1#64 : Word) = BitVec.allOnes 64 := rfl
  have hnm : (BitVec.allOnes 64 ^^^ BitVec.signExtend 64 0xfff#12) = 0#64 := rfl
  rw [hm, hnm, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

private theorem bsel64_zero (a b : Word) :
    ((a &&& (0#64 - 0#64)) ||| (b &&& ((0#64 - 0#64) ^^^ BitVec.signExtend 64 0xfff#12))) = b := by
  have hm : (0#64 - 0#64 : Word) = 0#64 := rfl
  have hnm : ((0#64 : Word) ^^^ BitVec.signExtend 64 0xfff#12) = BitVec.allOnes 64 := rfl
  rw [hm, hnm, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

private theorem bsel64_bool (c : Bool) (a b : Word) :
    let m := 0#64 - (if c then 1#64 else 0#64)
    ((a &&& m) ||| (b &&& (m ^^^ BitVec.signExtend 64 0xfff#12))) = if c then a else b := by
  cases c
  · simpa using bsel64_zero a b
  · simpa using bsel64_one a b

private theorem xor_ult1_eq (u k : Word) :
    BitVec.ult (u ^^^ k) 1#64 = decide (u = k) := by
  by_cases h : u = k
  · subst h; rw [BitVec.xor_self]; simp
  · have hne : u ^^^ k ≠ 0#64 := by
      intro hz; apply h
      apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun x => x.getLsbD i) hz
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi
      cases hu : u.getLsbD i <;> cases hk : k.getLsbD i <;> simp_all
    have hpos : 1 ≤ (u ^^^ k).toNat := by
      cases hn : (u ^^^ k).toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq hn) hne
      | succ _ => omega
    have h1 : (1#64 : Word).toNat = 1 := rfl
    unfold BitVec.ult
    rw [h1, decide_eq_false (by omega), decide_eq_false h]

/-- Opaque trace-emitting single-step combinators (fast elaboration). -/
private inductive ObsStepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) (ev : ObsEvent) : Prop where
  | mk (s' : MachineState)
      (hstep : stepWithObs s = some (s', ev))
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = s.mem)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive ObsStepPC (s : MachineState) (pc' : Word) (c : CostVec) (ev : ObsEvent) : Prop where
  | mk (s' : MachineState)
      (hstep : stepWithObs s = some (s', ev))
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = s.mem)
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive ObsStepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) (ev : ObsEvent) : Prop where
  | mk (s' : MachineState)
      (hstep : stepWithObs s = some (s', ev))
      (hpc : s'.pc = pc')
      (hcode : s'.code = s.code)
      (hmem : s'.mem = m')
      (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem obs_step_enc {{s s' : MachineState}} {{i : Instr}}
    (hvalid : i.validEncoding)
    (hfetch : s.code s.pc = some (encode i))
    (hstep : step s = some s') :
    stepWithObs s = some (s', {{
      pc            := s.pc
      memAddr       := instrMemAddr s i
      varLatencyOps := instrVarLatencyObs s i
      cost          := instrCost i
    }}) := by
  unfold stepWithObs; rw [hstep, hfetch]; dsimp only; rw [decode_encode i hvalid]

private theorem mk_obs_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}} {{i : Instr}}
    (hrd : rd ≠ .x0) (hfetch : s.code s.pc = some (encode i)) (hvalid : i.validEncoding)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ObsStepReg s rd v pc' c {{ pc := s.pc, memAddr := instrMemAddr s i, varLatencyOps := instrVarLatencyObs s i, cost := instrCost i }} :=
  ⟨_, obs_step_enc hvalid hfetch hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_obs_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}} {{i : Instr}}
    (hfetch : s.code s.pc = some (encode i)) (hvalid : i.validEncoding)
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ObsStepPC s pc' c {{ pc := s.pc, memAddr := instrMemAddr s i, varLatencyOps := instrVarLatencyObs s i, cost := instrCost i }} :=
  ⟨_, obs_step_enc hvalid hfetch hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_obs_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}} {{i : Instr}}
    (hfetch : s.code s.pc = some (encode i)) (hvalid : i.validEncoding)
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ObsStepMem s m' pc' c {{ pc := s.pc, memAddr := instrMemAddr s i, varLatencyOps := instrVarLatencyObs s i, cost := instrCost i }} :=
  ⟨_, obs_step_enc hvalid hfetch hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem stepNWithObs_rw (n : Nat) (s s1 : MachineState) (ev : ObsEvent)
    (h1 : stepWithObs s = some (s1, ev)) :
    stepNWithObs (n + 1) s = (stepNWithObs n s1).map (fun p => (p.1, ev :: p.2)) := by
  conv => lhs; unfold stepNWithObs
  rw [h1]; dsimp only
  cases stepNWithObs n s1 <;> rfl

private theorem stepNWithObs_trans {{n1 n2 : Nat}} {{s s1 s2 : MachineState}} {{tr1 tr2 : List ObsEvent}}
    (h1 : stepNWithObs n1 s = some (s1, tr1))
    (h2 : stepNWithObs n2 s1 = some (s2, tr2)) :
    stepNWithObs (n1 + n2) s = some (s2, tr1 ++ tr2) := by
  induction n1 generalizing s tr1 with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | succ k ih =>
    unfold stepNWithObs at h1
    cases hs : stepWithObs s with
    | none => simp [hs] at h1
    | some p =>
      rcases p with ⟨sm, ev⟩
      simp only [hs] at h1
      cases hr : stepNWithObs k sm with
      | none => simp [hr] at h1
      | some q =>
        rcases q with ⟨sq, trq⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [Nat.succ_add, stepNWithObs_rw (k + n2) s sm ev hs, ih hr]
        rfl

/-- Full 4-slot secret bid map matching `V3Semantics.V3_MAP_SLOTS = 4`. -/
structure BidMap4 where
  b0 : Word
  b1 : Word
  b2 : Word
  b3 : Word
  deriving DecidableEq, Repr

/-- Exact 4-slot argmax declassification (breaking ties by smallest slot index `0..3`). -/
def closeDeclassify4 (b : BidMap4) : Word :=
  let (bv1, bk1) := if BitVec.ult b.b0 b.b1 then (b.b1, 1#64) else (b.b0, 0#64)
  let (bv2, bk2) := if BitVec.ult bv1 b.b2 then (b.b2, 2#64) else (bv1, bk1)
  if BitVec.ult bv2 b.b3 then 3#64 else bk2

private theorem v3ValLtBool_u64 (a b : Word) :
    v3ValLtBool (.u64 a) (.u64 b) = some (BitVec.ult a b) := by
  simp [v3ValLtBool, v3ValOrd, BitVec.ult, Int.ofNat_lt]

/-- Proof that `closeDeclassify4` matches `Wrela.Constitution.V3Semantics.v3ArgExtremum true`
    bit-for-bit on the full 4-slot map `[(0, b0), (1, b1), (2, b2), (3, b3)]`! -/
theorem closeDeclassify4_eq_v3ArgExtremum (b : BidMap4) :
    v3ArgExtremum true [(0#64, .u64 b.b0), (1#64, .u64 b.b1), (2#64, .u64 b.b2), (3#64, .u64 b.b3)] =
      .u64 (closeDeclassify4 b) := by
  unfold v3ArgExtremum closeDeclassify4
  simp only [List.foldl_cons, List.foldl_nil, v3ValLtBool_u64]
  have h10 : ((1#64 : Word).toNat < (0#64 : Word).toNat) = False := by decide
  have h20 : ((2#64 : Word).toNat < (0#64 : Word).toNat) = False := by decide
  have h21 : ((2#64 : Word).toNat < (1#64 : Word).toNat) = False := by decide
  have h30 : ((3#64 : Word).toNat < (0#64 : Word).toNat) = False := by decide
  have h31 : ((3#64 : Word).toNat < (1#64 : Word).toNat) = False := by decide
  have h32 : ((3#64 : Word).toNat < (2#64 : Word).toNat) = False := by decide
  cases h1 : BitVec.ult b.b0 b.b1 <;>
    simp only [h1, h10, Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.and_false,
      decide_false, ↓reduceIte, v3ValLtBool_u64]
  · cases h2 : BitVec.ult b.b0 b.b2 <;>
      simp only [h2, h20, Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.and_false,
        decide_false, ↓reduceIte, v3ValLtBool_u64]
    · cases h3 : BitVec.ult b.b0 b.b3 <;>
        simp [h3, h30]
    · cases h3 : BitVec.ult b.b2 b.b3 <;>
        simp [h3, h32]
  · cases h2 : BitVec.ult b.b1 b.b2 <;>
      simp only [h2, h21, Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.and_false,
        decide_false, ↓reduceIte, v3ValLtBool_u64]
    · cases h3 : BitVec.ult b.b1 b.b3 <;>
        simp [h3, h31]
    · cases h3 : BitVec.ult b.b2 b.b3 <;>
        simp [h3, h32]

private def aluEv (k : Nat) : ObsEvent :=
  {{ pc := CODE_BASE + BitVec.ofNat 64 (4 * k), memAddr := none, varLatencyOps := none, cost := {{ alu := 1 }} }}

private def brEv (k : Nat) : ObsEvent :=
  {{ pc := CODE_BASE + BitVec.ofNat 64 (4 * k), memAddr := none, varLatencyOps := none, cost := {{ branch := 1 }} }}

private def memEv (k : Nat) (addr : Word) : ObsEvent :=
  {{ pc := CODE_BASE + BitVec.ofNat 64 (4 * k), memAddr := some addr, varLatencyOps := none, cost := {{ mem := 1 }} }}

private def prologueObs6 : List ObsEvent :=
  [ memEv 0 (IN_BASE + BitVec.signExtend 64 0#12)
  , memEv 1 (IN_BASE + BitVec.signExtend 64 8#12)
  , memEv 2 (IN_BASE + BitVec.signExtend 64 16#12)
  , memEv 3 (IN_BASE + BitVec.signExtend 64 24#12)
  , memEv 4 (IN_BASE + BitVec.signExtend 64 32#12)
  , memEv 5 (IN_BASE + BitVec.signExtend 64 40#12) ]

private def bidSlotObs (k : Nat) : List ObsEvent :=
  [ aluEv k, aluEv (k + 1), aluEv (k + 2), aluEv (k + 3), aluEv (k + 4), aluEv (k + 5), aluEv (k + 6) ]

private def argmaxStepObs (k : Nat) : List ObsEvent :=
  [ aluEv k, aluEv (k + 1), aluEv (k + 2), aluEv (k + 3), aluEv (k + 4),
    aluEv (k + 5), aluEv (k + 6), aluEv (k + 7), aluEv (k + 8), aluEv (k + 9) ]

private def epilogueObs6 (k : Nat) : List ObsEvent :=
  [ memEv k       (OUT_BASE + BitVec.signExtend 64 0#12)
  , memEv (k + 1) (OUT_BASE + BitVec.signExtend 64 8#12)
  , memEv (k + 2) (OUT_BASE + BitVec.signExtend 64 16#12)
  , memEv (k + 3) (OUT_BASE + BitVec.signExtend 64 24#12)
  , memEv (k + 4) (OUT_BASE + BitVec.signExtend 64 32#12)
  , memEv (k + 5) (OUT_BASE + BitVec.signExtend 64 40#12)
  , aluEv (k + 6), aluEv (k + 7), aluEv (k + 8), brEv (k + 9) ]

/-- Shared 6-step secret-independent prologue loading `[b0, b1, b2, b3, closed, winner]`. -/
private theorem obs_prologue6 (b : BidMap4) (closed winner cmd a0 a1 a2 : Word) :
    ∃ s6,
      stepNWithObs 6 (initMachineState candidateWords [b.b0, b.b1, b.b2, b.b3, closed, winner] cmd a0 a1 a2) =
        some (s6, prologueObs6) ∧
      s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) ∧
      s6.code = loadWords CODE_BASE candidateWords ∧
      s6.cost = {{ mem := 6 }} ∧
      s6.getReg .x1 = HALT_ADDR ∧
      s6.getReg .x5 = b.b0 ∧ s6.getReg .x6 = b.b1 ∧ s6.getReg .x7 = b.b2 ∧ s6.getReg .x8 = b.b3 ∧
      s6.getReg .x9 = closed ∧ s6.getReg .x18 = winner ∧
      s6.getReg .x12 = cmd ∧ s6.getReg .x13 = a0 ∧ s6.getReg .x14 = a1 ∧ s6.getReg .x16 = OUT_BASE := by
  let st := [b.b0, b.b1, b.b2, b.b3, closed, winner]
  let s0 := initMachineState candidateWords st cmd a0 a1 a2
  have hf0 : s0.code s0.pc = some (encode (.LD .x5 .x10 0#12)) := by
    simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hc_0
  obtain ⟨s1, ho0, hp1', hcd1', hm1', hc1, hr1⟩ := mk_obs_reg (by decide) hf0 trivial
    (step_LD s0 .x5 .x10 0#12 hf0 (by change isValidAlignedAddr (IN_BASE + BitVec.signExtend 64 0#12) 8 = true; decide))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  have hx10_1 : s1.getReg .x10 = IN_BASE := by rw [reg_ne hr1 _ (by decide)]; rfl
  have hx5_1 : s1.getReg .x5 = b.b0 := by
    rw [reg_eq hr1]; change readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * 0)) = b.b0
    rw [readDword_initPureMem st 0 (by simp [st]) (by simp [st, MAX_ARRAY_LEN])]; rfl
  have hf1 : s1.code s1.pc = some (encode (.LD .x6 .x10 8#12)) := by rw [hcd1', hp1]; exact hc_1
  obtain ⟨s2, ho1, hp2', hcd2', hm2', hc2, hr2⟩ := mk_obs_reg (by decide) hf1 trivial (step_LD s1 .x6 .x10 8#12 hf1 (by rw [hx10_1]; decide))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; decide
  have hx10_2 : s2.getReg .x10 = IN_BASE := by rw [reg_ne hr2 _ (by decide), hx10_1]
  have hx6_2 : s2.getReg .x6 = b.b1 := by
    rw [reg_eq hr2, hm1', hx10_1]; change readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * 1)) = b.b1
    rw [readDword_initPureMem st 1 (by simp [st]) (by simp [st, MAX_ARRAY_LEN])]; rfl
  have hf2 : s2.code s2.pc = some (encode (.LD .x7 .x10 16#12)) := by rw [hcd2', hcd1', hp2]; exact hc_2
  obtain ⟨s3, ho2, hp3', hcd3', hm3', hc3, hr3⟩ := mk_obs_reg (by decide) hf2 trivial (step_LD s2 .x7 .x10 16#12 hf2 (by rw [hx10_2]; decide))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; decide
  have hx10_3 : s3.getReg .x10 = IN_BASE := by rw [reg_ne hr3 _ (by decide), hx10_2]
  have hx7_3 : s3.getReg .x7 = b.b2 := by
    rw [reg_eq hr3, hm2', hm1', hx10_2]; change readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * 2)) = b.b2
    rw [readDword_initPureMem st 2 (by simp [st]) (by simp [st, MAX_ARRAY_LEN])]; rfl
  have hf3 : s3.code s3.pc = some (encode (.LD .x8 .x10 24#12)) := by rw [hcd3', hcd2', hcd1', hp3]; exact hc_3
  obtain ⟨s4, ho3, hp4', hcd4', hm4', hc4, hr4⟩ := mk_obs_reg (by decide) hf3 trivial (step_LD s3 .x8 .x10 24#12 hf3 (by rw [hx10_3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; decide
  have hx10_4 : s4.getReg .x10 = IN_BASE := by rw [reg_ne hr4 _ (by decide), hx10_3]
  have hx8_4 : s4.getReg .x8 = b.b3 := by
    rw [reg_eq hr4, hm3', hm2', hm1', hx10_3]; change readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * 3)) = b.b3
    rw [readDword_initPureMem st 3 (by simp [st]) (by simp [st, MAX_ARRAY_LEN])]; rfl
  have hf4 : s4.code s4.pc = some (encode (.LD .x9 .x10 32#12)) := by rw [hcd4', hcd3', hcd2', hcd1', hp4]; exact hc_4
  obtain ⟨s5, ho4, hp5', hcd5', hm5', hc5, hr5⟩ := mk_obs_reg (by decide) hf4 trivial (step_LD s4 .x9 .x10 32#12 hf4 (by rw [hx10_4]; decide))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by rw [hp5', hp4]; decide
  have hx10_5 : s5.getReg .x10 = IN_BASE := by rw [reg_ne hr5 _ (by decide), hx10_4]
  have hx9_5 : s5.getReg .x9 = closed := by
    rw [reg_eq hr5, hm4', hm3', hm2', hm1', hx10_4]; change readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * 4)) = closed
    rw [readDword_initPureMem st 4 (by simp [st]) (by simp [st, MAX_ARRAY_LEN])]; rfl
  have hf5 : s5.code s5.pc = some (encode (.LD .x18 .x10 40#12)) := by rw [hcd5', hcd4', hcd3', hcd2', hcd1', hp5]; exact hc_5
  obtain ⟨s6, ho5, hp6', hcd6', _, hc6, hr6⟩ := mk_obs_reg (by decide) hf5 trivial (step_LD s5 .x18 .x10 40#12 hf5 (by rw [hx10_5]; decide))
  have hx18_6 : s6.getReg .x18 = winner := by
    rw [reg_eq hr6, hm5', hm4', hm3', hm2', hm1', hx10_5]; change readDword (initMemWords IN_BASE st) (IN_BASE + BitVec.ofNat 64 (8 * 5)) = winner
    rw [readDword_initPureMem st 5 (by simp [st]) (by simp [st, MAX_ARRAY_LEN])]; rfl
  have hrun : stepNWithObs 6 s0 = some (s6, prologueObs6) := by
    rw [stepNWithObs_rw 5 s0 s1 _ ho0, stepNWithObs_rw 4 s1 s2 _ ho1,
        stepNWithObs_rw 3 s2 s3 _ ho2, stepNWithObs_rw 2 s3 s4 _ ho3,
        stepNWithObs_rw 1 s4 s5 _ ho4, stepNWithObs_rw 0 s5 s6 _ ho5]
    simp only [stepNWithObs, Option.map_some, prologueObs6, memEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, hp1, hp2, hp3, hp4, hp5,
      hx10_1, hx10_2, hx10_3, hx10_4, hx10_5]; rfl
  refine ⟨s6, hrun, by rw [hp6', hp5]; decide, by rw [hcd6', hcd5', hcd4', hcd3', hcd2', hcd1']; rfl,
    by rw [hc6, hc5, hc4, hc3, hc2, hc1]; rfl,
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), hx5_1],
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), hx6_2],
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), hx7_3],
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), hx8_4],
    by rw [reg_ne hr6 _ (by decide), hx9_5], hx18_6,
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl,
    by rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl⟩

/-- Shared 7-step branchless constant-time bid-slot update (`rk := if x13 == slot then x14 else rk`). -/
private theorem obs_bid_slot (s : MachineState) (k slot : Nat) (rk : Reg)
    (hk : k < 150) (hslot : slot < 4)
    (hrk0 : rk ≠ .x0) (hrk13 : rk ≠ .x13) (hrk14 : rk ≠ .x14)
    (hrk28 : rk ≠ .x28) (hrk29 : rk ≠ .x29) (hrk30 : rk ≠ .x30) (hrk31 : rk ≠ .x31)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hf0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode (.XORI .x28 .x13 (BitVec.ofNat 12 slot))))
    (hf1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) = some (encode (.SLTIU .x28 .x28 1#12)))
    (hf2 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) = some (encode (.SUB .x28 .x0 .x28)))
    (hf3 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) = some (encode (.XORI .x29 .x28 0xfff#12)))
    (hf4 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 4))) = some (encode (.AND .x30 .x14 .x28)))
    (hf5 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 5))) = some (encode (.AND .x31 rk .x29)))
    (hf6 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 6))) = some (encode (.OR rk .x30 .x31))) :
    ∃ s',
      stepNWithObs 7 s = some (s', bidSlotObs k) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s.cost + {{ alu := 7 }} ∧
      s'.getReg rk = (if s.getReg .x13 = BitVec.ofNat 64 slot then s.getReg .x14 else s.getReg rk) ∧
      (∀ r, r ≠ rk → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have hf0' : s.code s.pc = some (encode (.XORI .x28 .x13 (BitVec.ofNat 12 slot))) := by rw [hsc, hpc]; exact hf0
  obtain ⟨s1, ho0, hp1', hcd1', _, hc1, hr1⟩ := mk_obs_reg (by decide) hf0' trivial (step_XORI s .x28 .x13 (BitVec.ofNat 12 slot) hf0')
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc]; exact pc_add4 k (by omega)
  have hf1' : s1.code s1.pc = some (encode (.SLTIU .x28 .x28 1#12)) := by rw [hcd1', hsc, hp1]; exact hf1
  obtain ⟨s2, ho1, hp2', hcd2', _, hc2, hr2⟩ := mk_obs_reg (by decide) hf1' trivial (step_SLTIU s1 .x28 .x28 1#12 hf1')
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1]; exact pc_add4 (k + 1) (by omega)
  have hf2' : s2.code s2.pc = some (encode (.SUB .x28 .x0 .x28)) := by rw [hcd2', hcd1', hsc, hp2]; exact hf2
  obtain ⟨s3, ho2, hp3', hcd3', _, hc3, hr3⟩ := mk_obs_reg (by decide) hf2' trivial (step_SUB s2 .x28 .x0 .x28 hf2')
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2]; exact pc_add4 (k + 2) (by omega)
  have hf3' : s3.code s3.pc = some (encode (.XORI .x29 .x28 0xfff#12)) := by rw [hcd3', hcd2', hcd1', hsc, hp3]; exact hf3
  obtain ⟨s4, ho3, hp4', hcd4', _, hc4, hr4⟩ := mk_obs_reg (by decide) hf3' trivial (step_XORI s3 .x29 .x28 0xfff#12 hf3')
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3]; exact pc_add4 (k + 3) (by omega)
  have hf4' : s4.code s4.pc = some (encode (.AND .x30 .x14 .x28)) := by rw [hcd4', hcd3', hcd2', hcd1', hsc, hp4]; exact hf4
  obtain ⟨s5, ho4, hp5', hcd5', _, hc5, hr5⟩ := mk_obs_reg (by decide) hf4' trivial (step_AND s4 .x30 .x14 .x28 hf4')
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4]; exact pc_add4 (k + 4) (by omega)
  have hf5' : s5.code s5.pc = some (encode (.AND .x31 rk .x29)) := by rw [hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp5]; exact hf5
  obtain ⟨s6, ho5, hp6', hcd6', _, hc6, hr6⟩ := mk_obs_reg (by decide) hf5' trivial (step_AND s5 .x31 rk .x29 hf5')
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5]; exact pc_add4 (k + 5) (by omega)
  have hf6' : s6.code s6.pc = some (encode (.OR rk .x30 .x31)) := by rw [hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp6]; exact hf6
  obtain ⟨s7, ho6, hp7', hcd7', _, hc7, hr7⟩ := mk_obs_reg hrk0 hf6' trivial (step_OR s6 rk .x30 .x31 hf6')
  have hrun : stepNWithObs 7 s = some (s7, bidSlotObs k) := by
    rw [stepNWithObs_rw 6 s s1 _ ho0, stepNWithObs_rw 5 s1 s2 _ ho1, stepNWithObs_rw 4 s2 s3 _ ho2,
        stepNWithObs_rw 3 s3 s4 _ ho3, stepNWithObs_rw 2 s4 s5 _ ho4, stepNWithObs_rw 1 s5 s6 _ ho5,
        stepNWithObs_rw 0 s6 s7 _ ho6]
    simp only [stepNWithObs, Option.map_some, bidSlotObs, aluEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, hpc, hp1, hp2, hp3, hp4, hp5, hp6]
  have hx28_2 : s2.getReg .x28 = if decide (s.getReg .x13 = BitVec.ofNat 64 slot) then 1#64 else 0#64 := by
    rw [reg_eq hr2, reg_eq hr1, sext12_small slot (by omega)]
    have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
    rw [h1, xor_ult1_eq]
  have hx28_3 : s3.getReg .x28 = 0#64 - (if decide (s.getReg .x13 = BitVec.ofNat 64 slot) then 1#64 else 0#64) := by
    rw [reg_eq hr3, MachineState.getReg_x0, hx28_2]
  have hxrk_7 : s7.getReg rk = if s.getReg .x13 = BitVec.ofNat 64 slot then s.getReg .x14 else s.getReg rk := by
    rw [reg_eq hr7, reg_ne hr6 _ (by decide), reg_eq hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide),
        reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide),
        reg_eq hr6, reg_ne hr5 rk hrk30, reg_ne hr4 rk hrk29, reg_ne hr3 rk hrk28, reg_ne hr2 rk hrk28, reg_ne hr1 rk hrk28,
        reg_ne hr5 .x29 (by decide), reg_eq hr4, reg_ne hr4 .x28 (by decide), hx28_3]
    simpa [decide_eq_true_eq] using bsel64_bool (decide (s.getReg .x13 = BitVec.ofNat 64 slot)) (s.getReg .x14) (s.getReg rk)
  refine ⟨s7, hrun, by rw [hp7', hp6]; exact pc_add4 (k + 6) (by omega),
    by rw [hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc],
    by rw [hc7, hc6, hc5, hc4, hc3, hc2, hc1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    hxrk_7,
    fun r h1 h2 h3 h4 h5 => by
      rw [reg_ne hr7 r h1, reg_ne hr6 r h5, reg_ne hr5 r h4, reg_ne hr4 r h3, reg_ne hr3 r h2, reg_ne hr2 r h2, reg_ne hr1 r h2]⟩

/-- Shared 10-step branchless constant-time argmax update (`(x28, x18)` vs `(rk, slot)`). -/
private theorem obs_argmax_step (s : MachineState) (k slot : Nat) (rk : Reg)
    (hk : k < 150) (hslot : slot < 4)
    (hrk18 : rk ≠ .x18) (hrk24 : rk ≠ .x24) (hrk25 : rk ≠ .x25)
    (hrk28 : rk ≠ .x28) (hrk29 : rk ≠ .x29) (hrk30 : rk ≠ .x30) (hrk31 : rk ≠ .x31)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hf0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode (.SLTU .x29 .x28 rk)))
    (hf1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) = some (encode (.SUB .x29 .x0 .x29)))
    (hf2 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) = some (encode (.XORI .x30 .x29 0xfff#12)))
    (hf3 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) = some (encode (.AND .x31 rk .x29)))
    (hf4 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 4))) = some (encode (.AND .x24 .x28 .x30)))
    (hf5 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 5))) = some (encode (.OR .x28 .x31 .x24)))
    (hf6 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 6))) = some (encode (.ADDI .x25 .x0 (BitVec.ofNat 12 slot))))
    (hf7 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 7))) = some (encode (.AND .x31 .x25 .x29)))
    (hf8 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 8))) = some (encode (.AND .x24 .x18 .x30)))
    (hf9 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 9))) = some (encode (.OR .x18 .x31 .x24))) :
    ∃ s',
      stepNWithObs 10 s = some (s', argmaxStepObs k) ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 10)) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s.cost + {{ alu := 10 }} ∧
      s'.getReg .x28 = (if BitVec.ult (s.getReg .x28) (s.getReg rk) then s.getReg rk else s.getReg .x28) ∧
      s'.getReg .x18 = (if BitVec.ult (s.getReg .x28) (s.getReg rk) then BitVec.ofNat 64 slot else s.getReg .x18) ∧
      (∀ r, r ≠ .x18 → r ≠ .x24 → r ≠ .x25 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have hf0' : s.code s.pc = some (encode (.SLTU .x29 .x28 rk)) := by rw [hsc, hpc]; exact hf0
  obtain ⟨s1, ho0, hp1', hcd1', _, hc1, hr1⟩ := mk_obs_reg (by decide) hf0' trivial (step_SLTU s .x29 .x28 rk hf0')
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc]; exact pc_add4 k (by omega)
  have hf1' : s1.code s1.pc = some (encode (.SUB .x29 .x0 .x29)) := by rw [hcd1', hsc, hp1]; exact hf1
  obtain ⟨s2, ho1, hp2', hcd2', _, hc2, hr2⟩ := mk_obs_reg (by decide) hf1' trivial (step_SUB s1 .x29 .x0 .x29 hf1')
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1]; exact pc_add4 (k + 1) (by omega)
  have hf2' : s2.code s2.pc = some (encode (.XORI .x30 .x29 0xfff#12)) := by rw [hcd2', hcd1', hsc, hp2]; exact hf2
  obtain ⟨s3, ho2, hp3', hcd3', _, hc3, hr3⟩ := mk_obs_reg (by decide) hf2' trivial (step_XORI s2 .x30 .x29 0xfff#12 hf2')
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2]; exact pc_add4 (k + 2) (by omega)
  have hf3' : s3.code s3.pc = some (encode (.AND .x31 rk .x29)) := by rw [hcd3', hcd2', hcd1', hsc, hp3]; exact hf3
  obtain ⟨s4, ho3, hp4', hcd4', _, hc4, hr4⟩ := mk_obs_reg (by decide) hf3' trivial (step_AND s3 .x31 rk .x29 hf3')
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3]; exact pc_add4 (k + 3) (by omega)
  have hf4' : s4.code s4.pc = some (encode (.AND .x24 .x28 .x30)) := by rw [hcd4', hcd3', hcd2', hcd1', hsc, hp4]; exact hf4
  obtain ⟨s5, ho4, hp5', hcd5', _, hc5, hr5⟩ := mk_obs_reg (by decide) hf4' trivial (step_AND s4 .x24 .x28 .x30 hf4')
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4]; exact pc_add4 (k + 4) (by omega)
  have hf5' : s5.code s5.pc = some (encode (.OR .x28 .x31 .x24)) := by rw [hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp5]; exact hf5
  obtain ⟨s6, ho5, hp6', hcd6', _, hc6, hr6⟩ := mk_obs_reg (by decide) hf5' trivial (step_OR s5 .x28 .x31 .x24 hf5')
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5]; exact pc_add4 (k + 5) (by omega)
  have hf6' : s6.code s6.pc = some (encode (.ADDI .x25 .x0 (BitVec.ofNat 12 slot))) := by rw [hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp6]; exact hf6
  obtain ⟨s7, ho6, hp7', hcd7', _, hc7, hr7⟩ := mk_obs_reg (by decide) hf6' trivial (step_ADDI s6 .x25 .x0 (BitVec.ofNat 12 slot) hf6')
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6]; exact pc_add4 (k + 6) (by omega)
  have hf7' : s7.code s7.pc = some (encode (.AND .x31 .x25 .x29)) := by rw [hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp7]; exact hf7
  obtain ⟨s8, ho7, hp8', hcd8', _, hc8, hr8⟩ := mk_obs_reg (by decide) hf7' trivial (step_AND s7 .x31 .x25 .x29 hf7')
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 8)) := by rw [hp8', hp7]; exact pc_add4 (k + 7) (by omega)
  have hf8' : s8.code s8.pc = some (encode (.AND .x24 .x18 .x30)) := by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp8]; exact hf8
  obtain ⟨s9, ho8, hp9', hcd9', _, hc9, hr9⟩ := mk_obs_reg (by decide) hf8' trivial (step_AND s8 .x24 .x18 .x30 hf8')
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 9)) := by rw [hp9', hp8]; exact pc_add4 (k + 8) (by omega)
  have hf9' : s9.code s9.pc = some (encode (.OR .x18 .x31 .x24)) := by rw [hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp9]; exact hf9
  obtain ⟨s10, ho9, hp10', hcd10', _, hc10, hr10⟩ := mk_obs_reg (by decide) hf9' trivial (step_OR s9 .x18 .x31 .x24 hf9')
  have hrun : stepNWithObs 10 s = some (s10, argmaxStepObs k) := by
    rw [stepNWithObs_rw 9 s s1 _ ho0, stepNWithObs_rw 8 s1 s2 _ ho1, stepNWithObs_rw 7 s2 s3 _ ho2,
        stepNWithObs_rw 6 s3 s4 _ ho3, stepNWithObs_rw 5 s4 s5 _ ho4, stepNWithObs_rw 4 s5 s6 _ ho5,
        stepNWithObs_rw 3 s6 s7 _ ho6, stepNWithObs_rw 2 s7 s8 _ ho7, stepNWithObs_rw 1 s8 s9 _ ho8,
        stepNWithObs_rw 0 s9 s10 _ ho9]
    simp only [stepNWithObs, Option.map_some, argmaxStepObs, aluEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, hpc, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9]
  have hx29_2 : s2.getReg .x29 = 0#64 - (if BitVec.ult (s.getReg .x28) (s.getReg rk) then 1#64 else 0#64) := by
    rw [reg_eq hr2, MachineState.getReg_x0, reg_eq hr1]
  have hx30_3 : s3.getReg .x30 = (0#64 - (if BitVec.ult (s.getReg .x28) (s.getReg rk) then 1#64 else 0#64)) ^^^ BitVec.signExtend 64 0xfff#12 := by
    rw [reg_eq hr3, hx29_2]
  have hx28_6 : s6.getReg .x28 = if BitVec.ult (s.getReg .x28) (s.getReg rk) then s.getReg rk else s.getReg .x28 := by
    rw [reg_eq hr6, reg_ne hr5 _ (by decide), reg_eq hr4, reg_ne hr3 rk hrk30, reg_ne hr2 rk hrk29, reg_ne hr1 rk hrk29,
        reg_ne hr3 .x29 (by decide), hx29_2, reg_eq hr5, reg_ne hr4 .x28 (by decide), reg_ne hr3 .x28 (by decide),
        reg_ne hr2 .x28 (by decide), reg_ne hr1 .x28 (by decide), reg_ne hr4 .x30 (by decide), hx30_3]
    exact bsel64_bool (BitVec.ult (s.getReg .x28) (s.getReg rk)) (s.getReg rk) (s.getReg .x28)
  have hx18_10 : s10.getReg .x18 = if BitVec.ult (s.getReg .x28) (s.getReg rk) then BitVec.ofNat 64 slot else s.getReg .x18 := by
    rw [reg_eq hr10, reg_ne hr9 _ (by decide), reg_eq hr8, reg_eq hr7, MachineState.getReg_x0, BitVec.zero_add,
        sext12_small slot (by omega),
        reg_ne hr7 .x29 (by decide), reg_ne hr6 .x29 (by decide), reg_ne hr5 .x29 (by decide),
        reg_ne hr4 .x29 (by decide), reg_ne hr3 .x29 (by decide), hx29_2,
        reg_eq hr9, reg_ne hr8 .x18 (by decide), reg_ne hr7 .x18 (by decide), reg_ne hr6 .x18 (by decide),
        reg_ne hr5 .x18 (by decide), reg_ne hr4 .x18 (by decide), reg_ne hr3 .x18 (by decide),
        reg_ne hr2 .x18 (by decide), reg_ne hr1 .x18 (by decide),
        reg_ne hr8 .x30 (by decide), reg_ne hr7 .x30 (by decide), reg_ne hr6 .x30 (by decide),
        reg_ne hr5 .x30 (by decide), reg_ne hr4 .x30 (by decide), hx30_3]
    exact bsel64_bool (BitVec.ult (s.getReg .x28) (s.getReg rk)) (BitVec.ofNat 64 slot) (s.getReg .x18)
  refine ⟨s10, hrun, by rw [hp10', hp9]; exact pc_add4 (k + 9) (by omega),
    by rw [hcd10', hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc],
    by rw [hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), reg_ne hr8 _ (by decide), reg_ne hr7 _ (by decide), hx28_6],
    hx18_10,
    fun r h1 h2 h3 h4 h5 h6 h7 => by
      rw [reg_ne hr10 r h1, reg_ne hr9 r h2, reg_ne hr8 r h7, reg_ne hr7 r h3, reg_ne hr6 r h4,
          reg_ne hr5 r h2, reg_ne hr4 r h7, reg_ne hr3 r h6, reg_ne hr2 r h5, reg_ne hr1 r h5]⟩

private theorem out_slot6_disjoint (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 6) (hj : j < 6) (hne : i ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) v) (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hpi : (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat = OUT_BASE.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hpj : (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat = OUT_BASE.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply readDword_writeDword_disjoint
  · rw [hpi]; omega
  · rw [hpj]; omega
  · rw [hpi, hpj]; omega

/-- Shared 10-step secret-independent epilogue storing `[x5, x6, x7, x8, x9, x18]` to `OUT_BASE[0..5]`. -/
private theorem obs_epilogue6 (s : MachineState) (k stVal : Nat) (repReg : Reg)
    (hk : k < 150) (hst : stVal < 4) (hrep10 : repReg ≠ .x10)
    (hsc : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hf0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode (.SD .x16 .x5 0#12)))
    (hf1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 1))) = some (encode (.SD .x16 .x6 8#12)))
    (hf2 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 2))) = some (encode (.SD .x16 .x7 16#12)))
    (hf3 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 3))) = some (encode (.SD .x16 .x8 24#12)))
    (hf4 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 4))) = some (encode (.SD .x16 .x9 32#12)))
    (hf5 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 5))) = some (encode (.SD .x16 .x18 40#12)))
    (hf6 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 6))) = some (encode (.ADDI .x10 .x0 (BitVec.ofNat 12 stVal))))
    (hf7 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 7))) = some (encode (.ADDI .x11 repReg 0#12)))
    (hf8 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 8))) = some (encode (.ADDI .x12 .x0 0#12)))
    (hf9 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * (k + 9))) = some (encode (.JALR .x0 .x1 0#12))) :
    ∃ s',
      stepNWithObs 10 s = some (s', epilogueObs6 k) ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = BitVec.ofNat 64 stVal ∧
      s'.getReg .x11 = s.getReg repReg ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 6 =
        [s.getReg .x5, s.getReg .x6, s.getReg .x7, s.getReg .x8, s.getReg .x9, s.getReg .x18] ∧
      s'.cost = s.cost + {{ alu := 3, mem := 6, branch := 1 }} := by
  have hf0' : s.code s.pc = some (encode (.SD .x16 .x5 0#12)) := by rw [hsc, hpc]; exact hf0
  obtain ⟨s1, ho0, hp1', hcd1', hm1', hc1, hr1⟩ := mk_obs_mem hf0' trivial (step_SD s .x16 .x5 0#12 hf0' (by rw [hx16]; decide))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc]; exact pc_add4 k (by omega)
  have hx16_1 : s1.getReg .x16 = OUT_BASE := by rw [hr1, hx16]
  have hf1' : s1.code s1.pc = some (encode (.SD .x16 .x6 8#12)) := by rw [hcd1', hsc, hp1]; exact hf1
  obtain ⟨s2, ho1, hp2', hcd2', hm2', hc2, hr2⟩ := mk_obs_mem hf1' trivial (step_SD s1 .x16 .x6 8#12 hf1' (by rw [hx16_1]; decide))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1]; exact pc_add4 (k + 1) (by omega)
  have hx16_2 : s2.getReg .x16 = OUT_BASE := by rw [hr2, hx16_1]
  have hf2' : s2.code s2.pc = some (encode (.SD .x16 .x7 16#12)) := by rw [hcd2', hcd1', hsc, hp2]; exact hf2
  obtain ⟨s3, ho2, hp3', hcd3', hm3', hc3, hr3⟩ := mk_obs_mem hf2' trivial (step_SD s2 .x16 .x7 16#12 hf2' (by rw [hx16_2]; decide))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2]; exact pc_add4 (k + 2) (by omega)
  have hx16_3 : s3.getReg .x16 = OUT_BASE := by rw [hr3, hx16_2]
  have hf3' : s3.code s3.pc = some (encode (.SD .x16 .x8 24#12)) := by rw [hcd3', hcd2', hcd1', hsc, hp3]; exact hf3
  obtain ⟨s4, ho3, hp4', hcd4', hm4', hc4, hr4⟩ := mk_obs_mem hf3' trivial (step_SD s3 .x16 .x8 24#12 hf3' (by rw [hx16_3]; decide))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3]; exact pc_add4 (k + 3) (by omega)
  have hx16_4 : s4.getReg .x16 = OUT_BASE := by rw [hr4, hx16_3]
  have hf4' : s4.code s4.pc = some (encode (.SD .x16 .x9 32#12)) := by rw [hcd4', hcd3', hcd2', hcd1', hsc, hp4]; exact hf4
  obtain ⟨s5, ho4, hp5', hcd5', hm5', hc5, hr5⟩ := mk_obs_mem hf4' trivial (step_SD s4 .x16 .x9 32#12 hf4' (by rw [hx16_4]; decide))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4]; exact pc_add4 (k + 4) (by omega)
  have hx16_5 : s5.getReg .x16 = OUT_BASE := by rw [hr5, hx16_4]
  have hf5' : s5.code s5.pc = some (encode (.SD .x16 .x18 40#12)) := by rw [hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp5]; exact hf5
  obtain ⟨s6, ho5, hp6', hcd6', hm6', hc6, hr6⟩ := mk_obs_mem hf5' trivial (step_SD s5 .x16 .x18 40#12 hf5' (by rw [hx16_5]; decide))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5]; exact pc_add4 (k + 5) (by omega)
  have hf6' : s6.code s6.pc = some (encode (.ADDI .x10 .x0 (BitVec.ofNat 12 stVal))) := by rw [hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp6]; exact hf6
  obtain ⟨s7, ho6, hp7', hcd7', hm7', hc7, hr7⟩ := mk_obs_reg (by decide) hf6' trivial (step_ADDI s6 .x10 .x0 (BitVec.ofNat 12 stVal) hf6')
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6]; exact pc_add4 (k + 6) (by omega)
  have hf7' : s7.code s7.pc = some (encode (.ADDI .x11 repReg 0#12)) := by rw [hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp7]; exact hf7
  obtain ⟨s8, ho7, hp8', hcd8', hm8', hc8, hr8⟩ := mk_obs_reg (by decide) hf7' trivial (step_ADDI s7 .x11 repReg 0#12 hf7')
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 8)) := by rw [hp8', hp7]; exact pc_add4 (k + 7) (by omega)
  have hf8' : s8.code s8.pc = some (encode (.ADDI .x12 .x0 0#12)) := by rw [hcd8', hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp8]; exact hf8
  obtain ⟨s9, ho8, hp9', hcd9', hm9', hc9, hr9⟩ := mk_obs_reg (by decide) hf8' trivial (step_ADDI s8 .x12 .x0 0#12 hf8')
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 9)) := by rw [hp9', hp8]; exact pc_add4 (k + 8) (by omega)
  have hx1_9 : s9.getReg .x1 = HALT_ADDR := by
    rw [reg_ne hr9 _ (by decide), reg_ne hr8 _ (by decide), reg_ne hr7 _ (by decide), hr6, hr5, hr4, hr3, hr2, hr1, hx1]
  have hf9' : s9.code s9.pc = some (encode (.JALR .x0 .x1 0#12)) := by rw [hcd9', hcd8', hcd7', hcd6', hcd5', hcd4', hcd3', hcd2', hcd1', hsc, hp9]; exact hf9
  have h9_raw := step_JALR s9 .x0 .x1 0#12 hf9' (by rw [hx1_9]; decide)
  simp only [MachineState.setReg_x0] at h9_raw
  obtain ⟨s10, ho9, hp10', _, hm10', hc10, hr10⟩ := mk_obs_pc hf9' trivial h9_raw
  have hrun : stepNWithObs 10 s = some (s10, epilogueObs6 k) := by
    rw [stepNWithObs_rw 9 s s1 _ ho0, stepNWithObs_rw 8 s1 s2 _ ho1, stepNWithObs_rw 7 s2 s3 _ ho2,
        stepNWithObs_rw 6 s3 s4 _ ho3, stepNWithObs_rw 5 s4 s5 _ ho4, stepNWithObs_rw 4 s5 s6 _ ho5,
        stepNWithObs_rw 3 s6 s7 _ ho6, stepNWithObs_rw 2 s7 s8 _ ho7, stepNWithObs_rw 1 s8 s9 _ ho8,
        stepNWithObs_rw 0 s9 s10 _ ho9]
    simp only [stepNWithObs, Option.map_some, epilogueObs6, memEv, aluEv, brEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, hpc, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9,
      hx16, hx16_1, hx16_2, hx16_3, hx16_4, hx16_5]
  have hm10 : s10.mem =
      writeDword (writeDword (writeDword (writeDword (writeDword (writeDword s.mem
        (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (s.getReg .x5))
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (s.getReg .x6))
        (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (s.getReg .x7))
        (OUT_BASE + BitVec.ofNat 64 (8 * 3)) (s.getReg .x8))
        (OUT_BASE + BitVec.ofNat 64 (8 * 4)) (s.getReg .x9))
        (OUT_BASE + BitVec.ofNat 64 (8 * 5)) (s.getReg .x18) := by
    have ha0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
    have ha1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
    have ha2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
    have ha3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
    have ha4 : OUT_BASE + BitVec.signExtend 64 32#12 = OUT_BASE + BitVec.ofNat 64 (8 * 4) := rfl
    have ha5 : OUT_BASE + BitVec.signExtend 64 40#12 = OUT_BASE + BitVec.ofNat 64 (8 * 5) := rfl
    simp only [hm10', hm9', hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1',
        hx16_5, hx16_4, hx16_3, hx16_2, hx16_1, hx16, hr5, hr4, hr3, hr2, hr1,
        ha0, ha1, ha2, ha3, ha4, ha5]
  refine ⟨s10, hrun, by rw [hp10', hx1_9]; decide,
    by rw [hr10, reg_ne hr9 _ (by decide), reg_ne hr8 _ (by decide), reg_eq hr7, MachineState.getReg_x0, BitVec.zero_add]; exact sext12_small stVal (by omega),
    by rw [hr10, reg_ne hr9 _ (by decide), reg_eq hr8, reg_ne hr7 repReg hrep10, hr6, hr5, hr4, hr3, hr2, hr1]; exact BitVec.add_zero _,
    by rw [hr10, reg_eq hr9, MachineState.getReg_x0]; decide, ?_, ?_⟩
  · change [readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
            readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
            readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
            readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 3)),
            readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)),
            readDword s10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 5))] = _
    rw [hm10]
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [out_slot6_disjoint _ 5 0 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 4 0 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 3 0 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 2 0 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 1 0 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [out_slot6_disjoint _ 5 1 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 4 1 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 3 1 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 2 1 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [out_slot6_disjoint _ 5 2 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 4 2 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 3 2 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [out_slot6_disjoint _ 5 3 _ (by decide) (by decide) (by decide),
          out_slot6_disjoint _ 4 3 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [out_slot6_disjoint _ 5 4 _ (by decide) (by decide) (by decide),
          readDword_writeDword_same]
    · rw [readDword_writeDword_same]
  · rw [hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2, hc1,
        CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc,
        CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl

/-- Public-input / secret-state bundle for `bid(user, amount)` (`cmd = 0, closed = 0, user < 4`). -/
def bidInit (user : Fin 4) (sec : BidMap4 × Word) : MachineState :=
  initMachineState candidateWords [sec.1.b0, sec.1.b1, sec.1.b2, sec.1.b3, 0#64, 0#64]
    0#64 (BitVec.ofNat 64 user.val) sec.2 0#64

/-- Constant `ObsEvent` trace of `bid()` — 100% independent of ALL 4 secret bids AND secret `amount`! -/
def bidConstTrace : List ObsEvent :=
  prologueObs6 ++ [brEv 6, brEv 7, aluEv 8, brEv 9] ++
  bidSlotObs {i_bid_slots[0]} ++ bidSlotObs {i_bid_slots[1]} ++
  bidSlotObs {i_bid_slots[2]} ++ bidSlotObs {i_bid_slots[3]} ++
  epilogueObs6 {i_bid_ep}

/-- Exact constant-time `stepNWithObs` execution of `bid(user, amount)` over the full 4-slot map:
    halts in 48 steps with secret-independent `bidConstTrace`, updates ONLY `bids[user] := amount`,
    and stays strictly within `candidateCostBound`. -/
theorem bid_stepNWithObs_exact (user : Fin 4) (sec : BidMap4 × Word) :
    ∃ s',
      stepNWithObs 48 (bidInit user sec) = some (s', bidConstTrace) ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 6 =
        [ if BitVec.ofNat 64 user.val = 0#64 then sec.2 else sec.1.b0
        , if BitVec.ofNat 64 user.val = 1#64 then sec.2 else sec.1.b1
        , if BitVec.ofNat 64 user.val = 2#64 then sec.2 else sec.1.b2
        , if BitVec.ofNat 64 user.val = 3#64 then sec.2 else sec.1.b3
        , 0#64, 0#64 ] ∧
      s'.cost = {{ alu := 32, mem := 12, branch := 4, mulDiv := 0 }} := by
  obtain ⟨s6, hr6, hp6, hcd6, hco6, hx1, hx5, hx6, hx7, hx8, hx9, hx18, hx12, hx13, hx14, hx16⟩ :=
    obs_prologue6 sec.1 0#64 0#64 0#64 (BitVec.ofNat 64 user.val) sec.2 0#64
  have hf6 : s6.code s6.pc = some (encode (.BNE .x12 .x0 {((i_close - 6) * 4) & 0x1FFF}#13)) := by rw [hcd6, hp6]; exact hc_6
  obtain ⟨s7, ho6, hp7', hcd7', _, hc7, hr7⟩ := mk_obs_pc hf6 rfl (step_BNE s6 .x12 .x0 {((i_close - 6) * 4) & 0x1FFF}#13 hf6 (by decide) (fun _ => by rw [hp6]; decide))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp7', hx12, MachineState.getReg_x0, hp6]; decide
  have hf7 : s7.code s7.pc = some (encode (.BNE .x9 .x0 {((i_rej - 7) * 4) & 0x1FFF}#13)) := by rw [hcd7', hcd6, hp7]; exact hc_7
  obtain ⟨s8, ho7, hp8', hcd8', _, hc8, hr8⟩ := mk_obs_pc hf7 rfl (step_BNE s7 .x9 .x0 {((i_rej - 7) * 4) & 0x1FFF}#13 hf7 (by decide) (fun _ => by rw [hp7]; decide))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp8', hr7, hx9, MachineState.getReg_x0, hp7]; decide
  have hf8 : s8.code s8.pc = some (encode (.ADDI .x28 .x0 4#12)) := by rw [hcd8', hcd7', hcd6, hp8]; exact hc_8
  obtain ⟨s9, ho8, hp9', hcd9', _, hc9, hr9⟩ := mk_obs_reg (by decide) hf8 trivial (step_ADDI s8 .x28 .x0 4#12 hf8)
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by rw [hp9', hp8]; decide
  have hult4 : BitVec.ult (BitVec.ofNat 64 user.val) 4#64 = true := by
    have hu : user.val < 4 := user.isLt
    have h4 : (4#64 : Word).toNat = 4 := rfl
    unfold BitVec.ult
    rw [BitVec.toNat_ofNat, h4, Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true hu
  have hf9 : s9.code s9.pc = some (encode (.BGEU .x13 .x28 {((i_rej - 9) * 4) & 0x1FFF}#13)) := by rw [hcd9', hcd8', hcd7', hcd6, hp9]; exact hc_9
  obtain ⟨s10, ho9, hp10', hcd10', _, hc10, hr10⟩ := mk_obs_pc hf9 rfl (step_BGEU s9 .x13 .x28 {((i_rej - 9) * 4) & 0x1FFF}#13 hf9 (by decide) (fun _ => by rw [hp9]; decide))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_bid_slots[0]}) := by
    have hx13_9 : s9.getReg .x13 = BitVec.ofNat 64 user.val := by rw [reg_ne hr9 _ (by decide), hr8, hr7, hx13]
    have hx28_9 : s9.getReg .x28 = 4#64 := by rw [reg_eq hr9, MachineState.getReg_x0]; decide
    rw [hp10', hx13_9, hx28_9, hult4, hp9]; decide
  have hcd10 : s10.code = loadWords CODE_BASE candidateWords := by rw [hcd10', hcd9', hcd8', hcd7', hcd6]
  have hmid : stepNWithObs 4 s6 = some (s10, [brEv 6, brEv 7, aluEv 8, brEv 9]) := by
    rw [stepNWithObs_rw 3 s6 s7 _ ho6, stepNWithObs_rw 2 s7 s8 _ ho7,
        stepNWithObs_rw 1 s8 s9 _ ho8, stepNWithObs_rw 0 s9 s10 _ ho9]
    simp only [stepNWithObs, Option.map_some, brEv, aluEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, hp6, hp7, hp8, hp9]
  obtain ⟨b0s, hb0r, hb0p, hb0c, hb0co, hb0v, hb0pr⟩ :=
    obs_bid_slot s10 {i_bid_slots[0]} 0 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcd10 hp10 hc_{i_bid_slots[0]} hc_{i_bid_slots[0]+1} hc_{i_bid_slots[0]+2} hc_{i_bid_slots[0]+3} hc_{i_bid_slots[0]+4} hc_{i_bid_slots[0]+5} hc_{i_bid_slots[0]+6}
  obtain ⟨b1s, hb1r, hb1p, hb1c, hb1co, hb1v, hb1pr⟩ :=
    obs_bid_slot b0s {i_bid_slots[1]} 1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb0c hb0p hc_{i_bid_slots[1]} hc_{i_bid_slots[1]+1} hc_{i_bid_slots[1]+2} hc_{i_bid_slots[1]+3} hc_{i_bid_slots[1]+4} hc_{i_bid_slots[1]+5} hc_{i_bid_slots[1]+6}
  obtain ⟨b2s, hb2r, hb2p, hb2c, hb2co, hb2v, hb2pr⟩ :=
    obs_bid_slot b1s {i_bid_slots[2]} 2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb1c hb1p hc_{i_bid_slots[2]} hc_{i_bid_slots[2]+1} hc_{i_bid_slots[2]+2} hc_{i_bid_slots[2]+3} hc_{i_bid_slots[2]+4} hc_{i_bid_slots[2]+5} hc_{i_bid_slots[2]+6}
  obtain ⟨b3s, hb3r, hb3p, hb3c, hb3co, hb3v, hb3pr⟩ :=
    obs_bid_slot b2s {i_bid_slots[3]} 3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hb2c hb2p hc_{i_bid_slots[3]} hc_{i_bid_slots[3]+1} hc_{i_bid_slots[3]+2} hc_{i_bid_slots[3]+3} hc_{i_bid_slots[3]+4} hc_{i_bid_slots[3]+5} hc_{i_bid_slots[3]+6}
  have hb3_x1 : b3s.getReg .x1 = HALT_ADDR := by
    rw [hb3pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hb2pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hb1pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hb0pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hr10, reg_ne hr9 _ (by decide), hr8, hr7, hx1]
  have hb3_x16 : b3s.getReg .x16 = OUT_BASE := by
    rw [hb3pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hb2pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hb1pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hb0pr _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hr10, reg_ne hr9 _ (by decide), hr8, hr7, hx16]
  obtain ⟨sf, hfr, hfp, hx10f, hx11f, hx12f, houtf, hcostf⟩ :=
    obs_epilogue6 b3s {i_bid_ep} 0 .x0 (by decide) (by decide) (by decide) hb3c hb3p hb3_x1 hb3_x16
      hc_{i_bid_ep} hc_{i_bid_ep+1} hc_{i_bid_ep+2} hc_{i_bid_ep+3} hc_{i_bid_ep+4}
      hc_{i_bid_ep+5} hc_{i_bid_ep+6} hc_{i_bid_ep+7} hc_{i_bid_ep+8} hc_{i_bid_ep+9}
  have htot := stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans hr6 hmid) hb0r) hb1r) hb2r) hb3r) hfr
  refine ⟨sf, ?_, hfp, hx10f, by simpa using hx11f, hx12f, ?_, ?_⟩
  · simpa [bidInit, bidConstTrace, List.append_assoc] using htot
  · rw [houtf,
        hb3pr .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb2pr .x5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb1pr .x5 (by decide) (by decide) (by decide) (by decide) (by decide), hb0v,
        hb3pr .x6 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb2pr .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hb1v,
        hb3pr .x7 (by decide) (by decide) (by decide) (by decide) (by decide), hb2v, hb3v,
        hb3pr .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb2pr .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb1pr .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb0pr .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb3pr .x18 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb2pr .x18 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb1pr .x18 (by decide) (by decide) (by decide) (by decide) (by decide),
        hb0pr .x18 (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp only [
      hb2pr .x13 (by decide) (by decide) (by decide) (by decide) (by decide),
      hb2pr .x14 (by decide) (by decide) (by decide) (by decide) (by decide),
      hb2pr .x8  (by decide) (by decide) (by decide) (by decide) (by decide),
      hb1pr .x13 (by decide) (by decide) (by decide) (by decide) (by decide),
      hb1pr .x14 (by decide) (by decide) (by decide) (by decide) (by decide),
      hb1pr .x7  (by decide) (by decide) (by decide) (by decide) (by decide),
      hb1pr .x8  (by decide) (by decide) (by decide) (by decide) (by decide),
      hb0pr .x13 (by decide) (by decide) (by decide) (by decide) (by decide),
      hb0pr .x14 (by decide) (by decide) (by decide) (by decide) (by decide),
      hb0pr .x6  (by decide) (by decide) (by decide) (by decide) (by decide),
      hb0pr .x7  (by decide) (by decide) (by decide) (by decide) (by decide),
      hb0pr .x8  (by decide) (by decide) (by decide) (by decide) (by decide),
      hr10, reg_ne hr9 .x5 (by decide), reg_ne hr9 .x6 (by decide), reg_ne hr9 .x7 (by decide),
      reg_ne hr9 .x8 (by decide), reg_ne hr9 .x9 (by decide), reg_ne hr9 .x18 (by decide),
      reg_ne hr9 .x13 (by decide), reg_ne hr9 .x14 (by decide),
      hr8, hr7, hx5, hx6, hx7, hx8, hx9, hx18, hx13, hx14]
  · rw [hcostf, hb3co, hb2co, hb1co, hb0co, hc10, hc9, hc8, hc7, hco6]; rfl

/-- Public-input / secret-4-slot-bid state for `close()` (`cmd = 1, closed = 0`). -/
def closeInit (b : BidMap4) : MachineState :=
  initMachineState candidateWords [b.b0, b.b1, b.b2, b.b3, 0#64, 0#64] 1#64 0#64 0#64 0#64

/-- Constant `ObsEvent` trace of `close()` — 100% independent of ALL 4 secret bids `(b0, b1, b2, b3)`! -/
def closeConstTrace : List ObsEvent :=
  prologueObs6 ++
  [brEv 6, aluEv {i_close}, brEv {i_close+1}, brEv {i_close+2}, aluEv {i_close+3}, aluEv {i_close+4}] ++
  argmaxStepObs {i_arg_steps[0]} ++ argmaxStepObs {i_arg_steps[1]} ++ argmaxStepObs {i_arg_steps[2]} ++
  [aluEv {i_close_set}] ++ epilogueObs6 {i_close_ep}

/-- Exact constant-time `stepNWithObs` execution of branchless 4-slot `close()`:
    halts in 53 steps with secret-independent `closeConstTrace`, `reply = closeDeclassify4 b`,
    exact 6-word post-state `[b0, b1, b2, b3, 1, winner]`, and `cost ≤ candidateCostBound`. -/
theorem close_stepNWithObs_exact (b : BidMap4) :
    ∃ s',
      stepNWithObs 53 (closeInit b) = some (s', closeConstTrace) ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = closeDeclassify4 b ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 6 = [b.b0, b.b1, b.b2, b.b3, 1#64, closeDeclassify4 b] ∧
      s'.cost = {{ alu := 37, mem := 12, branch := 4, mulDiv := 0 }} := by
  obtain ⟨s6, hr6, hp6, hcd6, hco6, hx1, hx5, hx6, hx7, hx8, hx9, _, hx12, _, _, hx16⟩ :=
    obs_prologue6 b 0#64 0#64 1#64 0#64 0#64 0#64
  have hf6 : s6.code s6.pc = some (encode (.BNE .x12 .x0 {((i_close - 6) * 4) & 0x1FFF}#13)) := by rw [hcd6, hp6]; exact hc_6
  obtain ⟨s7, ho6, hp7', hcd7', _, hc7, hr7⟩ := mk_obs_pc hf6 rfl (step_BNE s6 .x12 .x0 {((i_close - 6) * 4) & 0x1FFF}#13 hf6 (by decide) (fun _ => by rw [hp6]; decide))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close}) := by rw [hp7', hx12, MachineState.getReg_x0, hp6]; decide
  have hf7 : s7.code s7.pc = some (encode (.ADDI .x28 .x0 1#12)) := by rw [hcd7', hcd6, hp7]; exact hc_{i_close}
  obtain ⟨s8, ho7, hp8', hcd8', _, hc8, hr8⟩ := mk_obs_reg (by decide) hf7 trivial (step_ADDI s7 .x28 .x0 1#12 hf7)
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close + 1}) := by rw [hp8', hp7]; decide
  have hf8 : s8.code s8.pc = some (encode (.BNE .x12 .x28 {((i_rec - (i_close + 1)) * 4) & 0x1FFF}#13)) := by rw [hcd8', hcd7', hcd6, hp8]; exact hc_{i_close + 1}
  obtain ⟨s9, ho8, hp9', hcd9', _, hc9, hr9⟩ := mk_obs_pc hf8 rfl (step_BNE s8 .x12 .x28 {((i_rec - (i_close + 1)) * 4) & 0x1FFF}#13 hf8 (by decide) (fun _ => by rw [hp8]; decide))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close + 2}) := by
    have hx12_8 : s8.getReg .x12 = 1#64 := by rw [reg_ne hr8 _ (by decide), hr7, hx12]
    have hx28_8 : s8.getReg .x28 = 1#64 := by rw [reg_eq hr8, MachineState.getReg_x0]; decide
    rw [hp9', hx12_8, hx28_8, hp8]; decide
  have hf9 : s9.code s9.pc = some (encode (.BNE .x9 .x0 {((i_rej - (i_close + 2)) * 4) & 0x1FFF}#13)) := by rw [hcd9', hcd8', hcd7', hcd6, hp9]; exact hc_{i_close + 2}
  obtain ⟨s10, ho9, hp10', hcd10', _, hc10, hr10⟩ := mk_obs_pc hf9 rfl (step_BNE s9 .x9 .x0 {((i_rej - (i_close + 2)) * 4) & 0x1FFF}#13 hf9 (by decide) (fun _ => by rw [hp9]; decide))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close + 3}) := by
    rw [hp10', hr9, reg_ne hr8 _ (by decide), hr7, hx9, MachineState.getReg_x0, hp9]; decide
  have hf10 : s10.code s10.pc = some (encode (.ADDI .x28 .x5 0#12)) := by rw [hcd10', hcd9', hcd8', hcd7', hcd6, hp10]; exact hc_{i_close + 3}
  obtain ⟨s11, ho10, hp11', hcd11', _, hc11, hr11⟩ := mk_obs_reg (by decide) hf10 trivial (step_ADDI s10 .x28 .x5 0#12 hf10)
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close + 4}) := by rw [hp11', hp10]; decide
  have hf11 : s11.code s11.pc = some (encode (.ADDI .x18 .x0 0#12)) := by rw [hcd11', hcd10', hcd9', hcd8', hcd7', hcd6, hp11]; exact hc_{i_close + 4}
  obtain ⟨s12, ho11, hp12', hcd12', _, hc12, hr12⟩ := mk_obs_reg (by decide) hf11 trivial (step_ADDI s11 .x18 .x0 0#12 hf11)
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_arg_steps[0]}) := by rw [hp12', hp11]; decide
  have hcd12 : s12.code = loadWords CODE_BASE candidateWords := by rw [hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6]
  have hmid : stepNWithObs 6 s6 = some (s12, [brEv 6, aluEv {i_close}, brEv {i_close+1}, brEv {i_close+2}, aluEv {i_close+3}, aluEv {i_close+4}]) := by
    rw [stepNWithObs_rw 5 s6 s7 _ ho6, stepNWithObs_rw 4 s7 s8 _ ho7, stepNWithObs_rw 3 s8 s9 _ ho8,
        stepNWithObs_rw 2 s9 s10 _ ho9, stepNWithObs_rw 1 s10 s11 _ ho10, stepNWithObs_rw 0 s11 s12 _ ho11]
    simp only [stepNWithObs, Option.map_some, brEv, aluEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, hp6, hp7, hp8, hp9, hp10, hp11]
  obtain ⟨a1, ha1r, ha1p, ha1c, ha1co, ha1v, ha1k, ha1pr⟩ :=
    obs_argmax_step s12 {i_arg_steps[0]} 1 .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hcd12 hp12 hc_{i_arg_steps[0]} hc_{i_arg_steps[0]+1} hc_{i_arg_steps[0]+2} hc_{i_arg_steps[0]+3} hc_{i_arg_steps[0]+4}
      hc_{i_arg_steps[0]+5} hc_{i_arg_steps[0]+6} hc_{i_arg_steps[0]+7} hc_{i_arg_steps[0]+8} hc_{i_arg_steps[0]+9}
  obtain ⟨a2, ha2r, ha2p, ha2c, ha2co, ha2v, ha2k, ha2pr⟩ :=
    obs_argmax_step a1 {i_arg_steps[1]} 2 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha1c ha1p hc_{i_arg_steps[1]} hc_{i_arg_steps[1]+1} hc_{i_arg_steps[1]+2} hc_{i_arg_steps[1]+3} hc_{i_arg_steps[1]+4}
      hc_{i_arg_steps[1]+5} hc_{i_arg_steps[1]+6} hc_{i_arg_steps[1]+7} hc_{i_arg_steps[1]+8} hc_{i_arg_steps[1]+9}
  obtain ⟨a3, ha3r, ha3p, ha3c, ha3co, _, ha3k, ha3pr⟩ :=
    obs_argmax_step a2 {i_arg_steps[2]} 3 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ha2c ha2p hc_{i_arg_steps[2]} hc_{i_arg_steps[2]+1} hc_{i_arg_steps[2]+2} hc_{i_arg_steps[2]+3} hc_{i_arg_steps[2]+4}
      hc_{i_arg_steps[2]+5} hc_{i_arg_steps[2]+6} hc_{i_arg_steps[2]+7} hc_{i_arg_steps[2]+8} hc_{i_arg_steps[2]+9}
  have hf_set : a3.code a3.pc = some (encode (.ADDI .x9 .x0 1#12)) := by rw [ha3c, ha3p]; exact hc_{i_close_set}
  obtain ⟨s_cl, ho_cl, hp_cl', hcd_cl', _, hc_cl, hr_cl⟩ := mk_obs_reg (by decide) hf_set trivial (step_ADDI a3 .x9 .x0 1#12 hf_set)
  have hp_cl : s_cl.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close_ep}) := by rw [hp_cl', ha3p]; decide
  have hcl_run : stepNWithObs 1 a3 = some (s_cl, [aluEv {i_close_set}]) := by
    rw [stepNWithObs_rw 0 a3 s_cl _ ho_cl]
    simp only [stepNWithObs, Option.map_some, aluEv, instrMemAddr, instrReadFootprint,
      instrWriteFootprint, instrVarLatencyObs, instrCost, ha3p]
  have hscl_x1 : s_cl.getReg .x1 = HALT_ADDR := by
    rw [reg_ne hr_cl _ (by decide),
        ha3pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha2pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha1pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hr10, hr9, reg_ne hr8 _ (by decide), hr7, hx1]
  have hscl_x16 : s_cl.getReg .x16 = OUT_BASE := by
    rw [reg_ne hr_cl _ (by decide),
        ha3pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha2pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha1pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hr10, hr9, reg_ne hr8 _ (by decide), hr7, hx16]
  obtain ⟨sf, hfr, hfp, hx10f, hx11f, hx12f, houtf, hcostf⟩ :=
    obs_epilogue6 s_cl {i_close_ep} 0 .x18 (by decide) (by decide) (by decide) (by rw [hcd_cl', ha3c]) hp_cl hscl_x1 hscl_x16
      hc_{i_close_ep} hc_{i_close_ep+1} hc_{i_close_ep+2} hc_{i_close_ep+3} hc_{i_close_ep+4}
      hc_{i_close_ep+5} hc_{i_close_ep+6} hc_{i_close_ep+7} hc_{i_close_ep+8} hc_{i_close_ep+9}
  have hs12_x28 : s12.getReg .x28 = b.b0 := by
    rw [reg_ne hr12 _ (by decide), reg_eq hr11, hr10, hr9, reg_ne hr8 _ (by decide), hr7, hx5]; exact BitVec.add_zero _
  have hs12_x18 : s12.getReg .x18 = 0#64 := by rw [reg_eq hr12, MachineState.getReg_x0]; decide
  have hs12_x6 : s12.getReg .x6 = b.b1 := by
    rw [reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hr10, hr9, reg_ne hr8 _ (by decide), hr7, hx6]
  have ha1_x7 : a1.getReg .x7 = b.b2 := by
    rw [ha1pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hr10, hr9, reg_ne hr8 _ (by decide), hr7, hx7]
  have ha2_x8 : a2.getReg .x8 = b.b3 := by
    rw [ha2pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha1pr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hr10, hr9, reg_ne hr8 _ (by decide), hr7, hx8]
  have hwin : s_cl.getReg .x18 = closeDeclassify4 b := by
    rw [reg_ne hr_cl _ (by decide), ha3k, ha2v, ha2k, ha1v, ha1k, hs12_x28, hs12_x18, hs12_x6, ha1_x7, ha2_x8]
    unfold closeDeclassify4
    cases BitVec.ult b.b0 b.b1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      (first | (cases BitVec.ult b.b1 b.b2 <;> simp) | (cases BitVec.ult b.b0 b.b2 <;> simp))
  have htot := stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans (stepNWithObs_trans hr6 hmid) ha1r) ha2r) ha3r) hcl_run) hfr
  refine ⟨sf, ?_, hfp, hx10f, by rw [hx11f, hwin], hx12f, ?_, ?_⟩
  · simpa [closeInit, closeConstTrace, List.append_assoc] using htot
  · rw [houtf, hwin, reg_eq hr_cl]
    simp only [
      reg_ne hr_cl .x5 (by decide), reg_ne hr_cl .x6 (by decide), reg_ne hr_cl .x7 (by decide), reg_ne hr_cl .x8 (by decide),
      ha3pr .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha3pr .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha3pr .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha3pr .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha2pr .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha2pr .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha2pr .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha2pr .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1pr .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1pr .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1pr .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ha1pr .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      reg_ne hr12 .x5 (by decide), reg_ne hr12 .x6 (by decide), reg_ne hr12 .x7 (by decide), reg_ne hr12 .x8 (by decide),
      reg_ne hr11 .x5 (by decide), reg_ne hr11 .x6 (by decide), reg_ne hr11 .x7 (by decide), reg_ne hr11 .x8 (by decide),
      hr10, hr9,
      reg_ne hr8 .x5 (by decide), reg_ne hr8 .x6 (by decide), reg_ne hr8 .x7 (by decide), reg_ne hr8 .x8 (by decide),
      hr7, hx5, hx6, hx7, hx8, MachineState.getReg_x0]; rfl
  · rw [hcostf, hc_cl, ha3co, ha2co, ha1co, hc12, hc11, hc10, hc9, hc8, hc7, hco6]; rfl

private theorem stepNWithObs_det_halt {{s : MachineState}} {{n1 n2 : Nat}}
    {{s1 s2 : MachineState}} {{tr1 tr2 : List ObsEvent}}
    (h1 : stepNWithObs n1 s = some (s1, tr1))
    (h2 : stepNWithObs n2 s = some (s2, tr2))
    (hh1 : s1.pc = HALT_ADDR) (hh2 : s2.pc = HALT_ADDR)
    (hno : ∀ s', s'.code = loadWords CODE_BASE candidateWords → s'.pc = HALT_ADDR → stepWithObs s' = none)
    (hc : s.code = loadWords CODE_BASE candidateWords) :
    n1 = n2 ∧ s1 = s2 ∧ tr1 = tr2 := by
  induction n1 generalizing n2 s tr1 tr2 with
  | zero =>
    simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases n2 with
    | zero =>
      simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h2
      exact ⟨rfl, h2.1, h2.2⟩
    | succ m =>
      unfold stepNWithObs at h2
      rw [hno s hc hh1] at h2; cases h2
  | succ k ih =>
    cases n2 with
    | zero =>
      simp only [stepNWithObs, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      unfold stepNWithObs at h1
      rw [hno s hc hh2] at h1; cases h1
    | succ m =>
      unfold stepNWithObs at h1 h2
      cases hs : stepWithObs s with
      | none => simp [hs] at h1
      | some p =>
        rcases p with ⟨sm, ev⟩
        simp only [hs] at h1 h2
        cases h1' : stepNWithObs k sm with
        | none => simp [h1'] at h1
        | some r1 =>
          cases h2' : stepNWithObs m sm with
          | none => simp [h2'] at h2
          | some r2 =>
            simp only [h1', Option.some.injEq, Prod.mk.injEq] at h1
            simp only [h2', Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h1
            obtain ⟨rfl, rfl⟩ := h2
            have hstep : step s = some sm := by
              have h := stepWithObs_fst_eq_step s; rw [hs] at h; exact h.symm
            have hcm : sm.code = loadWords CODE_BASE candidateWords := (step_code hstep).trans hc
            obtain ⟨heqN, heqS, heqT⟩ := ih h1' h2' hcm
            exact ⟨congrArg Nat.succ heqN, heqS, congrArg (ev :: ·) heqT⟩

private theorem halt_no_step (s : MachineState)
    (hc : s.code = loadWords CODE_BASE candidateWords) (hp : s.pc = HALT_ADDR) :
    stepWithObs s = none := by
  have hnone : s.code s.pc = none := by
    rw [hc, hp]; unfold loadWords
    have hoff : (HALT_ADDR - CODE_BASE).toNat / 4 ≥ candidateWords.length := by decide
    simp only [List.getElem?_eq_none hoff, ite_self]
  unfold stepWithObs step; rw [hnone]

/-- **Core #6 + Core #3 Constant-Time Non-Interference theorem for `SealedAuction.bid()`:**
    for ANY public `user : Fin 4` and ANY two secret 4-slot bid maps + secret amounts,
    both executions terminate in 48 steps, produce identical public outputs `(0, 0)`,
    identical `ObsEvent` traces (`bidConstTrace`), and identical `CostVec`! -/
theorem candidate_v3_sealed_auction_bid_ni (user : Fin 4) :
    DeclassifyingNI
      (fun (_ _ : BidMap4 × Word) => True)
      (fun (_ : BidMap4 × Word) => ())
      (Rv64RunOutcome (bidInit user) HALT_ADDR (fun s => (s.getReg .x10, s.getReg .x11))) := by
  constructor
  · intro x1 x2 _ _
    constructor
    · intro _; obtain ⟨s2, hr2, hh2, _, _, _, _, _⟩ := bid_stepNWithObs_exact user x2
      exact ⟨⟨(s2.getReg .x10, s2.getReg .x11), bidConstTrace, s2.cost⟩, 48, s2, hr2, hh2, rfl, rfl⟩
    · intro _; obtain ⟨s1, hr1, hh1, _, _, _, _, _⟩ := bid_stepNWithObs_exact user x1
      exact ⟨⟨(s1.getReg .x10, s1.getReg .x11), bidConstTrace, s1.cost⟩, 48, s1, hr1, hh1, rfl, rfl⟩
  · intro x1 x2 out1 out2 _ _ ⟨n1, s1, hr1, hh1, hp1, hc1⟩ ⟨n2, s2, hr2, hh2, hp2, hc2⟩
    obtain ⟨s1', hr1', hh1', hx10_1, hx11_1, _, _, hcost1⟩ := bid_stepNWithObs_exact user x1
    obtain ⟨s2', hr2', hh2', hx10_2, hx11_2, _, _, hcost2⟩ := bid_stepNWithObs_exact user x2
    obtain ⟨_, hs1Eq, ht1Eq⟩ := stepNWithObs_det_halt hr1 hr1' hh1 hh1' halt_no_step rfl
    obtain ⟨_, hs2Eq, ht2Eq⟩ := stepNWithObs_det_halt hr2 hr2' hh2 hh2' halt_no_step rfl
    subst hs1Eq; subst hs2Eq
    refine ⟨?_, ht1Eq.trans ht2Eq.symm, by rw [hc1, hc2, hcost1, hcost2]⟩
    rw [hp1, hp2]; dsimp only; rw [hx10_1, hx10_2, hx11_1, hx11_2]

/-- **Core #6 + Core #3 `DeclassifyingNI` theorem for `SealedAuction.close()` (full 4-slot map):**
    for ANY two 4-slot secret bid maps `b1, b2` agreeing on `V3Semantics.v3ArgExtremum true`,
    both executions terminate in 53 steps, produce identical public outputs (`reply = winner`),
    identical `ObsEvent` traces (`closeConstTrace`), and identical `CostVec`! -/
theorem candidate_v3_sealed_auction_declassifying_ni :
    DeclassifyingNI
      (fun (_ _ : BidMap4) => True)
      closeDeclassify4
      (Rv64RunOutcome closeInit HALT_ADDR (fun s => (s.getReg .x10, s.getReg .x11))) := by
  constructor
  · intro b1 b2 _ _
    constructor
    · intro _; obtain ⟨s2, hr2, hh2, _, _, _, _, _⟩ := close_stepNWithObs_exact b2
      exact ⟨⟨(s2.getReg .x10, s2.getReg .x11), closeConstTrace, s2.cost⟩, 53, s2, hr2, hh2, rfl, rfl⟩
    · intro _; obtain ⟨s1, hr1, hh1, _, _, _, _, _⟩ := close_stepNWithObs_exact b1
      exact ⟨⟨(s1.getReg .x10, s1.getReg .x11), closeConstTrace, s1.cost⟩, 53, s1, hr1, hh1, rfl, rfl⟩
  · intro b1 b2 out1 out2 _ hdecl ⟨n1, s1, hr1, hh1, hp1, hc1⟩ ⟨n2, s2, hr2, hh2, hp2, hc2⟩
    obtain ⟨s1', hr1', hh1', hx10_1, hx11_1, _, _, hcost1⟩ := close_stepNWithObs_exact b1
    obtain ⟨s2', hr2', hh2', hx10_2, hx11_2, _, _, hcost2⟩ := close_stepNWithObs_exact b2
    obtain ⟨_, hs1Eq, ht1Eq⟩ := stepNWithObs_det_halt hr1 hr1' hh1 hh1' halt_no_step rfl
    obtain ⟨_, hs2Eq, ht2Eq⟩ := stepNWithObs_det_halt hr2 hr2' hh2 hh2' halt_no_step rfl
    subst hs1Eq; subst hs2Eq
    refine ⟨?_, ht1Eq.trans ht2Eq.symm, by rw [hc1, hc2, hcost1, hcost2]⟩
    rw [hp1, hp2]; dsimp only; rw [hx10_1, hx10_2, hx11_1, hx11_2, hdecl]

/-- **Real RV64IM `stepN` proof for `recover()` (`cmd = 2`) 1-step self-stabilization:**
    from ANY corrupted `(b0, b1, b2, b3, closed, winner)` state, executing `cmd = 2` halts at
    `HALT_ADDR` within `candidateCostBound` and restores `(!closed' → winner' = 0)` in 1 step! -/
theorem candidate_v3_sealed_auction_recover_exec (b : BidMap4) (closed winner : Word) :
    ∃ s' tr,
      stepNWithObs 24 (initMachineState candidateWords [b.b0, b.b1, b.b2, b.b3, closed, winner] 2#64 0#64 0#64 0#64) =
        some (s', tr) ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.cost.le (candidateCostBound.eval 6) ∧
      let post := readOutWordsAt OUT_BASE s'.mem 6
      (post.getD 4 0#64 = 0#64 ∨ post.getD 4 0#64 = 1#64) ∧
      (post.getD 4 0#64 = 0#64 → post.getD 5 0#64 = 0#64) := by
  obtain ⟨s6, hr6, hp6, hcd6, hco6, hx1, hx5, hx6, hx7, hx8, hx9, hx18, hx12, _, _, hx16⟩ :=
    obs_prologue6 b closed winner 2#64 0#64 0#64 0#64
  have hf6 : s6.code s6.pc = some (encode (.BNE .x12 .x0 {((i_close - 6) * 4) & 0x1FFF}#13)) := by rw [hcd6, hp6]; exact hc_6
  obtain ⟨s7, ho6, hp7', hcd7', _, hc7, hr7⟩ := mk_obs_pc hf6 rfl (step_BNE s6 .x12 .x0 {((i_close - 6) * 4) & 0x1FFF}#13 hf6 (by decide) (fun _ => by rw [hp6]; decide))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close}) := by rw [hp7', hx12, MachineState.getReg_x0, hp6]; decide
  have hf7 : s7.code s7.pc = some (encode (.ADDI .x28 .x0 1#12)) := by rw [hcd7', hcd6, hp7]; exact hc_{i_close}
  obtain ⟨s8, ho7, hp8', hcd8', _, hc8, hr8⟩ := mk_obs_reg (by decide) hf7 trivial (step_ADDI s7 .x28 .x0 1#12 hf7)
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_close + 1}) := by rw [hp8', hp7]; decide
  have hf8 : s8.code s8.pc = some (encode (.BNE .x12 .x28 {((i_rec - (i_close + 1)) * 4) & 0x1FFF}#13)) := by rw [hcd8', hcd7', hcd6, hp8]; exact hc_{i_close + 1}
  obtain ⟨s9, ho8, hp9', hcd9', _, hc9, hr9⟩ := mk_obs_pc hf8 rfl (step_BNE s8 .x12 .x28 {((i_rec - (i_close + 1)) * 4) & 0x1FFF}#13 hf8 (by decide) (fun _ => by rw [hp8]; decide))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rec}) := by
    have hx12_8 : s8.getReg .x12 = 2#64 := by rw [reg_ne hr8 _ (by decide), hr7, hx12]
    have hx28_8 : s8.getReg .x28 = 1#64 := by rw [reg_eq hr8, MachineState.getReg_x0]; decide
    rw [hp9', hx12_8, hx28_8, hp8]; decide
  have hf9 : s9.code s9.pc = some (encode (.ADDI .x28 .x0 2#12)) := by rw [hcd9', hcd8', hcd7', hcd6, hp9]; exact hc_{i_rec}
  obtain ⟨s10, ho9, hp10', hcd10', _, hc10, hr10⟩ := mk_obs_reg (by decide) hf9 trivial (step_ADDI s9 .x28 .x0 2#12 hf9)
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rec + 1}) := by rw [hp10', hp9]; decide
  have hf10 : s10.code s10.pc = some (encode (.BNE .x12 .x28 {((i_rej - (i_rec + 1)) * 4) & 0x1FFF}#13)) := by rw [hcd10', hcd9', hcd8', hcd7', hcd6, hp10]; exact hc_{i_rec + 1}
  obtain ⟨s11, ho10, hp11', hcd11', _, hc11, hr11⟩ := mk_obs_pc hf10 rfl (step_BNE s10 .x12 .x28 {((i_rej - (i_rec + 1)) * 4) & 0x1FFF}#13 hf10 (by decide) (fun _ => by rw [hp10]; decide))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rec + 2}) := by
    have hx12_10 : s10.getReg .x12 = 2#64 := by rw [reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hx12]
    have hx28_10 : s10.getReg .x28 = 2#64 := by rw [reg_eq hr10, MachineState.getReg_x0]; decide
    rw [hp11', hx12_10, hx28_10, hp10]; decide
  have hf11 : s11.code s11.pc = some (encode (.SLTU .x9 .x0 .x9)) := by rw [hcd11', hcd10', hcd9', hcd8', hcd7', hcd6, hp11]; exact hc_{i_rec + 2}
  obtain ⟨s12, ho11, hp12', hcd12', _, hc12, hr12⟩ := mk_obs_reg (by decide) hf11 trivial (step_SLTU s11 .x9 .x0 .x9 hf11)
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rec + 3}) := by rw [hp12', hp11]; decide
  have hf12 : s12.code s12.pc = some (encode (.SUB .x28 .x0 .x9)) := by rw [hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6, hp12]; exact hc_{i_rec + 3}
  obtain ⟨s13, ho12, hp13', hcd13', _, hc13, hr13⟩ := mk_obs_reg (by decide) hf12 trivial (step_SUB s12 .x28 .x0 .x9 hf12)
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rec + 4}) := by rw [hp13', hp12]; decide
  have hf13 : s13.code s13.pc = some (encode (.AND .x18 .x18 .x28)) := by rw [hcd13', hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6, hp13]; exact hc_{i_rec + 4}
  obtain ⟨s14, ho13, hp14', hcd14', _, hc14, hr14⟩ := mk_obs_reg (by decide) hf13 trivial (step_AND s13 .x18 .x18 .x28 hf13)
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rec_ep}) := by rw [hp14', hp13]; decide
  have hmid : ∃ trm, stepNWithObs 8 s6 = some (s14, trm) := by
    rw [stepNWithObs_rw 7 s6 s7 _ ho6, stepNWithObs_rw 6 s7 s8 _ ho7, stepNWithObs_rw 5 s8 s9 _ ho8,
        stepNWithObs_rw 4 s9 s10 _ ho9, stepNWithObs_rw 3 s10 s11 _ ho10, stepNWithObs_rw 2 s11 s12 _ ho11,
        stepNWithObs_rw 1 s12 s13 _ ho12, stepNWithObs_rw 0 s13 s14 _ ho13]
    simp only [stepNWithObs, Option.map_some]
    exact ⟨_, rfl⟩
  obtain ⟨trm, hmidr⟩ := hmid
  obtain ⟨sf, hfr, hfp, hx10f, _, _, houtf, hcostf⟩ :=
    obs_epilogue6 s14 {i_rec_ep} 0 .x0 (by decide) (by decide) (by decide)
      (by rw [hcd14', hcd13', hcd12', hcd11', hcd10', hcd9', hcd8', hcd7', hcd6]) hp14
      (by rw [reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hx1])
      (by rw [reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide), reg_ne hr12 _ (by decide), hr11, reg_ne hr10 _ (by decide), hr9, reg_ne hr8 _ (by decide), hr7, hx16])
      hc_{i_rec_ep} hc_{i_rec_ep+1} hc_{i_rec_ep+2} hc_{i_rec_ep+3} hc_{i_rec_ep+4}
      hc_{i_rec_ep+5} hc_{i_rec_ep+6} hc_{i_rec_ep+7} hc_{i_rec_ep+8} hc_{i_rec_ep+9}
  refine ⟨sf, _, stepNWithObs_trans (stepNWithObs_trans hr6 hmidr) hfr, hfp, hx10f, ?_, ?_, ?_⟩
  · rw [hcostf, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hco6]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv]
  · rw [houtf]
    change s14.getReg .x9 = 0#64 ∨ s14.getReg .x9 = 1#64
    rw [reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide), reg_eq hr12]
    cases BitVec.ult (s11.getReg .x0) (s11.getReg .x9) <;> simp
  · rw [houtf]
    change s14.getReg .x9 = 0#64 → s14.getReg .x18 = 0#64
    intro h0
    rw [reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide)] at h0
    rw [reg_eq hr14, reg_eq hr13, MachineState.getReg_x0, h0]
    have hz : (0#64 - 0#64 : Word) = 0#64 := rfl
    rw [hz]; simp

/-- **Core #4 `recover within 1 steps` + Budget theorem:**
    combines `auction_recover_within_1_step` (`SelfStabilizing 1`), `MAX_V3_CODE_WORDS`,
    and `candidateCostBound.totalSteps 6 ≤ {budget_const}`. -/
theorem candidate_v3_sealed_auction_recover_and_budget :
    SelfStabilizing 1 auctionRecoverInv auctionRecoverStep ∧
    candidateCostBound.valid ∧
    candidateWords.length ≤ MAX_V3_CODE_WORDS ∧
    candidateCostBound.totalSteps 6 ≤ {budget_const} :=
  ⟨auction_recover_within_1_step, by decide, by decide, by decide⟩
"""
    return words, cost, sol


def compile_v3_dbsp_running_sum(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    max_d = spec.max_len
    buckets = spec.extra.get("buckets", 64)
    max_diff = spec.extra.get("max_diff", 1_000_000)
    max_total = spec.extra.get("max_total", 1_000_000_000_000)
    slope = spec.budget["linNum"]
    overhead = spec.budget["constVal"]
    within_slope = spec.extra.get("within_slope", 32)
    within_const = spec.extra.get("within_const", 64)
    if buckets != 64:
        raise RuntimeError(f"compile_v3_dbsp_running_sum expects buckets == 64, got {buckets}")

    # Keyed 64-bucket DBSP stream binary over `initStreamChunkState standardV3Frame`:
    #   IN_BASE[0..63]         = totals[0..63] (updated in-place per keyed delta entry!)
    #   IN_BASE[64..64+2*m-1]  = flattened delta pairs (key_i, diff_i), m = len(delta) <= 256
    #   OUT_BASE[0..2*m-1]     = emitted keyed running totals (key_i, running_total_i)
    #   x10 return             = m = len(out)
    # Exact cost: alu = 6*m + 5, mem = 6*m + 0, branch = 1*m + 2, mulDiv = 0 -> 13*m + 7 <= 16*m + 32!
    a = _V3SymAsm()
    a.emit("SRLI", 8, 12, 1)          # 0  (pc+0):  x8  = m = chunkWords.length / 2 = len(delta)
    a.emit("ADDI", 5, 10, 512)        # 1  (pc+4):  x5  = IN_BASE + 8 * 64 = &delta[0]
    a.emit("ADDI", 7, 16, 0)          # 2  (pc+8):  x7  = OUT_BASE = &out[0]
    a.emit("ADDI", 12, 8, 0)          # 3  (pc+12): x12 = rem = m
    a.emit("BEQ", 12, 0, "done")      # 4  (pc+16): if m == 0 goto done (w18, pc+72)
    a.label("loop")
    a.emit("LD", 6, 5, 0)             # 5  (pc+20): x6  = key = delta[i].key (< 64)
    a.emit("LD", 9, 5, 8)             # 6  (pc+24): x9  = diff = delta[i].diff
    a.emit("SLLI", 28, 6, 3)          # 7  (pc+28): x28 = 8 * key
    a.emit("ADD", 28, 10, 28)         # 8  (pc+32): x28 = IN_BASE + 8 * key = &totals[key]
    a.emit("LD", 29, 28, 0)           # 9  (pc+36): x29 = totals[key]
    a.emit("ADD", 29, 29, 9)          # 10 (pc+40): x29 = totals[key] + diff
    a.emit("SD", 28, 29, 0)           # 11 (pc+44): totals[key] = new_total
    a.emit("SD", 7, 6, 0)             # 12 (pc+48): OUT_BASE[2*i]     = key
    a.emit("SD", 7, 29, 8)            # 13 (pc+52): OUT_BASE[2*i + 1] = new_total
    a.emit("ADDI", 5, 5, 16)          # 14 (pc+56): ptr_in  += 16
    a.emit("ADDI", 7, 7, 16)          # 15 (pc+60): ptr_out += 16
    a.emit("ADDI", 12, 12, -1)        # 16 (pc+64): rem -= 1
    a.emit("BNE", 12, 0, "loop")      # 17 (pc+68): if rem != 0 goto loop (w5, pc+20)
    a.label("done")
    a.emit("ADDI", 10, 8, 0)          # 18 (pc+72): x10 = m = len(out)
    a.emit("JALR", 0, 1, 0)           # 19 (pc+76): ret

    words, leans = a.resolve()
    cost = CostBound.linear(6, 5, 6, 0, 1, 2, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    fetch_block = _V3SymAsm.emit_fetch_lemmas(leans, include_fetch_at=False)

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Core.DataAndStreams

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.DataAndStreams

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
{COMMON_PURE_HELPERS}
{fetch_block}
/-- Keyed `DeltaEntry` matching `struct DeltaEntry {{ key : U64, diff : I64 }}` with `key < 64`. -/
structure KeyedDeltaEntry where
  key  : Fin 64
  diff : Word
  deriving DecidableEq, Repr

/-- Keyed 64-bucket state: `totals : Fin 64 → Word`. -/
abbrev KeyedTotals := Fin 64 → Word

/-- Single keyed delta update: increments bucket `e.key` and emits `(e.key, new_total)`. -/
def applyKeyedStep (tot : KeyedTotals) (e : KeyedDeltaEntry) : KeyedTotals × (Word × Word) :=
  let newVal := tot e.key + e.diff
  (fun k => if k = e.key then newVal else tot k, (BitVec.ofNat 64 e.key.val, newVal))

/-- Incremental keyed DBSP chunk update over a sequence of `KeyedDeltaEntry` records. -/
def applyKeyedChunk (tot : KeyedTotals) : List KeyedDeltaEntry → KeyedTotals × List (Word × Word)
  | []      => (tot, [])
  | e :: es =>
      let (tot1, o) := applyKeyedStep tot e
      let (totF, os) := applyKeyedChunk tot1 es
      (totF, o :: os)

/-- Keyed architectural `Word` sum of all diffs targeting bucket `k`. -/
def keyedWordSum (ds : List KeyedDeltaEntry) (k : Fin 64) : Word :=
  match ds with
  | []      => 0#64
  | e :: es => (if e.key = k then e.diff else 0#64) + keyedWordSum es k

/-- Keyed exact mathematical `Int` sum of all diffs targeting bucket `k`. -/
def keyedIntSum (ds : List KeyedDeltaEntry) (k : Fin 64) : Int :=
  match ds with
  | []      => 0
  | e :: es => (if e.key = k then I64.toSignedInt e.diff else 0) + keyedIntSum es k

/-- Wire flattening of keyed delta pairs `[key_0, diff_0, key_1, diff_1, ...]`. -/
def flattenKeyedDelta : List KeyedDeltaEntry → List Word
  | []      => []
  | e :: es => BitVec.ofNat 64 e.key.val :: e.diff :: flattenKeyedDelta es

/-- Read `count` keyed output pairs `(key_i, running_total_i)` from `OUT_BASE`. -/
def readKeyedOutPairs (m : Word → BitVec 8) (count : Nat) : List (Word × Word) :=
  (List.range count).map (fun i =>
    (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (2 * i))),
     readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (2 * i + 1)))))

/-- Productive keyed 64-bucket DBSP `StreamSpec` (`len(delta) ≤ {max_d}`). -/
def candidateDbspKeyedStream : StreamSpec KeyedTotals {{ ds : List KeyedDeltaEntry // ds.length ≤ {max_d} }} (List (Word × Word)) where
  initState  := fun _ => 0#64
  stateInv   := fun _ => True
  tick       := fun st inp =>
    let res := applyKeyedChunk st inp.val
    .emit res.1 res.2
  chunkBound := fun inp => inp.val.length + 1

/-- Standard `StreamAbiAdapter` encoding 64-bucket `totals` at `IN_BASE[0..63]` and
    keyed delta pairs at `IN_BASE[64..64+2*m-1]`, streaming `(key_i, total_i)` to `OUT_BASE`. -/
def dbspKeyedAbi : StreamAbiAdapter KeyedTotals {{ ds : List KeyedDeltaEntry // ds.length ≤ {max_d} }} (List (Word × Word)) where
  encodeState := fun st => List.ofFn st
  encodeChunk := fun inp => flattenKeyedDelta inp.val
  decodeState := fun s => fun k => readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * k.val))
  decodeOut   := fun s => readKeyedOutPairs s.mem (s.getReg .x10).toNat
  deltaLen    := fun inp => inp.val.length

theorem candidateDbspKeyedStream_productive : ProductiveStream candidateDbspKeyedStream := by
  refine ⟨trivial, fun inp => by simp [candidateDbspKeyedStream], fun st inp _ => ?_⟩
  refine ⟨(applyKeyedChunk st inp.val).1, (applyKeyedChunk st inp.val).2, 1,
    by simp [candidateDbspKeyedStream], ?_, trivial⟩
  simp [runChunkFuel, candidateDbspKeyedStream]

private theorem flattenKeyedDelta_length (ds : List KeyedDeltaEntry) :
    (flattenKeyedDelta ds).length = 2 * ds.length := by
  induction ds with
  | nil => simp [flattenKeyedDelta]
  | cons e es ih => simp [flattenKeyedDelta, ih]; omega

private theorem flattenKeyedDelta_get_key (ds : List KeyedDeltaEntry) (i : Nat) (hi : i < ds.length) :
    (flattenKeyedDelta ds)[2 * i]'(by rw [flattenKeyedDelta_length]; omega) =
      BitVec.ofNat 64 (ds[i]'hi).key.val := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < es.length := by simp at hi; omega
      simpa [flattenKeyedDelta, Nat.mul_succ, Nat.add_assoc] using ih i' hi'

private theorem flattenKeyedDelta_get_diff (ds : List KeyedDeltaEntry) (i : Nat) (hi : i < ds.length) :
    (flattenKeyedDelta ds)[2 * i + 1]'(by rw [flattenKeyedDelta_length]; omega) =
      (ds[i]'hi).diff := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      have hi' : i' < es.length := by simp at hi; omega
      simpa [flattenKeyedDelta, Nat.mul_succ, Nat.add_assoc] using ih i' hi'

private theorem applyKeyedChunk_out_length (tot : KeyedTotals) (ds : List KeyedDeltaEntry) :
    (applyKeyedChunk tot ds).2.length = ds.length := by
  induction ds generalizing tot with
  | nil => rfl
  | cons e es ih =>
    simp only [applyKeyedChunk, List.length_cons]
    exact congrArg Nat.succ (ih (applyKeyedStep tot e).1)

private theorem applyKeyedChunk_drop_succ (tot : KeyedTotals) (ds : List KeyedDeltaEntry) (idx : Nat)
    (hidx : idx < ds.length) :
    applyKeyedChunk tot (ds.drop idx) =
      let (tot1, o) := applyKeyedStep tot (ds[idx]'hidx)
      let (totF, os) := applyKeyedChunk tot1 (ds.drop (idx + 1))
      (totF, o :: os) := by
  rw [List.drop_eq_getElem_cons hidx]; rfl

private theorem applyKeyedChunk_totals_eq (tot : KeyedTotals) (ds : List KeyedDeltaEntry) (k : Fin 64) :
    (applyKeyedChunk tot ds).1 k = tot k + keyedWordSum ds k := by
  induction ds generalizing tot with
  | nil => simp [applyKeyedChunk, keyedWordSum]
  | cons e es ih =>
    simp only [applyKeyedChunk, keyedWordSum, applyKeyedStep]
    rw [ih]
    by_cases hke : k = e.key
    · subst hke; simp [BitVec.add_assoc]
    · have hne : e.key ≠ k := Ne.symm hke
      simp [hke, hne]

private theorem applyKeyedChunk_out_spec (tot : KeyedTotals) (ds : List KeyedDeltaEntry)
    (i : Nat) (hi : i < ds.length) :
    let out := (applyKeyedChunk tot ds).2
    let hi' : i < out.length := by rw [applyKeyedChunk_out_length]; exact hi
    (out[i]'hi').1 = BitVec.ofNat 64 (ds[i]'hi).key.val ∧
    (out[i]'hi').2 = tot (ds[i]'hi).key + keyedWordSum (ds.take (i + 1)) (ds[i]'hi).key := by
  induction ds generalizing tot i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero =>
      simp only [applyKeyedChunk, applyKeyedStep, keyedWordSum, List.take_succ_cons, List.take_zero,
        List.getElem_cons_zero, ↓reduceIte, BitVec.add_zero]
      exact ⟨trivial, trivial⟩
    | succ i' =>
      have hi' : i' < es.length := by simp at hi; omega
      obtain ⟨hk, hd⟩ := ih (applyKeyedStep tot e).1 i' hi'
      refine ⟨?_, ?_⟩
      · simpa [applyKeyedChunk] using hk
      · simp only [applyKeyedChunk, List.getElem_cons_succ, List.take_succ_cons, keyedWordSum]
        rw [hd]
        simp only [applyKeyedStep]
        by_cases heq : (es[i']'hi').key = e.key
        · rw [heq]; simp only [↓reduceIte, BitVec.add_assoc]
        · have hne' : e.key ≠ (es[i']'hi').key := Ne.symm heq
          simp only [heq, hne', ↓reduceIte, BitVec.zero_add]

private theorem keyedWordSum_eq_ofSignedInt (ds : List KeyedDeltaEntry) (k : Fin 64) :
    keyedWordSum ds k = I64.ofSignedInt (keyedIntSum ds k) := by
  induction ds with
  | nil => rfl
  | cons e es ih =>
    simp only [keyedWordSum, keyedIntSum, ih]
    by_cases h : e.key = k
    · simp only [h, ↓reduceIte]
      have hw : e.diff = I64.ofSignedInt (I64.toSignedInt e.diff) := (I64.ofSignedInt_toSignedInt e.diff).symm
      conv => lhs; rw [hw]
      unfold I64.ofSignedInt
      exact (BitVec.ofInt_add (I64.toSignedInt e.diff) (keyedIntSum es k)).symm
    · simp only [h, ↓reduceIte]
      simp

private theorem out_ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := by
  have h1 : 8 * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hk) (by decide)
  have h2 : OUT_BASE.toNat + 8 * k < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 8 hk) _) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem out_ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have h2 : OUT_BASE.toNat + 8 * k + 8 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_of_lt hk)) _) 8) (by decide)
  rw [BitVec.toNat_add, out_ptr_toNat k (Nat.le_of_lt hk), h8, out_ptr_toNat (k + 1) hk, Nat.mod_eq_of_lt h2, Nat.mul_succ, Nat.add_assoc]

private theorem out_ptr_add16 (k : Nat) (hk : k + 2 ≤ MAX_ARRAY_LEN) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 16#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by
  apply BitVec.eq_of_toNat_eq
  have h16 : (BitVec.signExtend 64 16#12).toNat = 16 := rfl
  have h2 : OUT_BASE.toNat + 8 * k + 16 < 2 ^ 64 := by
    have : OUT_BASE.toNat = 0x40004000 := rfl
    unfold MAX_ARRAY_LEN at hk; omega
  rw [BitVec.toNat_add, out_ptr_toNat k (by omega), h16, out_ptr_toNat (k + 2) hk, Nat.mod_eq_of_lt h2]
  omega

private theorem ptr_add16 (k : Nat) (hk : k + 2 ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 16#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by
  apply BitVec.eq_of_toNat_eq
  have h16 : (BitVec.signExtend 64 16#12).toNat = 16 := rfl
  have h2 : IN_BASE.toNat + 8 * k + 16 < 2 ^ 64 := by
    have : IN_BASE.toNat = 0x40000000 := rfl
    unfold MAX_ARRAY_LEN at hk; omega
  rw [BitVec.toNat_add, ptr_toNat k (by omega), h16, ptr_toNat (k + 2) hk, Nat.mod_eq_of_lt h2]
  omega

private theorem out_valid_dword (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 0#12) 8 = true := by
  rw [add_zero_imm, isValidAlignedAddr_eq_true, out_ptr_toNat k (Nat.le_of_lt hk)]
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hrb : RAM_BASE.toNat = 0x40000000 := rfl
  have hre : RAM_END.toNat = 0x40010000 := rfl
  unfold MAX_ARRAY_LEN at hk; omega

private theorem out_valid_dword8 (k : Nat) (hk : k + 1 < MAX_ARRAY_LEN) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 8#12) 8 = true := by
  rw [out_ptr_add8 k (by omega), isValidAlignedAddr_eq_true, out_ptr_toNat (k + 1) (by omega)]
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hrb : RAM_BASE.toNat = 0x40000000 := rfl
  have hre : RAM_END.toNat = 0x40010000 := rfl
  unfold MAX_ARRAY_LEN at hk; omega

private theorem in_valid_dword_zero (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 0#12) 8 = true := by
  rw [add_zero_imm]; exact inBase_valid_dword k hk

private theorem in_valid_dword8 (k : Nat) (hk : k + 1 < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 8#12) 8 = true := by
  rw [ptr_add8 k (by omega)]; exact inBase_valid_dword (k + 1) hk

private theorem write_out_preserves_in (m : Word → BitVec 8) (outIdx inIdx : Nat) (v : Word)
    (ho : outIdx < MAX_ARRAY_LEN) (hi : inIdx < MAX_ARRAY_LEN) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * outIdx)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hinb : IN_BASE.toNat = 0x40000000 := rfl
  unfold MAX_ARRAY_LEN at ho hi
  apply readDword_writeDword_disjoint
  · rw [out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · right; rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega), out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega

private theorem write_in_preserves_out (m : Word → BitVec 8) (inIdx outIdx : Nat) (v : Word)
    (hi : inIdx < MAX_ARRAY_LEN) (ho : outIdx < MAX_ARRAY_LEN) :
    readDword (writeDword m (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * outIdx)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * outIdx)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hinb : IN_BASE.toNat = 0x40000000 := rfl
  unfold MAX_ARRAY_LEN at ho hi
  apply readDword_writeDword_disjoint
  · rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · left; rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega), out_ptr_toNat outIdx (by unfold MAX_ARRAY_LEN; omega)]; omega

private theorem write_in_preserves_other_in (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < MAX_ARRAY_LEN) (hj : j < MAX_ARRAY_LEN) (hne : i ≠ j) :
    readDword (writeDword m (IN_BASE + BitVec.ofNat 64 (8 * i)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * j)) := by
  have hinb : IN_BASE.toNat = 0x40000000 := rfl
  unfold MAX_ARRAY_LEN at hi hj
  apply readDword_writeDword_disjoint
  · rw [ptr_toNat i (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [ptr_toNat j (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [ptr_toNat i (by unfold MAX_ARRAY_LEN; omega), ptr_toNat j (by unfold MAX_ARRAY_LEN; omega)]
    omega

private theorem write_out_preserves_other_out (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < MAX_ARRAY_LEN) (hj : j < MAX_ARRAY_LEN) (hne : i ≠ j) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) v)
      (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  unfold MAX_ARRAY_LEN at hi hj
  apply readDword_writeDword_disjoint
  · rw [out_ptr_toNat i (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [out_ptr_toNat j (by unfold MAX_ARRAY_LEN; omega)]; omega
  · rw [out_ptr_toNat i (by unfold MAX_ARRAY_LEN; omega), out_ptr_toNat j (by unfold MAX_ARRAY_LEN; omega)]
    omega

private theorem bv64_add_neg1 (k : Nat) (hk : 1 ≤ k) (hmax : k ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 0xfff#12 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_add, hm1, bv64_toNat_ofNat_lt k hmax, bv64_toNat_ofNat_lt (k - 1) (by omega)]
  unfold MAX_ARRAY_LEN at hmax; omega

private theorem key_shl3_eq (k : Fin 64) :
    BitVec.ofNat 64 k.val <<< 3 = BitVec.ofNat 64 (8 * k.val) := by
  apply BitVec.eq_of_toNat_eq
  have hk := k.isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem chunk_len_shr1 (m : Nat) (hm : m ≤ {max_d}) :
    BitVec.ushiftRight (BitVec.ofNat 64 (2 * m)) 1 = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 64 (2 * m)) >>> 1).toNat = (BitVec.ofNat 64 m).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Full Constitutional `TotalCorrectStream` Proof (`Wrela.Constitution.SpecBridge`):**
    proves `candidateWords` implements the keyed 64-bucket DBSP stream `candidateDbspKeyedStream`
    over `standardV3Frame` with exact change-proportional cost `13 * len(delta) + 7 ≤ {slope} * len(delta) + {overhead}`! -/
theorem candidate_v3_dbsp_total_correct_stream :
    TotalCorrectStream standardV3Frame candidateDbspKeyedStream dbspKeyedAbi candidateWords candidateCostBound {slope} {overhead} := by
  refine totalCorrectStream_of_noSeed (by decide) (by decide) candidateDbspKeyedStream_productive
    (fun dLen => ?_) candidateWords_noSeed
    (fun s1 s2 h => by simp [dbspKeyedAbi, h.2.1])
    (fun s1 s2 h => by simp [dbspKeyedAbi, MachineState.getReg, h.1, h.2.1])
    (fun st inp _ => ?_)
  · simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
      candidateCostBound, ceilDiv_one]
    omega
  · rcases inp with ⟨ds, hds⟩
    have hlen_all : (List.ofFn st ++ flattenKeyedDelta ds).length ≤ MAX_ARRAY_LEN := by
      rw [List.length_append, List.length_ofFn, flattenKeyedDelta_length]
      unfold MAX_ARRAY_LEN; omega
    -- Epilogue helper from w18 (pc+72)
    have hepi : ∀ (sd : MachineState),
        sd.code = loadWords CODE_BASE candidateWords →
        sd.pc = CODE_BASE + 72#64 →
        sd.getReg .x1 = HALT_ADDR →
        sd.getReg .x8 = BitVec.ofNat 64 ds.length →
        ∃ sf, stepN 2 sd = some sf ∧ sf.pc = HALT_ADDR ∧
          sf.mem = sd.mem ∧
          sf.getReg .x10 = BitVec.ofNat 64 ds.length ∧
          sf.cost = sd.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
      intro sd hcd hpd hx1 hx8
      obtain ⟨e1, he1, hep1', hecd1', hem1', heco1, her1⟩ :=
        mk_step_reg (by decide) (step_ADDI sd .x10 .x8 0#12 (by rw [hcd, hpd]; exact hc_18))
      have hep1 : e1.pc = CODE_BASE + 76#64 := by rw [hep1', hpd]; rfl
      have he1_x1 : e1.getReg .x1 = HALT_ADDR := by rw [reg_ne her1 _ (by decide), hx1]
      have he2_raw := step_JALR e1 .x0 .x1 0#12 (by rw [hecd1', hcd, hep1]; exact hc_19) (by rw [he1_x1]; rfl)
      simp only [MachineState.setReg_x0] at he2_raw
      obtain ⟨e2, he2, hep2', _, hem2', heco2, her2⟩ := mk_step_pc he2_raw
      refine ⟨e2, by rw [stepN_cons 1 sd e1 he1, stepN_cons 0 e1 e2 he2, stepN_zero],
        by rw [hep2', he1_x1]; rfl, by rw [hem2', hem1'],
        by rw [her2, reg_eq her1, hx8, add_zero_imm],
        by rw [heco2, heco1, CostVec.add_assoc]; rfl⟩
    -- Main keyed bucket update loop induction from w5 (pc+20)
    have hloop : ∀ (rem idx : Nat) (curTot : KeyedTotals) (prevOut : List (Word × Word)) (s : MachineState),
        1 ≤ rem → idx + rem = ds.length → prevOut.length = idx →
        s.code = loadWords CODE_BASE candidateWords →
        s.pc = CODE_BASE + 20#64 →
        s.getReg .x1 = HALT_ADDR →
        s.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * idx)) →
        s.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (2 * idx)) →
        s.getReg .x8 = BitVec.ofNat 64 ds.length →
        s.getReg .x10 = IN_BASE →
        s.getReg .x12 = BitVec.ofNat 64 rem →
        (∀ k : Fin 64, readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * k.val)) = curTot k) →
        (∀ j (hj : j < ds.length), idx ≤ j →
          readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * j))) = BitVec.ofNat 64 (ds[j]'hj).key.val ∧
          readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * j + 1))) = (ds[j]'hj).diff) →
        (∀ j (hj : j < prevOut.length),
          readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 * j))) = (prevOut[j]'hj).1 ∧
          readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 * j + 1))) = (prevOut[j]'hj).2) →
        let res := applyKeyedChunk curTot (ds.drop idx)
        ∃ steps s',
          stepN steps s = some s' ∧
          s'.pc = CODE_BASE + 72#64 ∧
          s'.code = loadWords CODE_BASE candidateWords ∧
          s'.getReg .x1 = HALT_ADDR ∧
          s'.getReg .x8 = BitVec.ofNat 64 ds.length ∧
          (∀ k : Fin 64, readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k.val)) = res.1 k) ∧
          (∀ j (hj : j < (prevOut ++ res.2).length),
            readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 * j))) = ((prevOut ++ res.2)[j]'hj).1 ∧
            readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 * j + 1))) = ((prevOut ++ res.2)[j]'hj).2) ∧
          s'.cost.le (s.cost + {{ alu := 6 * rem, mem := 6 * rem, branch := rem, mulDiv := 0 }}) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h; omega
      | succ r ih =>
        intro idx curTot prevOut s _ hsum hprevLen hsc hpc hx1 hx5 hx7 hx8 hx10 hx12 htot hdin hout
        have hidx_lt : idx < ds.length := by omega
        let e := ds[idx]'hidx_lt
        have hek : e.key.val < 64 := e.key.isLt
        have hin_idx_lt : 64 + 2 * idx + 1 < MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
        have hout_idx_lt : 2 * idx + 1 < MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
        -- w5: LD x6, x5, 0  -> key
        obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ :=
          mk_step_reg (by decide) (step_LD s .x6 .x5 0#12 (by rw [hsc, hpc]; exact hc_5)
            (by rw [hx5]; exact in_valid_dword_zero (64 + 2 * idx) (by omega)))
        have hp1 : s1.pc = CODE_BASE + 24#64 := by rw [hp1', hpc]; rfl
        have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
        have hs1_x6 : s1.getReg .x6 = BitVec.ofNat 64 e.key.val := by
          rw [reg_eq hr1, hx5, add_zero_imm]; exact (hdin idx hidx_lt (Nat.le_refl _)).1
        -- w6: LD x9, x5, 8  -> diff
        obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
          mk_step_reg (by decide) (step_LD s1 .x9 .x5 8#12 (by rw [hcd1, hp1]; exact hc_6)
            (by rw [reg_ne hr1 _ (by decide), hx5]; exact in_valid_dword8 (64 + 2 * idx) hin_idx_lt))
        have hp2 : s2.pc = CODE_BASE + 28#64 := by rw [hp2', hp1]; rfl
        have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        have hs2_x9 : s2.getReg .x9 = e.diff := by
          rw [reg_eq hr2, hm1', reg_ne hr1 _ (by decide), hx5, ptr_add8 (64 + 2 * idx) (by omega)]
          exact (hdin idx hidx_lt (Nat.le_refl _)).2
        -- w7: SLLI x28, x6, 3  -> 8 * key
        obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ :=
          mk_step_reg (by decide) (step_SLLI s2 .x28 .x6 3#6 (by rw [hcd2, hp2]; exact hc_7))
        have hp3 : s3.pc = CODE_BASE + 32#64 := by rw [hp3', hp2]; rfl
        have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
        have hs3_x28 : s3.getReg .x28 = BitVec.ofNat 64 (8 * e.key.val) := by
          rw [reg_eq hr3, reg_ne hr2 _ (by decide), hs1_x6]; exact key_shl3_eq e.key
        -- w8: ADD x28, x10, x28  -> IN_BASE + 8 * key
        obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
          mk_step_reg (by decide) (step_ADD s3 .x28 .x10 .x28 (by rw [hcd3, hp3]; exact hc_8))
        have hp4 : s4.pc = CODE_BASE + 36#64 := by rw [hp4', hp3]; rfl
        have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
        have hs4_x28 : s4.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * e.key.val) := by
          rw [reg_eq hr4, reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx10, hs3_x28]
        -- w9: LD x29, x28, 0  -> totals[key]
        obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ :=
          mk_step_reg (by decide) (step_LD s4 .x29 .x28 0#12 (by rw [hcd4, hp4]; exact hc_9)
            (by rw [hs4_x28]; exact in_valid_dword_zero e.key.val (by unfold MAX_ARRAY_LEN; omega)))
        have hp5 : s5.pc = CODE_BASE + 40#64 := by rw [hp5', hp4]; rfl
        have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
        have hs5_x29 : s5.getReg .x29 = curTot e.key := by
          rw [reg_eq hr5, hm4', hm3', hm2', hm1', hs4_x28, add_zero_imm]; exact htot e.key
        -- w10: ADD x29, x29, x9  -> newVal = totals[key] + diff
        obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ :=
          mk_step_reg (by decide) (step_ADD s5 .x29 .x29 .x9 (by rw [hcd5, hp5]; exact hc_10))
        have hp6 : s6.pc = CODE_BASE + 44#64 := by rw [hp6', hp5]; rfl
        have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
        have hs6_x29 : s6.getReg .x29 = curTot e.key + e.diff := by
          rw [reg_eq hr6, hs5_x29, reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), hs2_x9]
        have hs6_x28 : s6.getReg .x28 = IN_BASE + BitVec.ofNat 64 (8 * e.key.val) := by
          rw [reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), hs4_x28]
        -- w11: SD x28, x29, 0  -> totals[key] = newVal
        obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ :=
          mk_step_mem (step_SD s6 .x28 .x29 0#12 (by rw [hcd6, hp6]; exact hc_11)
            (by rw [hs6_x28]; exact in_valid_dword_zero e.key.val (by unfold MAX_ARRAY_LEN; omega)))
        have hp7 : s7.pc = CODE_BASE + 48#64 := by rw [hp7', hp6]; rfl
        have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
        have hs7_x7 : s7.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (2 * idx)) := by
          rw [hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
              reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx7]
        have hs7_x6 : s7.getReg .x6 = BitVec.ofNat 64 e.key.val := by
          rw [hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
              reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), hs1_x6]
        -- w12: SD x7, x6, 0  -> OUT_BASE[2*idx] = key
        obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ :=
          mk_step_mem (step_SD s7 .x7 .x6 0#12 (by rw [hcd7, hp7]; exact hc_12)
            (by rw [hs7_x7]; exact out_valid_dword (2 * idx) (by omega)))
        have hp8 : s8.pc = CODE_BASE + 52#64 := by rw [hp8', hp7]; rfl
        have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
        -- w13: SD x7, x29, 8  -> OUT_BASE[2*idx + 1] = newVal
        obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ :=
          mk_step_mem (step_SD s8 .x7 .x29 8#12 (by rw [hcd8, hp8]; exact hc_13)
            (by rw [hr8, hs7_x7]; exact out_valid_dword8 (2 * idx) hout_idx_lt))
        have hp9 : s9.pc = CODE_BASE + 56#64 := by rw [hp9', hp8]; rfl
        have hcd9 : s9.code = loadWords CODE_BASE candidateWords := by rw [hcd9', hcd8]
        -- w14: ADDI x5, x5, 16
        obtain ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩ :=
          mk_step_reg (by decide) (step_ADDI s9 .x5 .x5 16#12 (by rw [hcd9, hp9]; exact hc_14))
        have hp10 : s10.pc = CODE_BASE + 60#64 := by rw [hp10', hp9]; rfl
        have hcd10 : s10.code = loadWords CODE_BASE candidateWords := by rw [hcd10', hcd9]
        have hs10_x5 : s10.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * (idx + 1))) := by
          rw [reg_eq hr10, hr9, hr8, hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide),
              reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide),
              reg_ne hr1 _ (by decide), hx5]
          have h16 := ptr_add16 (64 + 2 * idx) (by unfold MAX_ARRAY_LEN; omega)
          simpa [Nat.mul_succ, Nat.add_assoc] using h16
        -- w15: ADDI x7, x7, 16
        obtain ⟨s11, hs11, hp11', hcd11', hm11', hco11, hr11⟩ :=
          mk_step_reg (by decide) (step_ADDI s10 .x7 .x7 16#12 (by rw [hcd10, hp10]; exact hc_15))
        have hp11 : s11.pc = CODE_BASE + 64#64 := by rw [hp11', hp10]; rfl
        have hcd11 : s11.code = loadWords CODE_BASE candidateWords := by rw [hcd11', hcd10]
        have hs11_x7 : s11.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (2 * (idx + 1))) := by
          rw [reg_eq hr11, reg_ne hr10 _ (by decide), hr9, hr8, hs7_x7]
          have h16 := out_ptr_add16 (2 * idx) (by unfold MAX_ARRAY_LEN; omega)
          simpa [Nat.mul_succ, Nat.add_assoc] using h16
        -- w16: ADDI x12, x12, -1
        obtain ⟨s12, hs12, hp12', hcd12', hm12', hco12, hr12⟩ :=
          mk_step_reg (by decide) (step_ADDI s11 .x12 .x12 0xfff#12 (by rw [hcd11, hp11]; exact hc_16))
        have hp12 : s12.pc = CODE_BASE + 68#64 := by rw [hp12', hp11]; rfl
        have hcd12 : s12.code = loadWords CODE_BASE candidateWords := by rw [hcd12', hcd11]
        have hs12_x12 : s12.getReg .x12 = BitVec.ofNat 64 r := by
          rw [reg_eq hr12, reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), hr9, hr8, hr7,
              reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
              reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx12]
          exact bv64_add_neg1 (r + 1) (by omega) (by unfold MAX_ARRAY_LEN; omega)
        -- Memory summary after 3 SDs (w11, w12, w13)
        let m1 := writeDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * e.key.val)) (curTot e.key + e.diff)
        let m2 := writeDword m1 (OUT_BASE + BitVec.ofNat 64 (8 * (2 * idx))) (BitVec.ofNat 64 e.key.val)
        let m3 := writeDword m2 (OUT_BASE + BitVec.ofNat 64 (8 * (2 * idx + 1))) (curTot e.key + e.diff)
        have hs7_x29 : s7.getReg .x29 = curTot e.key + e.diff := by rw [hr7, hs6_x29]
        have hm12_eq : s12.mem = m3 := by
          simp only [hm12', hm11', hm10', hm9', hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1',
            hr8, hs7_x29, hs7_x7, out_ptr_add8 (2 * idx) (by omega), hs7_x6, hs6_x28, hs6_x29,
            add_zero_imm, m3, m2, m1]
        let stepRes := applyKeyedStep curTot e
        have hm3_tot : ∀ k : Fin 64, readDword m3 (IN_BASE + BitVec.ofNat 64 (8 * k.val)) = stepRes.1 k := by
          intro k
          have hk_lt : k.val < MAX_ARRAY_LEN := by have := k.isLt; unfold MAX_ARRAY_LEN; omega
          rw [write_out_preserves_in _ (2 * idx + 1) k.val _ hout_idx_lt hk_lt]
          rw [write_out_preserves_in _ (2 * idx) k.val _ (by omega) hk_lt]
          by_cases hke : k = e.key
          · subst hke; rw [readDword_writeDword_same]; simp [stepRes, applyKeyedStep]
          · have hne : e.key.val ≠ k.val := fun hv => hke (Fin.ext hv.symm)
            rw [write_in_preserves_other_in _ e.key.val k.val _ (by unfold MAX_ARRAY_LEN; omega) hk_lt hne, htot k]
            simp [stepRes, applyKeyedStep, hke]
        have hm3_out : ∀ j (hj : j < (prevOut ++ [stepRes.2]).length),
            readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * (2 * j))) = ((prevOut ++ [stepRes.2])[j]'hj).1 ∧
            readDword m3 (OUT_BASE + BitVec.ofNat 64 (8 * (2 * j + 1))) = ((prevOut ++ [stepRes.2])[j]'hj).2 := by
          intro j hj
          have hj_bound : j ≤ idx := by simp [hprevLen] at hj; omega
          by_cases hje : j = idx
          · subst hje
            have hget : (prevOut ++ [stepRes.2])[j]'hj = stepRes.2 := by
              rw [List.getElem_append_right (by omega)]; simp [hprevLen]
            rw [hget]
            constructor
            · rw [write_out_preserves_other_out _ (2 * j + 1) (2 * j) _ hout_idx_lt (by omega) (by omega),
                  readDword_writeDword_same]; rfl
            · rw [readDword_writeDword_same]; rfl
          · have hj_lt : j < prevOut.length := by omega
            have hget : (prevOut ++ [stepRes.2])[j]'hj = prevOut[j]'hj_lt := List.getElem_append_left hj_lt
            rw [hget]
            constructor
            · rw [write_out_preserves_other_out _ (2 * idx + 1) (2 * j) _ hout_idx_lt (by unfold MAX_ARRAY_LEN; omega) (by omega),
                  write_out_preserves_other_out _ (2 * idx) (2 * j) _ (by omega) (by unfold MAX_ARRAY_LEN; omega) (by omega),
                  write_in_preserves_out _ e.key.val (2 * j) _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega)]
              exact (hout j hj_lt).1
            · rw [write_out_preserves_other_out _ (2 * idx + 1) (2 * j + 1) _ hout_idx_lt (by unfold MAX_ARRAY_LEN; omega) (by omega),
                  write_out_preserves_other_out _ (2 * idx) (2 * j + 1) _ (by omega) (by unfold MAX_ARRAY_LEN; omega) (by omega),
                  write_in_preserves_out _ e.key.val (2 * j + 1) _ (by unfold MAX_ARRAY_LEN; omega) (by unfold MAX_ARRAY_LEN; omega)]
              exact (hout j hj_lt).2
        -- w17: BNE x12, x0, -48
        have hs13_raw := step_BNE s12 .x12 .x0 (BitVec.ofNat 13 (8192 - 48))
          (by rw [hcd12, hp12]; exact hc_17) (by decide) (fun _ => by rw [hp12]; rfl)
        have hstep12 : stepN 12 s = some s12 := by
          rw [stepN_cons 11 s s1 hs1, stepN_cons 10 s1 s2 hs2, stepN_cons 9 s2 s3 hs3,
              stepN_cons 8 s3 s4 hs4, stepN_cons 7 s4 s5 hs5, stepN_cons 6 s5 s6 hs6,
              stepN_cons 5 s6 s7 hs7, stepN_cons 4 s7 s8 hs8, stepN_cons 3 s8 s9 hs9,
              stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero]
        cases r with
        | zero =>
          have hne_f : (s12.getReg .x12 != s12.getReg .x0) = false := by rw [hs12_x12]; rfl
          rw [hne_f] at hs13_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs13_raw
          obtain ⟨s13, hs13, hp13', hcd13', hm13', hco13, hr13⟩ := mk_step_pc hs13_raw
          have hdrop_nil : ds.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
          have hres_eq : applyKeyedChunk curTot (ds.drop idx) = (stepRes.1, [stepRes.2]) := by
            rw [applyKeyedChunk_drop_succ curTot ds idx hidx_lt, hdrop_nil]; rfl
          dsimp only
          rw [hres_eq]
          refine ⟨13, s13,
            stepN_trans hstep12 (by rw [stepN_cons 0 s12 s13 hs13, stepN_zero]),
            by rw [hp13', hp12]; rfl, by rw [hcd13', hcd12],
            by rw [hr13, reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
                   hr9, hr8, hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
                   reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx1],
            by rw [hr13, reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
                   hr9, hr8, hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
                   reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx8],
            fun k => by rw [hm13', hm12_eq]; exact hm3_tot k,
            fun j hj => by rw [hm13', hm12_eq]; exact hm3_out j hj, ?_⟩
          rw [hco13, hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
        | succ r' =>
          have hne_t : (s12.getReg .x12 != s12.getReg .x0) = true := by
            rw [hs12_x12, MachineState.getReg_x0, bne_iff_ne]
            intro hz; have htn := congrArg BitVec.toNat hz
            rw [bv64_toNat_ofNat_lt (r' + 1) (by unfold MAX_ARRAY_LEN; omega)] at htn
            have h0 : (0#64 : Word).toNat = 0 := rfl; omega
          rw [hne_t] at hs13_raw; simp only [↓reduceIte] at hs13_raw
          obtain ⟨s13, hs13, hp13', hcd13', hm13', hco13, hr13⟩ := mk_step_pc hs13_raw
          have hm13_eq : s13.mem = m3 := by rw [hm13', hm12_eq]
          obtain ⟨str, se, hrr, hpe, hce, hx1e, hx8e, htote, houte, hcoe⟩ :=
            ih (idx + 1) stepRes.1 (prevOut ++ [stepRes.2]) s13 (by omega) (by omega) (by simp [hprevLen])
              (by rw [hcd13', hcd12]) (by rw [hp13', hp12]; rfl)
              (by rw [hr13, reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
                      hr9, hr8, hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
                      reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx1])
              (by rw [hr13, reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hs10_x5])
              (by rw [hr13, reg_ne hr12 _ (by decide), hs11_x7])
              (by rw [hr13, reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
                      hr9, hr8, hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
                      reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx8])
              (by rw [hr13, reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
                      hr9, hr8, hr7, reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide),
                      reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx10])
              (by rw [hr13, hs12_x12])
              (fun k => by rw [hm13_eq]; exact hm3_tot k)
              (fun j hj hle => by
                rw [hm13_eq]
                have hj0_lt : 64 + 2 * j < MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
                have hj1_lt : 64 + 2 * j + 1 < MAX_ARRAY_LEN := by unfold MAX_ARRAY_LEN; omega
                constructor
                · rw [write_out_preserves_in _ (2 * idx + 1) (64 + 2 * j) _ hout_idx_lt hj0_lt,
                      write_out_preserves_in _ (2 * idx) (64 + 2 * j) _ (by omega) hj0_lt,
                      write_in_preserves_other_in _ e.key.val (64 + 2 * j) _ (by unfold MAX_ARRAY_LEN; omega) hj0_lt (by omega)]
                  exact (hdin j hj (by omega)).1
                · rw [write_out_preserves_in _ (2 * idx + 1) (64 + 2 * j + 1) _ hout_idx_lt hj1_lt,
                      write_out_preserves_in _ (2 * idx) (64 + 2 * j + 1) _ (by omega) hj1_lt,
                      write_in_preserves_other_in _ e.key.val (64 + 2 * j + 1) _ (by unfold MAX_ARRAY_LEN; omega) hj1_lt (by omega)]
                  exact (hdin j hj (by omega)).2)
              (fun j hj => by rw [hm13_eq]; exact hm3_out j hj)
          dsimp only
          have hres_step : applyKeyedChunk curTot (ds.drop idx) =
              ((applyKeyedChunk stepRes.1 (ds.drop (idx + 1))).1,
               stepRes.2 :: (applyKeyedChunk stepRes.1 (ds.drop (idx + 1))).2) := by
            rw [applyKeyedChunk_drop_succ curTot ds idx hidx_lt]
          have happ_eq : prevOut ++ (applyKeyedChunk curTot (ds.drop idx)).2 =
              (prevOut ++ [stepRes.2]) ++ (applyKeyedChunk stepRes.1 (ds.drop (idx + 1))).2 := by
            rw [hres_step]; simp [List.append_assoc]
          refine ⟨13 + str, se,
            stepN_trans (stepN_trans hstep12 (by rw [stepN_cons 0 s12 s13 hs13, stepN_zero])) hrr,
            hpe, hce, hx1e, hx8e,
            fun k => by rw [hres_step]; exact htote k,
            fun j hj => by
              have hj' : j < ((prevOut ++ [stepRes.2]) ++ (applyKeyedChunk stepRes.1 (ds.drop (idx + 1))).2).length := by
                rw [← happ_eq]; exact hj
              have hpair := houte j hj'
              simpa [happ_eq] using hpair, ?_⟩
          rw [hco13, hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1] at hcoe
          obtain ⟨ha, hm, hb, hd⟩ := hcoe
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
    -- Prologue (w0..w4)
    let s0 := initStreamChunkState standardV3Frame candidateWords (List.ofFn st) (flattenKeyedDelta ds)
    obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ :=
      mk_step_reg (by decide) (step_SRLI s0 .x8 .x12 1#6
        (by simp only [s0, initStreamChunkState, standardV3Frame, standardFrame]; exact hc_0))
    have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
    have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
    have hp1_x8 : p1.getReg .x8 = BitVec.ofNat 64 ds.length := by
      rw [reg_eq hr1]
      change BitVec.ushiftRight (BitVec.ofNat 64 (flattenKeyedDelta ds).length) 1 = BitVec.ofNat 64 ds.length
      rw [flattenKeyedDelta_length]; exact chunk_len_shr1 ds.length hds
    obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ :=
      mk_step_reg (by decide) (step_ADDI p1 .x5 .x10 512#12 (by rw [hcd1, hp1]; exact hc_1))
    have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
    have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
    have hp2_x5 : p2.getReg .x5 = IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * 0)) := by
      rw [reg_eq hr2, reg_ne hr1 _ (by decide)]; rfl
    obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ :=
      mk_step_reg (by decide) (step_ADDI p2 .x7 .x16 0#12 (by rw [hcd2, hp2]; exact hc_2))
    have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
    have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
    have hp3_x7 : p3.getReg .x7 = OUT_BASE + BitVec.ofNat 64 (8 * (2 * 0)) := by
      rw [reg_eq hr3, reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl
    obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ :=
      mk_step_reg (by decide) (step_ADDI p3 .x12 .x8 0#12 (by rw [hcd3, hp3]; exact hc_3))
    have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
    have hcd4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
    have hp4_x12 : p4.getReg .x12 = BitVec.ofNat 64 ds.length := by
      rw [reg_eq hr4, reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), hp1_x8, add_zero_imm]
    have hp5_raw := step_BEQ p4 .x12 .x0 56#13 (by rw [hcd4, hp4]; exact hc_4) (by decide) (fun _ => by rw [hp4]; rfl)
    have hstep4 : stepN 4 s0 = some p4 := by
      rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 p2 hp1s, stepN_cons 1 p2 p3 hp2s, stepN_cons 0 p3 p4 hp3s, stepN_zero]
    by_cases hds_empty : ds.length = 0
    · have hds_nil : ds = [] := List.eq_nil_of_length_eq_zero hds_empty
      have heq0 : (p4.getReg .x12 == p4.getReg .x0) = true := by rw [hp4_x12, hds_empty]; rfl
      rw [heq0] at hp5_raw; simp only [↓reduceIte] at hp5_raw
      obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc hp5_raw
      obtain ⟨sf, hre, hpf, hmf, hx10f, hce⟩ := hepi p5 (by rw [hcd5', hcd4]) (by rw [hp5', hp4]; rfl)
        (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl)
        (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), hp1_x8])
      refine ⟨5 + 2, sf, (applyKeyedChunk st ds).1, (applyKeyedChunk st ds).2, 1,
        stepN_trans (stepN_trans hstep4 (by rw [stepN_cons 0 p4 p5 hp4s, stepN_zero])) hre,
        hpf, ?_, by simp [candidateDbspKeyedStream], by simp [runChunkFuel, candidateDbspKeyedStream], trivial, ?_, ?_⟩
      · rw [hce, hco5, hco4, hco3, hco2, hco1]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dbspKeyedAbi, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, s0, initStreamChunkState]
      · funext k
        simp only [dbspKeyedAbi, hmf, hm5', hm4', hm3', hm2', hm1']
        change readDword (initMemWords IN_BASE (List.ofFn st ++ flattenKeyedDelta ds)) (IN_BASE + BitVec.ofNat 64 (8 * k.val)) =
          (applyKeyedChunk st ds).1 k
        rw [hds_nil]
        have hlt64 : k.val < (List.ofFn st ++ flattenKeyedDelta []).length := by
          simp only [flattenKeyedDelta, List.append_nil, List.length_ofFn]; exact k.isLt
        have hle64 : (List.ofFn st ++ flattenKeyedDelta []).length ≤ MAX_ARRAY_LEN := by
          simp only [flattenKeyedDelta, List.append_nil, List.length_ofFn, MAX_ARRAY_LEN]; decide
        rw [readDword_initPureMem _ k.val hlt64 hle64]
        simp only [flattenKeyedDelta, List.append_nil, List.getElem_ofFn, applyKeyedChunk]
      · simp only [dbspKeyedAbi, hx10f, hds_nil, applyKeyedChunk, readKeyedOutPairs]; rfl
    · have hds_pos : 1 ≤ ds.length := by omega
      have hne0 : (p4.getReg .x12 == p4.getReg .x0) = false := by
        rw [hp4_x12, MachineState.getReg_x0]; apply beq_false_of_ne; intro hz
        have htn := congrArg BitVec.toNat hz
        rw [bv64_toNat_ofNat_lt ds.length (by unfold MAX_ARRAY_LEN; omega)] at htn
        have h0 : (0#64 : Word).toNat = 0 := rfl; omega
      rw [hne0] at hp5_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hp5_raw
      obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc hp5_raw
      obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx8d, htotd, houtd, hcod⟩ :=
        hloop ds.length 0 st [] p5 hds_pos (by omega) rfl
          (by rw [hcd5', hcd4]) (by rw [hp5', hp4]; rfl)
          (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl)
          (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), hp2_x5])
          (by rw [hr5, reg_ne hr4 _ (by decide), hp3_x7])
          (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), hp1_x8])
          (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl)
          (by rw [hr5, hp4_x12])
          (fun k => by
            rw [hm5', hm4', hm3', hm2', hm1']
            change readDword (initMemWords IN_BASE (List.ofFn st ++ flattenKeyedDelta ds)) (IN_BASE + BitVec.ofNat 64 (8 * k.val)) = st k
            have hlt : k.val < (List.ofFn st ++ flattenKeyedDelta ds).length := by rw [List.length_append, List.length_ofFn]; have := k.isLt; omega
            rw [readDword_initPureMem _ k.val hlt hlen_all, List.getElem_append_left (by simp [k.isLt]), List.getElem_ofFn])
          (fun j hj _ => by
            rw [hm5', hm4', hm3', hm2', hm1']
            have hlt0 : 64 + 2 * j < (List.ofFn st ++ flattenKeyedDelta ds).length := by
              rw [List.length_append, List.length_ofFn, flattenKeyedDelta_length]; omega
            have hlt1 : 64 + 2 * j + 1 < (List.ofFn st ++ flattenKeyedDelta ds).length := by
              rw [List.length_append, List.length_ofFn, flattenKeyedDelta_length]; omega
            constructor
            · change readDword (initMemWords IN_BASE (List.ofFn st ++ flattenKeyedDelta ds)) (IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * j))) = _
              rw [readDword_initPureMem _ (64 + 2 * j) hlt0 hlen_all, List.getElem_append_right (by simp)]
              simpa [List.length_ofFn] using flattenKeyedDelta_get_key ds j hj
            · change readDword (initMemWords IN_BASE (List.ofFn st ++ flattenKeyedDelta ds)) (IN_BASE + BitVec.ofNat 64 (8 * (64 + 2 * j + 1))) = _
              rw [readDword_initPureMem _ (64 + 2 * j + 1) hlt1 hlen_all,
                  List.getElem_append_right (by rw [List.length_ofFn]; omega)]
              have hsub : 64 + 2 * j + 1 - (List.ofFn st).length = 2 * j + 1 := by rw [List.length_ofFn]; omega
              have hfin := flattenKeyedDelta_get_diff ds j hj
              simpa only [hsub] using hfin)
          (fun j hj => by simp at hj)
      obtain ⟨sf, hre, hpf, hmf, hx10f, hce⟩ := hepi sd hcd hpd hx1d hx8d
      refine ⟨(5 + stl) + 2, sf, (applyKeyedChunk st ds).1, (applyKeyedChunk st ds).2, 1,
        stepN_trans (stepN_trans (stepN_trans hstep4 (by rw [stepN_cons 0 p4 p5 hp4s, stepN_zero])) hrl) hre,
        hpf, ?_, by simp [candidateDbspKeyedStream], by simp [runChunkFuel, candidateDbspKeyedStream], trivial, ?_, ?_⟩
      · rw [hce]; rw [hco5, hco4, hco3, hco2, hco1] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dbspKeyedAbi, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, s0, initStreamChunkState] at ha hm hb hd ⊢ <;> omega
      · funext k
        simp only [dbspKeyedAbi, hmf]
        simpa using htotd k
      · simp only [dbspKeyedAbi, hx10f, readKeyedOutPairs]
        have hx10_tn : (BitVec.ofNat 64 ds.length).toNat = ds.length :=
          bv64_toNat_ofNat_lt ds.length (by unfold MAX_ARRAY_LEN; omega)
        rw [hx10_tn]
        apply List.ext_getElem
        · simp [applyKeyedChunk_out_length]
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range]
          have hpair := houtd j (by simpa using hj2)
          rw [hmf]
          exact Prod.ext (by simpa using hpair.1) (by simpa using hpair.2)

/-- Exact keyed-spec invariant & all 4 `ensure` clauses of `specs/v3/dbsp_running_sum.wrela`
    over non-overflowing signed `I64` buckets (`|totals[k]| ≤ {max_total}`, `|diff| ≤ {max_diff}`). -/
def ValidKeyedTotals (tot : KeyedTotals) : Prop :=
  ∀ k : Fin 64, Int.natAbs (I64.toSignedInt (tot k)) ≤ {max_total}

theorem candidate_v3_dbsp_keyed_spec_ensures (tot : KeyedTotals) (ds : List KeyedDeltaEntry)
    (hds : ds.length ≤ {max_d})
    (hinv : ValidKeyedTotals tot)
    (hdiff : ∀ e ∈ ds, Int.natAbs (I64.toSignedInt e.diff) ≤ {max_diff})
    (hbound : ∀ k : Fin 64, Int.natAbs (I64.toSignedInt (tot k) + keyedIntSum ds k) ≤ {max_total}) :
    let res := applyKeyedChunk tot ds
    ValidKeyedTotals res.1 ∧
    res.2.length = ds.length ∧
    (∀ i (hi : i < ds.length),
      let hi' : i < res.2.length := by rw [applyKeyedChunk_out_length]; exact hi
      (res.2[i]'hi').1 = BitVec.ofNat 64 (ds[i]'hi).key.val ∧
      I64.toSignedInt (res.2[i]'hi').2 =
        I64.toSignedInt (tot (ds[i]'hi).key) + keyedIntSum (ds.take (i + 1)) (ds[i]'hi).key) ∧
    (∀ k : Fin 64,
      I64.toSignedInt (res.1 k) = I64.toSignedInt (tot k) + keyedIntSum ds k) := by
  have hsum_abs : ∀ (xs : List KeyedDeltaEntry) (k : Fin 64),
      (∀ e ∈ xs, Int.natAbs (I64.toSignedInt e.diff) ≤ {max_diff}) →
      Int.natAbs (keyedIntSum xs k) ≤ xs.length * {max_diff} := by
    intro xs k hd
    induction xs with
    | nil => simp [keyedIntSum]
    | cons e es ih =>
      have he := hd e (List.mem_cons_self ..)
      have hes := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      simp only [keyedIntSum, List.length_cons]
      by_cases hke : e.key = k
      · simp only [hke, ↓reduceIte]
        have habs : Int.natAbs (I64.toSignedInt e.diff + keyedIntSum es k) ≤
            Int.natAbs (I64.toSignedInt e.diff) + Int.natAbs (keyedIntSum es k) := Int.natAbs_add_le _ _
        calc Int.natAbs (I64.toSignedInt e.diff + keyedIntSum es k)
            ≤ Int.natAbs (I64.toSignedInt e.diff) + Int.natAbs (keyedIntSum es k) := habs
          _ ≤ {max_diff} + es.length * {max_diff} := Nat.add_le_add he hes
          _ = (es.length + 1) * {max_diff} := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      · simp only [hke, ↓reduceIte, Int.zero_add]
        exact Nat.le_trans hes (Nat.mul_le_mul_right {max_diff} (Nat.le_succ es.length))
  have hadd_toInt : ∀ (w : Word) (s : Int),
      Int.natAbs (I64.toSignedInt w) ≤ {max_total} →
      Int.natAbs s ≤ {max_d} * {max_diff} →
      I64.toSignedInt (w + I64.ofSignedInt s) = I64.toSignedInt w + s := by
    intro w s hw hs
    have hw_eq : w = I64.ofSignedInt (I64.toSignedInt w) := (I64.ofSignedInt_toSignedInt w).symm
    conv => lhs; rw [hw_eq]
    have hsum_eq : I64.ofSignedInt (I64.toSignedInt w) + I64.ofSignedInt s =
        I64.ofSignedInt (I64.toSignedInt w + s) := by
      unfold I64.ofSignedInt; exact (BitVec.ofInt_add (I64.toSignedInt w) s).symm
    rw [hsum_eq]
    apply I64.toSignedInt_ofSignedInt
    exact ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩
  have htot_int : ∀ k : Fin 64,
      I64.toSignedInt ((applyKeyedChunk tot ds).1 k) = I64.toSignedInt (tot k) + keyedIntSum ds k := by
    intro k
    rw [applyKeyedChunk_totals_eq, keyedWordSum_eq_ofSignedInt]
    exact hadd_toInt (tot k) (keyedIntSum ds k) (hinv k)
      (Nat.le_trans (hsum_abs ds k hdiff) (Nat.mul_le_mul_right {max_diff} hds))
  refine ⟨fun k => by rw [htot_int k]; exact hbound k,
          applyKeyedChunk_out_length tot ds, ?_, htot_int⟩
  intro i hi
  obtain ⟨hk, hd⟩ := applyKeyedChunk_out_spec tot ds i hi
  refine ⟨hk, ?_⟩
  rw [hd, keyedWordSum_eq_ofSignedInt]
  have htake_diff : ∀ e ∈ ds.take (i + 1), Int.natAbs (I64.toSignedInt e.diff) ≤ {max_diff} :=
    fun e he => hdiff e (List.mem_of_mem_take he)
  have htake_len : (ds.take (i + 1)).length ≤ {max_d} := by
    rw [List.length_take]; omega
  exact hadd_toInt (tot (ds[i]'hi).key) (keyedIntSum (ds.take (i + 1)) (ds[i]'hi).key)
    (hinv (ds[i]'hi).key)
    (Nat.le_trans (hsum_abs (ds.take (i + 1)) (ds[i]'hi).key htake_diff) (Nat.mul_le_mul_right {max_diff} htake_len))

/-- Immediate DBSP change-proportional & infinite-horizon progress corollaries via `SpecBridge`
    plus `dbsp_incremental_sum_equiv` and `dbspSumStream_productive` from `DataAndStreams`! -/
theorem candidate_v3_dbsp_corollaries (deltas : List Delta)
    (inputs : Nat → {{ ds : List KeyedDeltaEntry // ds.length ≤ {max_d} }}) :
    DBSPCostBound (fun d : Delta => candidateCostBound.totalSteps d.length) {slope} {overhead} ∧
    DBSPCostBound (fun d : Delta => candidateCostBound.totalSteps d.length) {within_slope} {within_const} ∧
    dbspRunIncremental 0 deltas = batchRecomputeSum deltas ∧
    ProductiveStream (dbspSumStream {max_d}) ∧
    (∀ k, ∃ stPrev stNext out specTicks rvSteps s',
      runStreamAt candidateDbspKeyedStream inputs k = some (stNext, out, specTicks) ∧
      specTicks ≤ candidateDbspKeyedStream.chunkBound (inputs k) ∧
      candidateDbspKeyedStream.stateInv stNext ∧
      stepN rvSteps (initStreamChunkState standardV3Frame candidateWords (dbspKeyedAbi.encodeState stPrev) (dbspKeyedAbi.encodeChunk (inputs k))) = some s' ∧
      s'.pc = standardV3Frame.base.haltAddr ∧
      rvSteps ≤ {slope} * dbspKeyedAbi.deltaLen (inputs k) + {overhead} ∧
      dbspKeyedAbi.decodeState s' = stNext ∧
      dbspKeyedAbi.decodeOut s' = out) := by
  have hdbsp := (totalCorrectStream_implies_dbsp_bound candidate_v3_dbsp_total_correct_stream).1
  refine ⟨hdbsp, fun d => Nat.le_trans (hdbsp d) (by omega),
    (dbsp_incremental_sum_equiv deltas).1,
    dbspSumStream_productive {max_d},
    totalCorrectStream_progress candidate_v3_dbsp_total_correct_stream inputs⟩
"""
    return words, cost, sol


def compile_v3_ml_scorer(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    min_len = spec.min_len
    max_len = spec.max_len
    scale = spec.extra.get("scale", 1000)
    slope = spec.budget["linNum"]
    overhead = spec.budget["constVal"]

    # score = 187 + ((640000 + sum(features)) >>> 11) ∈ [187, 812] ⊆ [0, 1000]
    # decision = (score >= 500 ? 1 : 0)
    words = [
        LUI(5, 156),         # 0  (pc+0):  x5 = 156 * 4096 = 638976
        ADDI(5, 5, 1024),    # 1  (pc+4):  x5 = 640000
        # loop (w2, pc+8):
        LD(6, 10, 0),        # 2  (pc+8):  x6 = features[i]
        ADD(5, 5, 6),        # 3  (pc+12): x5 += x6
        ADDI(10, 10, 8),     # 4  (pc+16): ptr += 8
        ADDI(11, 11, -1),    # 5  (pc+20): rem -= 1
        BNE(11, 0, -16),     # 6  (pc+24): if rem != 0 goto loop (w2, pc+8)
        # epilogue (w7, pc+28):
        SRLI(5, 5, 11),      # 7  (pc+28): x5 = (640000 + sum) >>> 11 ∈ [0, 625]
        ADDI(5, 5, 187),     # 8  (pc+32): score = 187 + x5 ∈ [187, 812]
        ADDI(7, 0, 500),     # 9  (pc+36): x7 = 500
        SLTU(6, 5, 7),       # 10 (pc+40): x6 = (score < 500 ? 1 : 0)
        XORI(6, 6, 1),       # 11 (pc+44): decision = (score >= 500 ? 1 : 0)
        SD(16, 5, 0),        # 12 (pc+48): OUT_BASE[0] = score
        SD(16, 6, 8),        # 13 (pc+52): OUT_BASE[1] = decision
        ADDI(10, 5, 0),      # 14 (pc+56): x10 = score
        ADDI(11, 6, 0),      # 15 (pc+60): x11 = decision
        JALR(0, 1, 0),       # 16 (pc+64): ret
    ]
    cost = CostBound.linear(3, 9, 1, 2, 1, 1, 0, 0)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Core.DataAndStreams
import Wrela.Core.HyperProbReflect

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.DataAndStreams
open Wrela.Core.HyperProbReflect

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
{COMMON_PURE_HELPERS}

/-- Exact mathematical signed sum of `Fixed {scale}` feature raw values. -/
def featIntSum : List Word → Int
  | []      => 0
  | w :: ws => I64.toSignedInt w + featIntSum ws

/-- Exact word-level sum matching RV64IM `ADD` accumulation. -/
def featWordSum : List Word → Word
  | []      => 0#64
  | w :: ws => w + featWordSum ws

/-- Pure float-free `Fixed {scale}` reference scorer (`scoreRaw ∈ [187, 812] ⊆ [0, 1000]`). -/
def mlScoreNat (fs : List Word) : Nat :=
  187 + (640000 + featIntSum fs).toNat / 2048

def mlScoreFixed (fs : List Word) : Fixed {scale} :=
  ⟨(mlScoreNat fs : Int)⟩

def mlDecision (fs : List Word) : Word :=
  if 500 ≤ mlScoreNat fs then 1#64 else 0#64

/-- Admissible quantized feature domain: `{min_len} ≤ len ≤ {max_len}` and each feature in `[-10000, 10000]`. -/
def ValidFeatures (fs : List Word) : Prop :=
  {min_len} ≤ fs.length ∧ fs.length ≤ {max_len} ∧
  ∀ w ∈ fs, -10000 ≤ I64.toSignedInt w ∧ I64.toSignedInt w ≤ 10000

private theorem featIntSum_bounds (fs : List Word)
    (hb : ∀ w ∈ fs, -10000 ≤ I64.toSignedInt w ∧ I64.toSignedInt w ≤ 10000) :
    -(10000 * (fs.length : Int)) ≤ featIntSum fs ∧ featIntSum fs ≤ 10000 * (fs.length : Int) := by
  induction fs with
  | nil => simp [featIntSum]
  | cons w ws ih =>
    have hw := hb w (List.mem_cons_self ..)
    have hws := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    simp only [featIntSum, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

private theorem featWordSum_eq_ofSignedInt (fs : List Word) :
    featWordSum fs = I64.ofSignedInt (featIntSum fs) := by
  induction fs with
  | nil => rfl
  | cons w ws ih =>
    simp only [featWordSum, featIntSum, ih]
    have hw : w = I64.ofSignedInt (I64.toSignedInt w) := (I64.ofSignedInt_toSignedInt w).symm
    conv => lhs; rw [hw]
    unfold I64.ofSignedInt
    simp [BitVec.ofInt_add]

private theorem shifted_sum_toNat (fs : List Word) (hv : ValidFeatures fs) :
    (640000#64 + featWordSum fs).toNat = (640000 + featIntSum fs).toNat ∧
    (640000 + featIntSum fs).toNat ≤ 1280000 := by
  have ⟨hlo, hhi⟩ := featIntSum_bounds fs hv.2.2
  have hlen := hv.2.1
  have hnonneg : 0 ≤ 640000 + featIntSum fs := by omega
  have hleMax : 640000 + featIntSum fs ≤ 1280000 := by omega
  have heq : 640000#64 + featWordSum fs = BitVec.ofNat 64 (640000 + featIntSum fs).toNat := by
    rw [featWordSum_eq_ofSignedInt]
    have h640 : (640000#64 : Word) = I64.ofSignedInt 640000 := rfl
    rw [h640]
    unfold I64.ofSignedInt
    rw [← BitVec.ofInt_add]
    have hn : (640000 + featIntSum fs) = ((640000 + featIntSum fs).toNat : Int) := by omega
    rw [hn]; rfl
  rw [heq, BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

private theorem in_valid_dword_zero (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.signExtend 64 0#12) 8 = true := by
  rw [add_zero_imm]; exact inBase_valid_dword k hk

private theorem bv64_add_neg1 (k : Nat) (hk : 1 ≤ k) (hmax : k ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 k + BitVec.signExtend 64 0xfff#12 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hm1 : (BitVec.signExtend 64 0xfff#12).toNat = 2 ^ 64 - 1 := rfl
  rw [BitVec.toNat_add, hm1, bv64_toNat_ofNat_lt k hmax, bv64_toNat_ofNat_lt (k - 1) (by omega)]
  unfold MAX_ARRAY_LEN at hmax; omega

private theorem featWordSum_drop_succ (fs : List Word) (k : Nat) (hk : k < fs.length) :
    featWordSum (fs.drop k) = fs[k]'hk + featWordSum (fs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk]; rfl

/-- Full RV64IM `stepN` soundness proof for `ml_scorer`:
    every valid quantized `Fixed {scale}` input halts within `candidateCostBound`,
    produces calibrated `score ∈ [0, 1000]`, exact `decision ∈ {{0, 1}}` with
    `(decision == 1) ↔ (score ≥ 500)`, and writes `[score, decision]` to `OUT_BASE`. -/
theorem candidate_v3_ml_scorer_correct (fs : List Word) (hv : ValidFeatures fs) :
    candidateCostBound.valid ∧
    candidateWords.length ≤ MAX_V3_CODE_WORDS ∧
    0 ≤ (mlScoreFixed fs).raw ∧ (mlScoreFixed fs).raw ≤ 1000 ∧
    ∃ steps s',
      stepN steps (initPureState candidateWords {{ arrays := [fs], scalars := [] }}) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval fs.length) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (mlScoreNat fs) ∧
      s'.getReg .x11 = mlDecision fs ∧
      (s'.getReg .x11 = 1#64 ↔ 500 ≤ (mlScoreFixed fs).raw) ∧
      readOutWordsAt OUT_BASE s'.mem 2 = [BitVec.ofNat 64 (mlScoreNat fs), mlDecision fs] := by
  have ⟨hsh_tn, hsh_le⟩ := shifted_sum_toNat fs hv
  have hscore_le : mlScoreNat fs ≤ 1000 := by unfold mlScoreNat; omega
  have hmaxA : fs.length ≤ MAX_ARRAY_LEN := by have := hv.2.1; unfold MAX_ARRAY_LEN; omega
  refine ⟨by decide, by decide, by simp [mlScoreFixed], by simp [mlScoreFixed]; omega, ?_⟩
  have hc0  := fetch_at 0  _ (.LUI  .x5 156#20) rfl rfl (by decide)
  have hc1  := fetch_at 1  _ (.ADDI .x5 .x5 1024#12) rfl rfl (by decide)
  have hc2  := fetch_at 2  _ (.LD   .x6 .x10 0#12) rfl rfl (by decide)
  have hc3  := fetch_at 3  _ (.ADD  .x5 .x5 .x6) rfl rfl (by decide)
  have hc4  := fetch_at 4  _ (.ADDI .x10 .x10 8#12) rfl rfl (by decide)
  have hc5  := fetch_at 5  _ (.ADDI .x11 .x11 0xfff#12) rfl rfl (by decide)
  have hc6  := fetch_at 6  _ (.BNE  .x11 .x0 (BitVec.ofNat 13 (8192 - 16))) rfl rfl (by decide)
  have hc7  := fetch_at 7  _ (.SRLI .x5 .x5 11#6) rfl rfl (by decide)
  have hc8  := fetch_at 8  _ (.ADDI .x5 .x5 187#12) rfl rfl (by decide)
  have hc9  := fetch_at 9  _ (.ADDI .x7 .x0 500#12) rfl rfl (by decide)
  have hc10 := fetch_at 10 _ (.SLTU .x6 .x5 .x7) rfl rfl (by decide)
  have hc11 := fetch_at 11 _ (.XORI .x6 .x6 1#12) rfl rfl (by decide)
  have hc12 := fetch_at 12 _ (.SD   .x16 .x5 0#12) rfl rfl (by decide)
  have hc13 := fetch_at 13 _ (.SD   .x16 .x6 8#12) rfl rfl (by decide)
  have hc14 := fetch_at 14 _ (.ADDI .x10 .x5 0#12) rfl rfl (by decide)
  have hc15 := fetch_at 15 _ (.ADDI .x11 .x6 0#12) rfl rfl (by decide)
  have hc16 := fetch_at 16 _ (.JALR .x0 .x1 0#12) rfl rfl (by decide)
  have hloop : ∀ (rem idx : Nat) (acc : Word) (s : MachineState),
      1 ≤ rem → idx + rem = fs.length →
      s.code = loadWords CODE_BASE candidateWords →
      s.mem = initMemWords IN_BASE fs →
      s.pc = CODE_BASE + 8#64 →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x5 = acc →
      s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * idx) →
      s.getReg .x11 = BitVec.ofNat 64 rem →
      s.getReg .x16 = OUT_BASE →
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.pc = CODE_BASE + 28#64 ∧
        s'.code = loadWords CODE_BASE candidateWords ∧
        s'.getReg .x1 = HALT_ADDR ∧
        s'.getReg .x5 = acc + featWordSum (fs.drop idx) ∧
        s'.getReg .x16 = OUT_BASE ∧
        s'.cost.le (s.cost + {{ alu := 3 * rem, mem := rem, branch := rem, mulDiv := 0 }}) := by
    intro rem
    induction rem with
    | zero => intro _ _ _ h; omega
    | succ r ih =>
      intro idx acc s _ hsum hsc hsm hpc hx1 hx5 hx10 hx11 hx16
      have hidx_lt : idx < fs.length := by omega
      have hidx_max : idx < MAX_ARRAY_LEN := by omega
      obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ :=
        mk_step_reg (by decide) (step_LD s .x6 .x10 0#12 (by rw [hsc, hpc]; exact hc2)
          (by rw [hx10]; exact in_valid_dword_zero idx hidx_max))
      have hp1 : s1.pc = CODE_BASE + 12#64 := by rw [hp1', hpc]; rfl
      have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
      have hs1_x6 : s1.getReg .x6 = fs[idx]'hidx_lt := by
        rw [reg_eq hr1, hsm, hx10, add_zero_imm]; exact readDword_initPureMem fs idx hidx_lt hmaxA
      obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
        mk_step_reg (by decide) (step_ADD s1 .x5 .x5 .x6 (by rw [hcd1, hp1]; exact hc3))
      have hp2 : s2.pc = CODE_BASE + 16#64 := by rw [hp2', hp1]; rfl
      have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
      have hs2_x5 : s2.getReg .x5 = acc + fs[idx]'hidx_lt := by
        rw [reg_eq hr2, reg_ne hr1 _ (by decide), hx5, hs1_x6]
      obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ :=
        mk_step_reg (by decide) (step_ADDI s2 .x10 .x10 8#12 (by rw [hcd2, hp2]; exact hc4))
      have hp3 : s3.pc = CODE_BASE + 20#64 := by rw [hp3', hp2]; rfl
      have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
      have hs3_x10 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (idx + 1)) := by
        rw [reg_eq hr3, reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx10]
        exact ptr_add8 idx hidx_max
      obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
        mk_step_reg (by decide) (step_ADDI s3 .x11 .x11 0xfff#12 (by rw [hcd3, hp3]; exact hc5))
      have hp4 : s4.pc = CODE_BASE + 24#64 := by rw [hp4', hp3]; rfl
      have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
      have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 r := by
        rw [reg_eq hr4, reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx11]
        exact bv64_add_neg1 (r + 1) (by omega) (by omega)
      have hs5_raw := step_BNE s4 .x11 .x0 (BitVec.ofNat 13 (8192 - 16))
        (by rw [hcd4, hp4]; exact hc6) (by decide) (fun _ => by rw [hp4]; rfl)
      cases r with
      | zero =>
        have hne_f : (s4.getReg .x11 != s4.getReg .x0) = false := by rw [hs4_x11]; rfl
        rw [hne_f] at hs5_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_raw
        obtain ⟨s5, hs5, hp5', hcd5', _, hco5, hr5⟩ := mk_step_pc hs5_raw
        have hdrop_nil : fs.drop (idx + 1) = [] := List.drop_of_length_le (by omega)
        refine ⟨5, s5,
          by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero],
          by rw [hp5', hp4]; rfl, by rw [hcd5', hcd4],
          by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx1],
          by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), hs2_x5, featWordSum_drop_succ fs idx hidx_lt, hdrop_nil]; simp [featWordSum],
          by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx16], ?_⟩
        rw [hco5, hco4, hco3, hco2, hco1]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
      | succ r' =>
        have hne_t : (s4.getReg .x11 != s4.getReg .x0) = true := by
          rw [hs4_x11, MachineState.getReg_x0, bne_iff_ne]
          intro hz; have htn := congrArg BitVec.toNat hz
          rw [bv64_toNat_ofNat_lt (r' + 1) (by omega)] at htn
          have h0 : (0#64 : Word).toNat = 0 := rfl; omega
        rw [hne_t] at hs5_raw; simp only [↓reduceIte] at hs5_raw
        obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc hs5_raw
        obtain ⟨str, se, hrr, hpe, hce, hx1e, hx5e, hx16e, hcoe⟩ :=
          ih (idx + 1) (acc + fs[idx]'hidx_lt) s5 (by omega) (by omega)
            (by rw [hcd5', hcd4]) (by rw [hm5', hm4', hm3', hm2', hm1', hsm])
            (by rw [hp5', hp4]; rfl)
            (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx1])
            (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), hs2_x5])
            (by rw [hr5, reg_ne hr4 _ (by decide), hs3_x10])
            (by rw [hr5, hs4_x11])
            (by rw [hr5, reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hx16])
        refine ⟨5 + str, se,
          stepN_trans (by rw [stepN_cons 4 s s1 hs1, stepN_cons 3 s1 s2 hs2, stepN_cons 2 s2 s3 hs3, stepN_cons 1 s3 s4 hs4, stepN_cons 0 s4 s5 hs5, stepN_zero]) hrr,
          hpe, hce, hx1e, by rw [hx5e, featWordSum_drop_succ fs idx hidx_lt, BitVec.add_assoc], hx16e, ?_⟩
        rw [hco5, hco4, hco3, hco2, hco1] at hcoe
        obtain ⟨ha, hm, hb, hd⟩ := hcoe
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
  let s0 := initPureState candidateWords {{ arrays := [fs], scalars := [] }}
  obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ :=
    mk_step_reg (by decide) (step_LUI s0 .x5 156#20 (by simp only [s0, initPureState_code, initPureState_pc]; exact hc0))
  have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
  have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
  obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADDI p1 .x5 .x5 1024#12 (by rw [hcd1, hp1]; exact hc1))
  have hp2_x5 : p2.getReg .x5 = 640000#64 := by rw [reg_eq hr2, reg_eq hr1]; rfl
  obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx5d, hx16d, hcod⟩ :=
    hloop fs.length 0 640000#64 p2 hv.1 (by omega) (by rw [hcd2', hcd1]) (by rw [hm2', hm1']; simp [s0])
      (by rw [hp2', hp1]; rfl) (by rw [reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl)
      hp2_x5 (by rw [reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; simp [s0])
      (by rw [reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; simp [s0, pureMetaArgs])
      (by rw [reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide)]; rfl)
  -- Epilogue (w7..w16)
  obtain ⟨e1, he1, hep1', hecd1', _, heco1, her1⟩ :=
    mk_step_reg (by decide) (step_SRLI sd .x5 .x5 11#6 (by rw [hcd, hpd]; exact hc7))
  have hep1 : e1.pc = CODE_BASE + 32#64 := by rw [hep1', hpd]; rfl
  have hecd1 : e1.code = loadWords CODE_BASE candidateWords := by rw [hecd1', hcd]
  have he1_x5 : e1.getReg .x5 = BitVec.ofNat 64 ((640000 + featIntSum fs).toNat / 2048) := by
    rw [reg_eq her1]; simp only [List.drop_zero] at hx5d; rw [hx5d]
    apply BitVec.eq_of_toNat_eq
    change ((640000#64 + featWordSum fs) >>> 11).toNat = _
    rw [BitVec.toNat_ushiftRight, hsh_tn, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  obtain ⟨e2, he2, hep2', hecd2', _, heco2, her2⟩ :=
    mk_step_reg (by decide) (step_ADDI e1 .x5 .x5 187#12 (by rw [hecd1, hep1]; exact hc8))
  have hep2 : e2.pc = CODE_BASE + 36#64 := by rw [hep2', hep1]; rfl
  have hecd2 : e2.code = loadWords CODE_BASE candidateWords := by rw [hecd2', hecd1]
  have he2_x5 : e2.getReg .x5 = BitVec.ofNat 64 (mlScoreNat fs) := by
    rw [reg_eq her2, he1_x5]
    apply BitVec.eq_of_toNat_eq
    have h187 : (BitVec.signExtend 64 187#12).toNat = 187 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h187, BitVec.toNat_ofNat]
    unfold mlScoreNat
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨e3, he3, hep3', hecd3', _, heco3, her3⟩ :=
    mk_step_reg (by decide) (step_ADDI e2 .x7 .x0 500#12 (by rw [hecd2, hep2]; exact hc9))
  have hep3 : e3.pc = CODE_BASE + 40#64 := by rw [hep3', hep2]; rfl
  have hecd3 : e3.code = loadWords CODE_BASE candidateWords := by rw [hecd3', hecd2]
  obtain ⟨e4, he4, hep4', hecd4', _, heco4, her4⟩ :=
    mk_step_reg (by decide) (step_SLTU e3 .x6 .x5 .x7 (by rw [hecd3, hep3]; exact hc10))
  have hep4 : e4.pc = CODE_BASE + 44#64 := by rw [hep4', hep3]; rfl
  have hecd4 : e4.code = loadWords CODE_BASE candidateWords := by rw [hecd4', hecd3]
  obtain ⟨e5, he5, hep5', hecd5', _, heco5, her5⟩ :=
    mk_step_reg (by decide) (step_XORI e4 .x6 .x6 1#12 (by rw [hecd4, hep4]; exact hc11))
  have hep5 : e5.pc = CODE_BASE + 48#64 := by rw [hep5', hep4]; rfl
  have hecd5 : e5.code = loadWords CODE_BASE candidateWords := by rw [hecd5', hecd4]
  have he5_x6 : e5.getReg .x6 = mlDecision fs := by
    rw [reg_eq her5, reg_eq her4, reg_ne her3 _ (by decide), he2_x5, reg_eq her3]
    have h500 : (e2.getReg .x0 + BitVec.signExtend 64 500#12) = 500#64 := rfl
    rw [h500]
    unfold BitVec.ult mlDecision
    have htn : (BitVec.ofNat 64 (mlScoreNat fs)).toNat = mlScoreNat fs := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h500n : (500#64 : Word).toNat = 500 := rfl
    rw [htn, h500n]
    by_cases hge : 500 ≤ mlScoreNat fs
    · have hnotlt : ¬ (mlScoreNat fs < 500) := by omega
      simp [hge, hnotlt]
    · have hlt : mlScoreNat fs < 500 := by omega
      simp [hge, hlt]
  have he5_x16 : e5.getReg .x16 = OUT_BASE := by
    rw [reg_ne her5 _ (by decide), reg_ne her4 _ (by decide), reg_ne her3 _ (by decide), reg_ne her2 _ (by decide), reg_ne her1 _ (by decide), hx16d]
  have he5_x5 : e5.getReg .x5 = BitVec.ofNat 64 (mlScoreNat fs) := by
    rw [reg_ne her5 _ (by decide), reg_ne her4 _ (by decide), reg_ne her3 _ (by decide), he2_x5]
  obtain ⟨e6, he6, hep6', hecd6', hem6', heco6, her6⟩ :=
    mk_step_mem (step_SD e5 .x16 .x5 0#12 (by rw [hecd5, hep5]; exact hc12) (by rw [he5_x16]; decide))
  have hep6 : e6.pc = CODE_BASE + 52#64 := by rw [hep6', hep5]; rfl
  have hecd6 : e6.code = loadWords CODE_BASE candidateWords := by rw [hecd6', hecd5]
  obtain ⟨e7, he7, hep7', hecd7', hem7', heco7, her7⟩ :=
    mk_step_mem (step_SD e6 .x16 .x6 8#12 (by rw [hecd6, hep6]; exact hc13) (by rw [her6, he5_x16]; decide))
  have hep7 : e7.pc = CODE_BASE + 56#64 := by rw [hep7', hep6]; rfl
  have hecd7 : e7.code = loadWords CODE_BASE candidateWords := by rw [hecd7', hecd6]
  obtain ⟨e8, he8, hep8', hecd8', hem8', heco8, her8⟩ :=
    mk_step_reg (by decide) (step_ADDI e7 .x10 .x5 0#12 (by rw [hecd7, hep7]; exact hc14))
  have hep8 : e8.pc = CODE_BASE + 60#64 := by rw [hep8', hep7]; rfl
  have hecd8 : e8.code = loadWords CODE_BASE candidateWords := by rw [hecd8', hecd7]
  obtain ⟨e9, he9, hep9', hecd9', hem9', heco9, her9⟩ :=
    mk_step_reg (by decide) (step_ADDI e8 .x11 .x6 0#12 (by rw [hecd8, hep8]; exact hc15))
  have hep9 : e9.pc = CODE_BASE + 64#64 := by rw [hep9', hep8]; rfl
  have he9_x1 : e9.getReg .x1 = HALT_ADDR := by
    rw [reg_ne her9 _ (by decide), reg_ne her8 _ (by decide), her7, her6,
        reg_ne her5 _ (by decide), reg_ne her4 _ (by decide), reg_ne her3 _ (by decide),
        reg_ne her2 _ (by decide), reg_ne her1 _ (by decide), hx1d]
  have he10_raw := step_JALR e9 .x0 .x1 0#12 (by rw [hecd9', hecd8, hep9]; exact hc16) (by rw [he9_x1]; rfl)
  simp only [MachineState.setReg_x0] at he10_raw
  obtain ⟨e10, he10, hep10', _, hem10', heco10, her10⟩ := mk_step_pc he10_raw
  have hx10_fin : e10.getReg .x10 = BitVec.ofNat 64 (mlScoreNat fs) := by
    rw [her10, reg_ne her9 _ (by decide), reg_eq her8, her7, her6, he5_x5, add_zero_imm]
  have hx11_fin : e10.getReg .x11 = mlDecision fs := by
    rw [her10, reg_eq her9, reg_ne her8 _ (by decide), her7, her6, he5_x6, add_zero_imm]
  refine ⟨(2 + stl) + 10, e10,
    stepN_trans (stepN_trans (by rw [stepN_cons 1 s0 p1 hp0, stepN_cons 0 p1 p2 hp1s, stepN_zero]) hrl)
      (by rw [stepN_cons 9 sd e1 he1, stepN_cons 8 e1 e2 he2, stepN_cons 7 e2 e3 he3, stepN_cons 6 e3 e4 he4,
              stepN_cons 5 e4 e5 he5, stepN_cons 4 e5 e6 he6, stepN_cons 3 e6 e7 he7, stepN_cons 2 e7 e8 he8,
              stepN_cons 1 e8 e9 he9, stepN_cons 0 e9 e10 he10, stepN_zero]),
    by rw [hep10', he9_x1]; rfl, ?_, hx10_fin, hx11_fin, ?_, ?_⟩
  · rw [heco10, heco9, heco8, heco7, heco6, heco5, heco4, heco3, heco2, heco1]
    rw [hco2, hco1] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, s0] at ha hm hb hd ⊢ <;> omega
  · rw [hx11_fin]; unfold mlDecision mlScoreFixed
    by_cases hge : 500 ≤ mlScoreNat fs
    · simp [hge]; omega
    · simp [hge]; omega
  · have hmem : e10.mem = writeDword (writeDword e5.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (BitVec.ofNat 64 (mlScoreNat fs)))
        (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (mlDecision fs) := by
      rw [hem10', hem9', hem8', hem7', hem6', her6, her6, he5_x16, he5_x5, he5_x6]; rfl
    change [readDword e10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
            readDword e10.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1))] = _
    rw [hmem, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
        readDword_writeDword_same, readDword_writeDword_same]

/-- L1 feature perturbation distance (`Σ |f1[i] - f2[i]|`). -/
def featL1Dist : List Word → List Word → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (I64.toSignedInt a - I64.toSignedInt b).natAbs + featL1Dist as bs

private theorem featIntSum_diff_le_l1 (f1 f2 : List Word) (hlen : f1.length = f2.length) :
    (featIntSum f1 - featIntSum f2).natAbs ≤ featL1Dist f1 f2 := by
  induction f1 generalizing f2 with
  | nil => cases f2 <;> simp [featIntSum, featL1Dist] at hlen ⊢
  | cons a as ih =>
    cases f2 with
    | nil => simp at hlen
    | cons b bs =>
      have hih := ih bs (by simpa using hlen)
      simp only [featIntSum, featL1Dist]; omega

/-- **Core #6 2-Run Hyperproperty (`LipschitzStable` from `Wrela.Core.HyperProbReflect`):**
    exact `L = 1` Lipschitz stability in L1 feature distance AND the exact `specs/v3/ml_scorer.wrela`
    perturbation bound: `|f1[i] - f2[i]| ≤ 10 → |score(f1) - score(f2)| ≤ 50`! -/
theorem candidate_v3_ml_scorer_lipschitz :
    LipschitzStable
      (fun (a b : {{ fs : List Word // ValidFeatures fs }}) =>
        if a.val.length = b.val.length then featL1Dist a.val b.val else 1000)
      (fun (s1 s2 : Fixed {scale}) => (s1.raw - s2.raw).natAbs)
      1
      (fun x => mlScoreFixed x.val) ∧
    ∀ f1 f2 : List Word, ValidFeatures f1 → ValidFeatures f2 →
      f1.length = f2.length →
      (∀ i (h1 : i < f1.length) (h2 : i < f2.length),
        (I64.toSignedInt (f1[i]'h1) - I64.toSignedInt (f2[i]'h2)).natAbs ≤ 10) →
      ((mlScoreFixed f1).raw - (mlScoreFixed f2).raw).natAbs ≤ 50 := by
  have hscore_diff : ∀ f1 f2 : List Word, ValidFeatures f1 → ValidFeatures f2 →
      f1.length = f2.length →
      ((mlScoreFixed f1).raw - (mlScoreFixed f2).raw).natAbs ≤ featL1Dist f1 f2 := by
    intro f1 f2 hv1 hv2 hlen
    have ⟨_, hle1⟩ := shifted_sum_toNat f1 hv1
    have ⟨_, hle2⟩ := shifted_sum_toNat f2 hv2
    have h1 := featIntSum_bounds f1 hv1.2.2
    have h2 := featIntSum_bounds f2 hv2.2.2
    have hdl := featIntSum_diff_le_l1 f1 f2 hlen
    have hl1 := hv1.2.1; have hl2 := hv2.2.1
    unfold mlScoreFixed mlScoreNat; dsimp only
    omega
  constructor
  · intro a b
    by_cases hlen : a.val.length = b.val.length
    · simp only [hlen, ↓reduceIte, Nat.one_mul]
      exact hscore_diff a.val b.val a.property b.property hlen
    · simp only [hlen, ↓reduceIte, Nat.one_mul]
      have ⟨_, hle1⟩ := shifted_sum_toNat a.val a.property
      have ⟨_, hle2⟩ := shifted_sum_toNat b.val b.property
      unfold mlScoreFixed mlScoreNat; dsimp only; omega
  · intro f1 f2 hv1 hv2 hlen hpt
    have hl1_le : ∀ xs ys : List Word, xs.length = ys.length →
        (∀ i (h1 : i < xs.length) (h2 : i < ys.length),
          (I64.toSignedInt (xs[i]'h1) - I64.toSignedInt (ys[i]'h2)).natAbs ≤ 10) →
        featL1Dist xs ys ≤ 10 * xs.length := by
      intro xs; induction xs with
      | nil => intro ys h _; cases ys <;> simp [featL1Dist] at h ⊢
      | cons a as ih =>
        intro ys h hp
        cases ys with
        | nil => simp at h
        | cons b bs =>
          have h0 := hp 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          have hrest := ih bs (by simpa using h) (fun i h1 h2 => by
            have := hp (i + 1) (by simp; omega) (by simp; omega)
            simpa using this)
          simp only [featL1Dist, List.length_cons] at h0 ⊢; omega
    have hd := hl1_le f1 f2 hlen hpt
    have h1 := featIntSum_bounds f1 hv1.2.2
    have h2 := featIntSum_bounds f2 hv2.2.2
    have hdl := featIntSum_diff_le_l1 f1 f2 hlen
    have hl1 := hv1.2.1; have hl2 := hv2.2.1
    unfold mlScoreFixed mlScoreNat; dsimp only
    omega

theorem candidate_v3_within_budget :
    candidateCostBound.valid ∧
    ∀ n, {min_len} ≤ n → n ≤ {max_len} →
      candidateCostBound.totalSteps n ≤ {slope} * n + {overhead} := by
  refine ⟨by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    candidateCostBound, ceilDiv_one]
  omega
"""
    return words, cost, sol


def compile_v3_online_bandit(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    arms = spec.extra.get("arms", 4)
    min_w = spec.extra.get("min_weight", -10000)
    max_w = spec.extra.get("max_weight", 10000)
    step_cap = spec.extra.get("step_cap", 100)
    max_pulls = spec.extra.get("max_pulls", 1_000_000_000)
    scale = spec.extra.get("scale", 1000)
    budget_const = spec.budget["constVal"]
    if arms != 4 or min_w != -10000 or max_w != 10000 or step_cap != 100 or max_pulls != 1_000_000_000:
        raise RuntimeError(
            f"compile_v3_online_bandit expects arms=4, min_w=-10000, max_w=10000, step_cap=100, max_pulls=1000000000; "
            f"got arms={arms}, min_w={min_w}, max_w={max_w}, step_cap={step_cap}, max_pulls={max_pulls}"
        )

    # 9-word durable state: [w0, w1, w2, w3, p0, p1, p2, p3, total_pulls]
    # cmd 0: select(a0=ctx_id) -> genuine branchless signed argmax over weights[0..3]
    # cmd 1: observe(a0=arm, a1=reward) -> exact DIV 10 + branchless clamped step ∈ [-100, 100]
    #        + branchless clamped weight ∈ [-10000, 10000] + pulls[arm]+=1 + total_pulls+=1
    # other: reject(status=1) preserving all 9 durable state words
    a = _V3SymAsm()
    # Unrolled 9-word state copy IN_BASE[0..8] -> OUT_BASE[0..8] (keeping w0..w3 in x6,x8,x9,x18 and total_pulls in x5)
    a.emit("LD", 6, 10, 0);   a.emit("SD", 16, 6, 0)     # 0, 1:   w0
    a.emit("LD", 8, 10, 8);   a.emit("SD", 16, 8, 8)     # 2, 3:   w1
    a.emit("LD", 9, 10, 16);  a.emit("SD", 16, 9, 16)    # 4, 5:   w2
    a.emit("LD", 18, 10, 24); a.emit("SD", 16, 18, 24)   # 6, 7:   w3
    a.emit("LD", 28, 10, 32); a.emit("SD", 16, 28, 32)   # 8, 9:   pulls[0]
    a.emit("LD", 28, 10, 40); a.emit("SD", 16, 28, 40)   # 10, 11: pulls[1]
    a.emit("LD", 28, 10, 48); a.emit("SD", 16, 28, 48)   # 12, 13: pulls[2]
    a.emit("LD", 28, 10, 56); a.emit("SD", 16, 28, 56)   # 14, 15: pulls[3]
    a.emit("LD", 5, 10, 64);  a.emit("SD", 16, 5, 64)    # 16, 17: total_pulls
    a.emit("LUI", 7, 244141)                             # 18: x7 = 244141 * 4096 = 1_000_001_536
    a.emit("ADDI", 7, 7, -1536)                          # 19: x7 = 1_000_000_000 = max_pulls
    i_disp = a.emit("BNE", 12, 0, "chk_obs")             # 20: dispatch cmd == 0

    # === cmd 0: select(a0=ctx_id) — branchless signed argmax over [w0, w1, w2, w3] ===
    a.emit("BEQ", 13, 0, "rej")                          # 21: require ctx_id > 0
    a.emit("BGEU", 5, 7, "rej")                          # 22: require total_pulls < max_pulls
    a.emit("ADDI", 11, 0, 0)                             # 23: best_i = 0, best_w = x6 (= w0)

    def emit_argmax_step(cand_reg: int, arm_idx: int) -> int:
        start = a.emit("SLT", 28, 6, cand_reg)           # x28 = (best_w <_s cand ? 1 : 0)
        a.emit("SUB", 28, 0, 28)                         # x28 = mask
        a.emit("XORI", 29, 28, -1)                       # x29 = ~mask
        a.emit("AND", 30, cand_reg, 28)
        a.emit("AND", 6, 6, 29)
        a.emit("OR", 6, 6, 30)                           # best_w = max_s(best_w, cand)
        a.emit("ADDI", 31, 0, arm_idx)
        a.emit("AND", 30, 31, 28)
        a.emit("AND", 11, 11, 29)
        a.emit("OR", 11, 11, 30)                         # best_i = (cand >_s best_w ? arm_idx : best_i)
        return start

    i_am1 = emit_argmax_step(8, 1)                       # 24..33: arm 1
    i_am2 = emit_argmax_step(9, 2)                       # 34..43: arm 2
    i_am3 = emit_argmax_step(18, 3)                      # 44..53: arm 3
    i_sel_ret = a.emit("ADDI", 10, 0, 0)                 # 54: status = ok (0)
    a.emit("ADDI", 12, 0, 0)                             # 55: effects = 0
    a.emit("JALR", 0, 1, 0)                              # 56: ret

    # === cmd 1: observe(a0=arm, a1=reward) ===
    i_obs = a.label("chk_obs")
    a.emit("ADDI", 28, 0, 1)
    a.emit("BNE", 12, 28, "rej")                         # require cmd == 1
    a.emit("ADDI", 28, 0, 4)
    a.emit("BGEU", 13, 28, "rej")                        # require arm < 4
    a.emit("ADDI", 28, 0, 1001)
    a.emit("BGEU", 14, 28, "rej")                        # require 0 <= reward <= 1000
    a.emit("BGEU", 5, 7, "rej")                          # require total_pulls < max_pulls
    a.emit("SLLI", 28, 13, 3)                            # 8 * arm
    a.emit("ADD", 29, 16, 28)                            # x29 = OUT_BASE + 8 * arm
    a.emit("LD", 6, 29, 0)                               # x6  = weights[arm]
    a.emit("SUB", 30, 14, 6)                             # x30 = reward - weights[arm]
    a.emit("ADDI", 31, 0, 10)                            # x31 = 10
    a.emit("DIV", 30, 30, 31)                            # x30 = (reward - weights[arm]) / 10 (signed tdiv)

    def emit_clamp_sym_x30() -> int:
        # Clamps x30 to [-x31, x31] using x28, x27, x26 as scratch (13 ALU steps, branchless)
        start = a.emit("SLT", 28, 31, 30)                # x28 = (hi <_s x30 ? 1 : 0)
        a.emit("SUB", 28, 0, 28)                         # mask
        a.emit("XORI", 27, 28, -1)                       # ~mask
        a.emit("AND", 26, 31, 28)
        a.emit("AND", 30, 30, 27)
        a.emit("OR", 30, 30, 26)                         # x30 = min_s(x30, hi)
        a.emit("SUB", 31, 0, 31)                         # x31 = -hi = lo
        a.emit("SLT", 28, 30, 31)                        # x28 = (x30 <_s lo ? 1 : 0)
        a.emit("SUB", 28, 0, 28)                         # mask
        a.emit("XORI", 27, 28, -1)                       # ~mask
        a.emit("AND", 26, 31, 28)
        a.emit("AND", 30, 30, 27)
        a.emit("OR", 30, 30, 26)                         # x30 = max_s(min_s(x30, hi), lo)
        return start

    i_sc_ld = a.emit("ADDI", 31, 0, 100)                 # x31 = step_cap = 100
    i_cl1 = emit_clamp_sym_x30()                         # step = clamp(q, -100, 100)
    i_wadd = a.emit("ADD", 30, 6, 30)                    # x30 = weights[arm] + step
    a.emit("LUI", 31, 2)                                 # x31 = 8192
    a.emit("ADDI", 31, 31, 1808)                         # x31 = 10000 = max_weight
    i_cl2 = emit_clamp_sym_x30()                         # w' = clamp(w + step, -10000, 10000)
    i_obs_st = a.emit("SD", 29, 30, 0)                   # OUT_BASE[arm] = w'
    a.emit("LD", 28, 29, 32)                             # pulls[arm]
    a.emit("ADDI", 28, 28, 1)
    a.emit("SD", 29, 28, 32)                             # OUT_BASE[arm + 4] = pulls[arm] + 1
    a.emit("ADDI", 5, 5, 1)
    a.emit("SD", 16, 5, 64)                              # OUT_BASE[8] = total_pulls + 1
    a.emit("ADDI", 10, 0, 0)                             # status = ok (0)
    a.emit("ADDI", 11, 30, 0)                            # reply = w'
    a.emit("ADDI", 12, 0, 0)                             # effects = 0
    a.emit("JALR", 0, 1, 0)                              # ret

    # === reject ===
    i_rej = a.label("rej")
    a.emit("ADDI", 10, 0, 1)
    a.emit("ADDI", 11, 0, 0)
    a.emit("ADDI", 12, 0, 0)
    a.emit("JALR", 0, 1, 0)

    words, leans = a.resolve()
    # Worst case (observe): alu=44, mem=23, branch=6, mulDiv=1 (74 steps <= 81 <= 256!)
    cost = CostBound.linear(0, 48, 0, 24, 0, 8, 0, 1)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    fetch_block = _V3SymAsm.emit_fetch_lemmas(leans, include_fetch_at=False)

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Core.DataAndStreams
import Wrela.Core.HyperProbReflect

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.DataAndStreams
open Wrela.Core.HyperProbReflect

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
{COMMON_PURE_HELPERS}
{fetch_block}
private theorem step_DIV (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.DIV rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost {{ mulDiv := 1 }}) := by
  rw [step_encode s (.DIV rd rs1 rs2) h trivial]; rfl

/-- Float-free `Fixed {scale}` online bandit durable state (4 arms). -/
structure BanditState where
  weights    : Fin {arms} → Fixed {scale}
  pulls      : Fin {arms} → Nat
  totalPulls : Nat

def BanditState.init : BanditState where
  weights    := fun _ => Fixed.zero
  pulls      := fun _ => 0
  totalPulls := 0

/-- All 3 durable safety invariants of `specs/v3/online_bandit.wrela`:
    1. Every arm weight stays within `[min_weight, max_weight]` (`[{min_w}, {max_w}]`)
    2. Pull conservation: `total_pulls == sum(pulls)`
    3. `total_pulls ≤ max_pulls` (`{max_pulls}`). -/
def BanditInv (st : BanditState) : Prop :=
  (∀ a : Fin {arms}, ({min_w} : Int) ≤ (st.weights a).raw ∧ (st.weights a).raw ≤ {max_w}) ∧
  st.totalPulls = st.pulls ⟨0, by decide⟩ + st.pulls ⟨1, by decide⟩ + st.pulls ⟨2, by decide⟩ + st.pulls ⟨3, by decide⟩ ∧
  st.totalPulls ≤ {max_pulls}

/-- Canonical 9-word ABI layout `[w0, w1, w2, w3, p0, p1, p2, p3, total_pulls]`. -/
def encodeBanditState (st : BanditState) : List Word :=
  [I64.ofSignedInt (st.weights ⟨0, by decide⟩).raw,
   I64.ofSignedInt (st.weights ⟨1, by decide⟩).raw,
   I64.ofSignedInt (st.weights ⟨2, by decide⟩).raw,
   I64.ofSignedInt (st.weights ⟨3, by decide⟩).raw,
   BitVec.ofNat 64 (st.pulls ⟨0, by decide⟩),
   BitVec.ofNat 64 (st.pulls ⟨1, by decide⟩),
   BitVec.ofNat 64 (st.pulls ⟨2, by decide⟩),
   BitVec.ofNat 64 (st.pulls ⟨3, by decide⟩),
   BitVec.ofNat 64 st.totalPulls]

/-- Integer clamp helper matching the branchless RV64IM clamp sequence in `candidateWords`. -/
def clampInt (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

private theorem clampInt_bounds (x lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clampInt x lo hi ∧ clampInt x lo hi ≤ hi := by
  unfold clampInt
  split
  · omega
  · split <;> omega

/-- Genuine 4-arm signed argmax over current durable weights (smallest-index tie-break). -/
def banditArgmaxStep (bw : Word) (bi : Word) (cand : Word) (armIdx : Word) : Word × Word :=
  if BitVec.slt bw cand then (cand, armIdx) else (bw, bi)

def banditArgmax4Word (w0 w1 w2 w3 : Word) : Word × Word :=
  let p1 := banditArgmaxStep w0 0#64 w1 1#64
  let p2 := banditArgmaxStep p1.1 p1.2 w2 2#64
  banditArgmaxStep p2.1 p2.2 w3 3#64

def banditArgmax4 (weights : Fin 4 → Fixed {scale}) : Fin 4 :=
  let w0 := (weights ⟨0, by decide⟩).raw
  let w1 := (weights ⟨1, by decide⟩).raw
  let w2 := (weights ⟨2, by decide⟩).raw
  let w3 := (weights ⟨3, by decide⟩).raw
  let (bw1, bi1) : Int × Fin 4 := if w0 < w1 then (w1, ⟨1, by decide⟩) else (w0, ⟨0, by decide⟩)
  let (bw2, bi2) : Int × Fin 4 := if bw1 < w2 then (w2, ⟨2, by decide⟩) else (bw1, bi1)
  if bw2 < w3 then ⟨3, by decide⟩ else bi2

/-- Argmax optimality theorem: `banditArgmax4` ALWAYS achieves the global maximum weight across all 4 arms! -/
theorem banditArgmax4_optimal (weights : Fin 4 → Fixed {scale}) :
    ∀ a : Fin 4, (weights a).raw ≤ (weights (banditArgmax4 weights)).raw := by
  intro a
  unfold banditArgmax4
  dsimp only
  by_cases h01 : (weights ⟨0, by decide⟩).raw < (weights ⟨1, by decide⟩).raw <;>
    simp only [h01, ↓reduceIte]
  · by_cases h12 : (weights ⟨1, by decide⟩).raw < (weights ⟨2, by decide⟩).raw <;>
      simp only [h12, ↓reduceIte]
    · by_cases h23 : (weights ⟨2, by decide⟩).raw < (weights ⟨3, by decide⟩).raw <;>
        simp only [h23, ↓reduceIte] <;>
        (rcases a with ⟨idx, hidx⟩; match idx, hidx with | 0, _ | 1, _ | 2, _ | 3, _ => omega)
    · by_cases h13 : (weights ⟨1, by decide⟩).raw < (weights ⟨3, by decide⟩).raw <;>
        simp only [h13, ↓reduceIte] <;>
        (rcases a with ⟨idx, hidx⟩; match idx, hidx with | 0, _ | 1, _ | 2, _ | 3, _ => omega)
  · by_cases h02 : (weights ⟨0, by decide⟩).raw < (weights ⟨2, by decide⟩).raw <;>
      simp only [h02, ↓reduceIte]
    · by_cases h23 : (weights ⟨2, by decide⟩).raw < (weights ⟨3, by decide⟩).raw <;>
        simp only [h23, ↓reduceIte] <;>
        (rcases a with ⟨idx, hidx⟩; match idx, hidx with | 0, _ | 1, _ | 2, _ | 3, _ => omega)
    · by_cases h03 : (weights ⟨0, by decide⟩).raw < (weights ⟨3, by decide⟩).raw <;>
        simp only [h03, ↓reduceIte] <;>
        (rcases a with ⟨idx, hidx⟩; match idx, hidx with | 0, _ | 1, _ | 2, _ | 3, _ => omega)

/-- Clamped non-divergent `observe(arm, reward)` weight & pull update with exact `/ 10` (`Int.tdiv`). -/
def banditObserveStep (st : BanditState) (arm : Fin {arms}) (reward : Fixed {scale}) : BanditState :=
  let stepRaw := clampInt (Int.tdiv (reward.raw - (st.weights arm).raw) 10) ({-step_cap}) {step_cap}
  let nextW : Fixed {scale} := ⟨clampInt ((st.weights arm).raw + stepRaw) ({min_w}) {max_w}⟩
  BanditState.mk
    (fun a => if a = arm then nextW else st.weights a)
    (fun a => if a = arm then st.pulls a + 1 else st.pulls a)
    (st.totalPulls + 1)

/-- Exact uniform arm distribution over `{arms}` arms (`FinDist.uniform`). -/
def banditUniformArms : FinDist (Fin {arms}) :=
  FinDist.uniform [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] (by decide)

/-- Inductive preservation of ALL 3 `BanditInv` invariants across arbitrary `observe` updates! -/
theorem candidate_v3_online_bandit_inv_preserved :
    BanditInv BanditState.init ∧
    ∀ (st : BanditState) (arm : Fin {arms}) (reward : Fixed {scale}),
      BanditInv st →
      0 ≤ reward.raw → reward.raw ≤ 1000 →
      st.totalPulls < {max_pulls} →
      BanditInv (banditObserveStep st arm reward) := by
  refine ⟨⟨fun _ => by simp [BanditState.init, Fixed.zero], rfl, by decide⟩, ?_⟩
  intro st arm reward ⟨hw, hsum, hle⟩ _ _ hlt
  refine ⟨fun a => ?_, ?_, by simp [banditObserveStep]; omega⟩
  · unfold banditObserveStep
    dsimp only
    by_cases ha : a = arm
    · simp only [ha, ↓reduceIte]
      exact clampInt_bounds _ ({min_w}) {max_w} (by decide)
    · simp only [ha, ↓reduceIte]
      exact hw a
  · unfold banditObserveStep
    dsimp only
    rcases arm with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ => simp [hsum]; omega
    | 1, _ => simp [hsum]; omega
    | 2, _ => simp [hsum]; omega
    | 3, _ => simp [hsum]; omega

private theorem slt_mask_select (a b vTrue vFalse : Word) :
    (vFalse &&& ((0#64 - (if BitVec.slt a b then 1#64 else 0#64)) ^^^ BitVec.signExtend 64 0xfff#12)) |||
      (vTrue &&& (0#64 - (if BitVec.slt a b then 1#64 else 0#64))) =
      if BitVec.slt a b then vTrue else vFalse := by
  cases h : BitVec.slt a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    have h1 : (0#64 : Word) ^^^ BitVec.signExtend 64 0xfff#12 = BitVec.allOnes 64 := rfl
    rw [h0, h1, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]
  · simp only [↓reduceIte]
    have h0 : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := rfl
    have h1 : BitVec.allOnes 64 ^^^ BitVec.signExtend 64 0xfff#12 = 0#64 := rfl
    rw [h0, h1, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

private theorem out_slot_toNat (k : Nat) (hk : k < 9) :
    (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat = OUT_BASE.toNat + 8 * k := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem readDword_writeDword_out_slot (m : Word → BitVec 8) (i j : Nat) (v : Word)
    (hi : i < 9) (hj : j < 9) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * i)) v) (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      if j = i then v else readDword m (OUT_BASE + BitVec.ofNat 64 (8 * j)) := by
  by_cases hji : j = i
  · subst hji; simp [readDword_writeDword_same]
  · simp only [hji, ↓reduceIte]
    have hout : OUT_BASE.toNat = 0x40004000 := rfl
    apply readDword_writeDword_disjoint
    · rw [out_slot_toNat i hi]; omega
    · rw [out_slot_toNat j hj]; omega
    · rw [out_slot_toNat i hi, out_slot_toNat j hj]; omega

private theorem readDword_writeOut_preserves_in9 (m : Word → BitVec 8) (outIdx inIdx : Nat) (v : Word)
    (ho : outIdx < 9) (hi : inIdx < 9) :
    readDword (writeDword m (OUT_BASE + BitVec.ofNat 64 (8 * outIdx)) v)
      (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) =
      readDword m (IN_BASE + BitVec.ofNat 64 (8 * inIdx)) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have hinb : IN_BASE.toNat = 0x40000000 := rfl
  apply readDword_writeDword_disjoint
  · rw [out_slot_toNat outIdx ho]; omega
  · rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega)]; omega
  · right; rw [ptr_toNat inIdx (by unfold MAX_ARRAY_LEN; omega), out_slot_toNat outIdx ho]; omega

/-- Reusable 20-step prologue executor: copies all 9 durable words from `IN_BASE` to `OUT_BASE`,
    caches `w0..w3` in `x6, x8, x9, x18`, `total_pulls` in `x5`, and `max_pulls = 1_000_000_000` in `x7`. -/
private theorem exec_prologue (st : BanditState) (cmd a0 a1 a2 : Word) :
    let s0 := initMachineState candidateWords (encodeBanditState st) cmd a0 a1 a2
    ∃ sp, stepN 20 s0 = some sp ∧
      sp.code = loadWords CODE_BASE candidateWords ∧
      sp.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_disp}) ∧
      sp.getReg .x1 = HALT_ADDR ∧
      sp.getReg .x16 = OUT_BASE ∧
      sp.getReg .x12 = cmd ∧
      sp.getReg .x13 = a0 ∧
      sp.getReg .x14 = a1 ∧
      sp.getReg .x6 = I64.ofSignedInt (st.weights ⟨0, by decide⟩).raw ∧
      sp.getReg .x8 = I64.ofSignedInt (st.weights ⟨1, by decide⟩).raw ∧
      sp.getReg .x9 = I64.ofSignedInt (st.weights ⟨2, by decide⟩).raw ∧
      sp.getReg .x18 = I64.ofSignedInt (st.weights ⟨3, by decide⟩).raw ∧
      sp.getReg .x5 = BitVec.ofNat 64 st.totalPulls ∧
      sp.getReg .x7 = 1000000000#64 ∧
      (∀ j (hj : j < 9), readDword sp.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
        (encodeBanditState st)[j]'(by simp [encodeBanditState]; exact hj)) ∧
      sp.cost = {{ alu := 2, mem := 18, branch := 0, mulDiv := 0 }} := by
  intro s0
  have hlen9 : (encodeBanditState st).length = 9 := rfl
  have hread_in : ∀ (j : Nat) (hj : j < 9),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * j)) = (encodeBanditState st)[j]'(by rw [hlen9]; exact hj) := by
    intro j hj
    exact readDword_initPureMem (encodeBanditState st) j (by rw [hlen9]; exact hj) (by rw [hlen9]; unfold MAX_ARRAY_LEN; omega)
  have hcopy_pair : ∀ (s : MachineState) (idx : Nat) (rd : Reg) (imm : BitVec 12) (k : Nat)
      (himm : BitVec.signExtend 64 imm = BitVec.ofNat 64 (8 * idx)) (hrd : rd ≠ .x0) (hidx : idx < 9)
      (hrd_ne : rd ≠ .x1 ∧ rd ≠ .x10 ∧ rd ≠ .x12 ∧ rd ≠ .x13 ∧ rd ≠ .x14 ∧ rd ≠ .x16)
      (hfl : s.code s.pc = some (encode (.LD rd .x10 imm)))
      (hfs : s.code (s.pc + 4#64) = some (encode (.SD .x16 rd imm)))
      (hx10 : s.getReg .x10 = IN_BASE) (hx16 : s.getReg .x16 = OUT_BASE)
      (hin : readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 * idx)) = (encodeBanditState st)[idx]'(by rw [hlen9]; exact hidx)),
      ∃ s', stepN 2 s = some s' ∧
        s'.code = s.code ∧ s'.pc = s.pc + 8#64 ∧
        s'.getReg rd = (encodeBanditState st)[idx]'(by rw [hlen9]; exact hidx) ∧
        (∀ r, r ≠ rd → s'.getReg r = s.getReg r) ∧
        s'.mem = writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * idx)) ((encodeBanditState st)[idx]'(by rw [hlen9]; exact hidx)) ∧
        s'.cost = s.cost + {{ alu := 0, mem := 2, branch := 0, mulDiv := 0 }} := by
    intro s idx rd imm k himm hrd hidx hrd_ne hfl hfs hx10 hx16 hin
    obtain ⟨t1, ht1, htp1', htcd1', htm1', htco1, htr1⟩ :=
      mk_step_reg hrd (step_LD s rd .x10 imm hfl (by rw [hx10, himm]; exact inBase_valid_dword idx (by unfold MAX_ARRAY_LEN; omega)))
    have hv_out : isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
      rw [isValidAlignedAddr_eq_true, out_slot_toNat idx hidx]
      have hout : OUT_BASE.toNat = 0x40004000 := rfl
      have hrb : RAM_BASE.toNat = 0x40000000 := rfl
      have hre : RAM_END.toNat = 0x40010000 := rfl
      omega
    obtain ⟨t2, ht2, htp2', htcd2', htm2', htco2, htr2⟩ :=
      mk_step_mem (step_SD t1 .x16 rd imm (by rw [htcd1', htp1']; exact hfs)
        (by rw [reg_ne htr1 _ (Ne.symm hrd_ne.2.2.2.2.2), hx16, himm]; exact hv_out))
    have ht1_rd : t1.getReg rd = (encodeBanditState st)[idx]'(by rw [hlen9]; exact hidx) := by
      rw [reg_eq htr1, hx10, himm, hin]
    refine ⟨t2, by rw [stepN_cons 1 s t1 ht1, stepN_cons 0 t1 t2 ht2, stepN_zero],
      by rw [htcd2', htcd1'], by rw [htp2', htp1', BitVec.add_assoc]; rfl,
      by rw [htr2, ht1_rd], fun r hr => by rw [htr2, reg_ne htr1 r hr],
      by rw [htm2', htm1', reg_ne htr1 _ (Ne.symm hrd_ne.2.2.2.2.2), hx16, himm, ht1_rd],
      by rw [htco2, htco1, CostVec.add_assoc]; rfl⟩
  -- Execute all 9 LD/SD pairs sequentially
  obtain ⟨c0, hc0, hcd0, hp0, hr0_v, hr0_o, hm0, hco0⟩ :=
    hcopy_pair s0 0 .x6 0#12 0 rfl (by decide) (by decide) (by decide)
      (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hc_0)
      (by simp only [s0, initMachineState, initMachineStateAtFrame, standardFrame]; exact hc_1)
      rfl rfl (hread_in 0 (by decide))
  have hp0' : c0.pc = CODE_BASE + 8#64 := by rw [hp0]; rfl
  obtain ⟨c1, hc1, hcd1, hp1, hr1_v, hr1_o, hm1, hco1⟩ :=
    hcopy_pair c0 1 .x8 8#12 1 rfl (by decide) (by decide) (by decide)
      (by rw [hcd0, hp0']; exact hc_2) (by rw [hcd0, hp0']; exact hc_3)
      (by rw [hr0_o _ (by decide)]; rfl) (by rw [hr0_o _ (by decide)]; rfl)
      (by rw [hm0, readDword_writeOut_preserves_in9 _ 0 1 _ (by decide) (by decide)]; exact hread_in 1 (by decide))
  have hp1' : c1.pc = CODE_BASE + 16#64 := by rw [hp1, hp0']; rfl
  obtain ⟨c2, hc2, hcd2, hp2, hr2_v, hr2_o, hm2, hco2⟩ :=
    hcopy_pair c1 2 .x9 16#12 2 rfl (by decide) (by decide) (by decide)
      (by rw [hcd1, hcd0, hp1']; exact hc_4) (by rw [hcd1, hcd0, hp1']; exact hc_5)
      (by rw [hr1_o _ (by decide), hr0_o _ (by decide)]; rfl) (by rw [hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm1, hm0, readDword_writeOut_preserves_in9 _ 1 2 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 2 _ (by decide) (by decide)]; exact hread_in 2 (by decide))
  have hp2' : c2.pc = CODE_BASE + 24#64 := by rw [hp2, hp1']; rfl
  obtain ⟨c3, hc3, hcd3, hp3, hr3_v, hr3_o, hm3, hco3⟩ :=
    hcopy_pair c2 3 .x18 24#12 3 rfl (by decide) (by decide) (by decide)
      (by rw [hcd2, hcd1, hcd0, hp2']; exact hc_6) (by rw [hcd2, hcd1, hcd0, hp2']; exact hc_7)
      (by rw [hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm2, hm1, hm0, readDword_writeOut_preserves_in9 _ 2 3 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 1 3 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 3 _ (by decide) (by decide)]; exact hread_in 3 (by decide))
  have hp3' : c3.pc = CODE_BASE + 32#64 := by rw [hp3, hp2']; rfl
  obtain ⟨c4, hc4, hcd4, hp4, _, hr4_o, hm4, hco4⟩ :=
    hcopy_pair c3 4 .x28 32#12 4 rfl (by decide) (by decide) (by decide)
      (by rw [hcd3, hcd2, hcd1, hcd0, hp3']; exact hc_8) (by rw [hcd3, hcd2, hcd1, hcd0, hp3']; exact hc_9)
      (by rw [hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm3, hm2, hm1, hm0, readDword_writeOut_preserves_in9 _ 3 4 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 2 4 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 1 4 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 4 _ (by decide) (by decide)]; exact hread_in 4 (by decide))
  have hp4' : c4.pc = CODE_BASE + 40#64 := by rw [hp4, hp3']; rfl
  obtain ⟨c5, hc5, hcd5, hp5, _, hr5_o, hm5, hco5⟩ :=
    hcopy_pair c4 5 .x28 40#12 5 rfl (by decide) (by decide) (by decide)
      (by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hp4']; exact hc_10) (by rw [hcd4, hcd3, hcd2, hcd1, hcd0, hp4']; exact hc_11)
      (by rw [hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm4, hm3, hm2, hm1, hm0, readDword_writeOut_preserves_in9 _ 4 5 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 3 5 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 2 5 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 1 5 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 5 _ (by decide) (by decide)]; exact hread_in 5 (by decide))
  have hp5' : c5.pc = CODE_BASE + 48#64 := by rw [hp5, hp4']; rfl
  obtain ⟨c6, hc6, hcd6, hp6, _, hr6_o, hm6, hco6⟩ :=
    hcopy_pair c5 6 .x28 48#12 6 rfl (by decide) (by decide) (by decide)
      (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hp5']; exact hc_12) (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hp5']; exact hc_13)
      (by rw [hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm5, hm4, hm3, hm2, hm1, hm0, readDword_writeOut_preserves_in9 _ 5 6 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 4 6 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 3 6 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 2 6 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 1 6 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 6 _ (by decide) (by decide)]; exact hread_in 6 (by decide))
  have hp6' : c6.pc = CODE_BASE + 56#64 := by rw [hp6, hp5']; rfl
  obtain ⟨c7, hc7, hcd7, hp7, _, hr7_o, hm7, hco7⟩ :=
    hcopy_pair c6 7 .x28 56#12 7 rfl (by decide) (by decide) (by decide)
      (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hp6']; exact hc_14) (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hp6']; exact hc_15)
      (by rw [hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0, readDword_writeOut_preserves_in9 _ 6 7 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 5 7 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 4 7 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 3 7 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 2 7 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 1 7 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 7 _ (by decide) (by decide)]; exact hread_in 7 (by decide))
  have hp7' : c7.pc = CODE_BASE + 64#64 := by rw [hp7, hp6']; rfl
  obtain ⟨c8, hc8, hcd8, hp8, hr8_v, hr8_o, hm8, hco8⟩ :=
    hcopy_pair c7 8 .x5 64#12 8 rfl (by decide) (by decide) (by decide)
      (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hp7']; exact hc_16)
      (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0, hp7']; exact hc_17)
      (by rw [hr7_o _ (by decide), hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hr7_o _ (by decide), hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl)
      (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0, readDword_writeOut_preserves_in9 _ 7 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 6 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 5 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 4 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 3 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 2 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 1 8 _ (by decide) (by decide),
              readDword_writeOut_preserves_in9 _ 0 8 _ (by decide) (by decide)]; exact hread_in 8 (by decide))
  have hp8' : c8.pc = CODE_BASE + 72#64 := by rw [hp8, hp7']; rfl
  have hcd8' : c8.code = loadWords CODE_BASE candidateWords := by
    rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hcd0]; rfl
  -- w18: LUI x7, 244141; w19: ADDI x7, x7, -1536
  obtain ⟨c9, hc9, hp9', hcd9', hm9', hco9, hr9⟩ :=
    mk_step_reg (by decide) (step_LUI c8 .x7 244141#20 (by rw [hcd8', hp8']; exact hc_18))
  have hp9 : c9.pc = CODE_BASE + 76#64 := by rw [hp9', hp8']; rfl
  obtain ⟨c10, hc10, hp10', hcd10', hm10', hco10, hr10⟩ :=
    mk_step_reg (by decide) (step_ADDI c9 .x7 .x7 2560#12 (by rw [hcd9', hcd8', hp9]; exact hc_19))
  have hrun20 : stepN 20 s0 = some c10 := by
    have h18 := stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hc0 hc1) hc2) hc3) hc4) hc5) hc6) hc7) hc8
    exact stepN_trans h18 (by rw [stepN_cons 1 c8 c9 hc9, stepN_cons 0 c9 c10 hc10, stepN_zero])
  have hout9 : ∀ j (hj : j < 9), readDword c10.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) =
      (encodeBanditState st)[j]'(by rw [hlen9]; exact hj) := by
    intro j hj
    rw [hm10', hm9', hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
    rw [readDword_writeDword_out_slot _ 8 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 7 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 6 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 5 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 4 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 3 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 2 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 1 j _ (by decide) hj,
        readDword_writeDword_out_slot _ 0 j _ (by decide) hj]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  refine ⟨c10, hrun20, by rw [hcd10', hcd9', hcd8'], by rw [hp10', hp9]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_o _ (by decide), hr0_o _ (by decide)]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_o _ (by decide), hr0_v]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide),
           hr2_o _ (by decide), hr1_v]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_o _ (by decide), hr2_v]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_o _ (by decide), hr7_o _ (by decide),
           hr6_o _ (by decide), hr5_o _ (by decide), hr4_o _ (by decide), hr3_v]; rfl,
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), hr8_v]; rfl,
    by rw [reg_eq hr10, reg_eq hr9]; rfl,
    hout9,
    by rw [hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1, hco0]; rfl⟩

/-- Reusable 10-step branchless argmax comparator (`SLT + SUB + XORI -1 + AND/AND/OR` for weight & index). -/
private theorem exec_argmax_step (s : MachineState) (candReg : Reg) (armImm : BitVec 12)
    (hcand_ne : candReg ≠ .x6 ∧ candReg ≠ .x11 ∧ candReg ≠ .x28 ∧ candReg ≠ .x29 ∧ candReg ≠ .x30 ∧ candReg ≠ .x31)
    (hf0 : s.code s.pc = some (encode (.SLT .x28 .x6 candReg)))
    (hf1 : s.code (s.pc + 4#64) = some (encode (.SUB .x28 .x0 .x28)))
    (hf2 : s.code (s.pc + 8#64) = some (encode (.XORI .x29 .x28 0xfff#12)))
    (hf3 : s.code (s.pc + 12#64) = some (encode (.AND .x30 candReg .x28)))
    (hf4 : s.code (s.pc + 16#64) = some (encode (.AND .x6 .x6 .x29)))
    (hf5 : s.code (s.pc + 20#64) = some (encode (.OR .x6 .x6 .x30)))
    (hf6 : s.code (s.pc + 24#64) = some (encode (.ADDI .x31 .x0 armImm)))
    (hf7 : s.code (s.pc + 28#64) = some (encode (.AND .x30 .x31 .x28)))
    (hf8 : s.code (s.pc + 32#64) = some (encode (.AND .x11 .x11 .x29)))
    (hf9 : s.code (s.pc + 36#64) = some (encode (.OR .x11 .x11 .x30))) :
    let res := banditArgmaxStep (s.getReg .x6) (s.getReg .x11) (s.getReg candReg) (BitVec.signExtend 64 armImm)
    ∃ s', stepN 10 s = some s' ∧
      s'.code = s.code ∧ s'.pc = s.pc + 40#64 ∧ s'.mem = s.mem ∧
      s'.getReg .x6 = res.1 ∧ s'.getReg .x11 = res.2 ∧
      (∀ r, r ≠ .x6 → r ≠ .x11 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      s'.cost = s.cost + {{ alu := 10, mem := 0, branch := 0, mulDiv := 0 }} := by
  intro res
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_SLT s .x28 .x6 candReg hf0)
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide) (step_SUB s1 .x28 .x0 .x28 (by rw [hcd1, hp1]; exact hf1))
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_XORI s2 .x29 .x28 0xfff#12 (by rw [hcd2, hcd1, hp2, hp1, BitVec.add_assoc]; exact hf2))
  obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide) (step_AND s3 .x30 candReg .x28 (by rw [hcd3, hcd2, hcd1, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc]; exact hf3))
  obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_AND s4 .x6 .x6 .x29 (by rw [hcd4, hcd3, hcd2, hcd1, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf4))
  obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_reg (by decide) (step_OR s5 .x6 .x6 .x30 (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf5))
  obtain ⟨s7, hs7, hp7, hcd7, hm7, hco7, hr7⟩ := mk_step_reg (by decide) (step_ADDI s6 .x31 .x0 armImm (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf6))
  obtain ⟨s8, hs8, hp8, hcd8, hm8, hco8, hr8⟩ := mk_step_reg (by decide) (step_AND s7 .x30 .x31 .x28 (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf7))
  obtain ⟨s9, hs9, hp9, hcd9, hm9, hco9, hr9⟩ := mk_step_reg (by decide) (step_AND s8 .x11 .x11 .x29 (by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf8))
  obtain ⟨s10, hs10, hp10, hcd10, hm10, hco10, hr10⟩ := mk_step_reg (by decide) (step_OR s9 .x11 .x11 .x30 (by rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf9))
  have hs2_28 : s2.getReg .x28 = 0#64 - (if BitVec.slt (s.getReg .x6) (s.getReg candReg) then 1#64 else 0#64) := by
    rw [reg_eq hr2, MachineState.getReg_x0, reg_eq hr1]
  have hs3_29 : s3.getReg .x29 = s2.getReg .x28 ^^^ BitVec.signExtend 64 0xfff#12 := by rw [reg_eq hr3]
  have hs6_x6 : s6.getReg .x6 = res.1 := by
    rw [reg_eq hr6, reg_eq hr5, reg_ne hr4 .x6 (by decide), reg_ne hr3 .x6 (by decide), reg_ne hr2 .x6 (by decide),
        reg_ne hr1 .x6 (by decide), reg_ne hr4 .x29 (by decide), hs3_29, reg_ne hr5 .x30 (by decide), reg_eq hr4,
        reg_ne hr3 candReg hcand_ne.2.2.2.1, reg_ne hr2 candReg hcand_ne.2.2.1, reg_ne hr1 candReg hcand_ne.2.2.1,
        reg_ne hr3 .x28 (by decide), hs2_28]
    unfold res banditArgmaxStep
    rw [apply_ite Prod.fst]
    exact slt_mask_select _ _ _ _
  have hs10_x11 : s10.getReg .x11 = res.2 := by
    rw [reg_eq hr10, reg_eq hr9, reg_ne hr8 .x11 (by decide), reg_ne hr7 .x11 (by decide), reg_ne hr6 .x11 (by decide),
        reg_ne hr5 .x11 (by decide), reg_ne hr4 .x11 (by decide), reg_ne hr3 .x11 (by decide), reg_ne hr2 .x11 (by decide),
        reg_ne hr1 .x11 (by decide), reg_ne hr8 .x29 (by decide), reg_ne hr7 .x29 (by decide), reg_ne hr6 .x29 (by decide),
        reg_ne hr5 .x29 (by decide), reg_ne hr4 .x29 (by decide), hs3_29, reg_ne hr9 .x30 (by decide), reg_eq hr8,
        reg_eq hr7, MachineState.getReg_x0, BitVec.zero_add, reg_ne hr7 .x28 (by decide), reg_ne hr6 .x28 (by decide),
        reg_ne hr5 .x28 (by decide), reg_ne hr4 .x28 (by decide), reg_ne hr3 .x28 (by decide), hs2_28]
    unfold res banditArgmaxStep
    rw [apply_ite Prod.snd]
    exact slt_mask_select _ _ _ _
  refine ⟨s10,
    by rw [stepN_cons 9 s s1 hs1, stepN_cons 8 s1 s2 hs2, stepN_cons 7 s2 s3 hs3, stepN_cons 6 s3 s4 hs4,
           stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7, stepN_cons 2 s7 s8 hs8,
           stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero],
    by rw [hcd10, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1],
    by rw [hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]; simp only [BitVec.add_assoc]; rfl,
    by rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by rw [reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide), reg_ne hr8 _ (by decide), reg_ne hr7 _ (by decide), hs6_x6],
    hs10_x11,
    fun r h6 h11 h28 h29 h30 h31 => by
      rw [reg_ne hr10 _ h11, reg_ne hr9 _ h11, reg_ne hr8 _ h30, reg_ne hr7 _ h31, reg_ne hr6 _ h6,
          reg_ne hr5 _ h6, reg_ne hr4 _ h30, reg_ne hr3 _ h29, reg_ne hr2 _ h28, reg_ne hr1 _ h28],
    by rw [hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; rfl⟩

/-- Reusable 13-step branchless symmetric signed clamp on `x30` against `[-x31, x31]`. -/
private theorem exec_clamp_sym_x30 (s : MachineState) (hi : Int)
    (hhi_pos : 0 ≤ hi) (hhi_lt : hi < 2 ^ 62)
    (hx31 : s.getReg .x31 = I64.ofSignedInt hi)
    (hf0 : s.code s.pc = some (encode (.SLT .x28 .x31 .x30)))
    (hf1 : s.code (s.pc + 4#64) = some (encode (.SUB .x28 .x0 .x28)))
    (hf2 : s.code (s.pc + 8#64) = some (encode (.XORI .x27 .x28 0xfff#12)))
    (hf3 : s.code (s.pc + 12#64) = some (encode (.AND .x26 .x31 .x28)))
    (hf4 : s.code (s.pc + 16#64) = some (encode (.AND .x30 .x30 .x27)))
    (hf5 : s.code (s.pc + 20#64) = some (encode (.OR .x30 .x30 .x26)))
    (hf6 : s.code (s.pc + 24#64) = some (encode (.SUB .x31 .x0 .x31)))
    (hf7 : s.code (s.pc + 28#64) = some (encode (.SLT .x28 .x30 .x31)))
    (hf8 : s.code (s.pc + 32#64) = some (encode (.SUB .x28 .x0 .x28)))
    (hf9 : s.code (s.pc + 36#64) = some (encode (.XORI .x27 .x28 0xfff#12)))
    (hf10 : s.code (s.pc + 40#64) = some (encode (.AND .x26 .x31 .x28)))
    (hf11 : s.code (s.pc + 44#64) = some (encode (.AND .x30 .x30 .x27)))
    (hf12 : s.code (s.pc + 48#64) = some (encode (.OR .x30 .x30 .x26))) :
    ∃ s', stepN 13 s = some s' ∧
      s'.code = s.code ∧ s'.pc = s.pc + 52#64 ∧ s'.mem = s.mem ∧
      s'.getReg .x30 = I64.ofSignedInt (clampInt (I64.toSignedInt (s.getReg .x30)) (-hi) hi) ∧
      (∀ r, r ≠ .x26 → r ≠ .x27 → r ≠ .x28 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) ∧
      s'.cost = s.cost + {{ alu := 13, mem := 0, branch := 0, mulDiv := 0 }} := by
  obtain ⟨s1, hs1, hp1, hcd1, hm1, hco1, hr1⟩ := mk_step_reg (by decide) (step_SLT s .x28 .x31 .x30 hf0)
  obtain ⟨s2, hs2, hp2, hcd2, hm2, hco2, hr2⟩ := mk_step_reg (by decide) (step_SUB s1 .x28 .x0 .x28 (by rw [hcd1, hp1]; exact hf1))
  obtain ⟨s3, hs3, hp3, hcd3, hm3, hco3, hr3⟩ := mk_step_reg (by decide) (step_XORI s2 .x27 .x28 0xfff#12 (by rw [hcd2, hcd1, hp2, hp1, BitVec.add_assoc]; exact hf2))
  obtain ⟨s4, hs4, hp4, hcd4, hm4, hco4, hr4⟩ := mk_step_reg (by decide) (step_AND s3 .x26 .x31 .x28 (by rw [hcd3, hcd2, hcd1, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc]; exact hf3))
  obtain ⟨s5, hs5, hp5, hcd5, hm5, hco5, hr5⟩ := mk_step_reg (by decide) (step_AND s4 .x30 .x30 .x27 (by rw [hcd4, hcd3, hcd2, hcd1, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf4))
  obtain ⟨s6, hs6, hp6, hcd6, hm6, hco6, hr6⟩ := mk_step_reg (by decide) (step_OR s5 .x30 .x30 .x26 (by rw [hcd5, hcd4, hcd3, hcd2, hcd1, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf5))
  obtain ⟨s7, hs7, hp7, hcd7, hm7, hco7, hr7⟩ := mk_step_reg (by decide) (step_SUB s6 .x31 .x0 .x31 (by rw [hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf6))
  obtain ⟨s8, hs8, hp8, hcd8, hm8, hco8, hr8⟩ := mk_step_reg (by decide) (step_SLT s7 .x28 .x30 .x31 (by rw [hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf7))
  obtain ⟨s9, hs9, hp9, hcd9, hm9, hco9, hr9⟩ := mk_step_reg (by decide) (step_SUB s8 .x28 .x0 .x28 (by rw [hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf8))
  obtain ⟨s10, hs10, hp10, hcd10, hm10, hco10, hr10⟩ := mk_step_reg (by decide) (step_XORI s9 .x27 .x28 0xfff#12 (by rw [hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf9))
  obtain ⟨s11, hs11, hp11, hcd11, hm11, hco11, hr11⟩ := mk_step_reg (by decide) (step_AND s10 .x26 .x31 .x28 (by rw [hcd10, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf10))
  obtain ⟨s12, hs12, hp12, hcd12, hm12, hco12, hr12⟩ := mk_step_reg (by decide) (step_AND s11 .x30 .x30 .x27 (by rw [hcd11, hcd10, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf11))
  obtain ⟨s13, hs13, hp13, hcd13, hm13, hco13, hr13⟩ := mk_step_reg (by decide) (step_OR s12 .x30 .x30 .x26 (by rw [hcd12, hcd11, hcd10, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact hf12))
  have hs6_x30 : s6.getReg .x30 = if BitVec.slt (s.getReg .x31) (s.getReg .x30) then s.getReg .x31 else s.getReg .x30 := by
    rw [reg_eq hr6, reg_eq hr5, reg_ne hr4 .x30 (by decide), reg_ne hr3 .x30 (by decide), reg_ne hr2 .x30 (by decide),
        reg_ne hr1 .x30 (by decide), reg_ne hr4 .x27 (by decide), reg_eq hr3, reg_ne hr5 .x26 (by decide), reg_eq hr4,
        reg_ne hr3 .x31 (by decide), reg_ne hr2 .x31 (by decide), reg_ne hr1 .x31 (by decide),
        reg_ne hr3 .x28 (by decide), reg_eq hr2, MachineState.getReg_x0, reg_eq hr1]
    exact slt_mask_select _ _ _ _
  have hs7_x31 : s7.getReg .x31 = I64.ofSignedInt (-hi) := by
    rw [reg_eq hr7, MachineState.getReg_x0, reg_ne hr6 .x31 (by decide), reg_ne hr5 .x31 (by decide),
        reg_ne hr4 .x31 (by decide), reg_ne hr3 .x31 (by decide), reg_ne hr2 .x31 (by decide), reg_ne hr1 .x31 (by decide), hx31]
    unfold I64.ofSignedInt
    rw [BitVec.zero_sub, BitVec.ofInt_neg]
  have hs7_x30 : s7.getReg .x30 = s6.getReg .x30 := by rw [reg_ne hr7 .x30 (by decide)]
  have hs13_x30 : s13.getReg .x30 =
      if BitVec.slt (s7.getReg .x30) (s7.getReg .x31) then s7.getReg .x31 else s7.getReg .x30 := by
    rw [reg_eq hr13, reg_eq hr12, reg_ne hr11 .x30 (by decide), reg_ne hr10 .x30 (by decide), reg_ne hr9 .x30 (by decide),
        reg_ne hr8 .x30 (by decide), reg_ne hr11 .x27 (by decide), reg_eq hr10, reg_ne hr12 .x26 (by decide), reg_eq hr11,
        reg_ne hr10 .x31 (by decide), reg_ne hr9 .x31 (by decide), reg_ne hr8 .x31 (by decide),
        reg_ne hr10 .x28 (by decide), reg_eq hr9, MachineState.getReg_x0, reg_eq hr8]
    exact slt_mask_select _ _ _ _
  have hcl_eq : s13.getReg .x30 = I64.ofSignedInt (clampInt (I64.toSignedInt (s.getReg .x30)) (-hi) hi) := by
    rw [hs13_x30, hs7_x30, hs6_x30, hx31, hs7_x31]
    have hhi_toInt : (I64.ofSignedInt hi).toInt = hi :=
      I64.toSignedInt_ofSignedInt hi ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩
    have hlo_toInt : (I64.ofSignedInt (-hi)).toInt = -hi :=
      I64.toSignedInt_ofSignedInt (-hi) ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩
    have hx_eq : s.getReg .x30 = I64.ofSignedInt (I64.toSignedInt (s.getReg .x30)) :=
      (I64.ofSignedInt_toSignedInt _).symm
    unfold clampInt
    simp only [BitVec.slt, hhi_toInt, hlo_toInt]
    change (if decide ((if decide (hi < I64.toSignedInt (s.getReg .x30)) then I64.ofSignedInt hi else s.getReg .x30).toInt < -hi)
      then I64.ofSignedInt (-hi)
      else if decide (hi < I64.toSignedInt (s.getReg .x30)) then I64.ofSignedInt hi else s.getReg .x30) = _
    by_cases h1 : hi < I64.toSignedInt (s.getReg .x30)
    · have hnotlo : ¬ (I64.toSignedInt (s.getReg .x30) < -hi) := by omega
      have hnotlo2 : ¬ (hi < -hi) := by omega
      simp only [h1, hnotlo, hnotlo2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hhi_toInt]
    · by_cases h2 : I64.toSignedInt (s.getReg .x30) < -hi
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        change (if decide (I64.toSignedInt (s.getReg .x30) < -hi) then I64.ofSignedInt (-hi) else s.getReg .x30) = I64.ofSignedInt (-hi)
        simp only [h2, decide_true, ↓reduceIte]
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        change (if decide (I64.toSignedInt (s.getReg .x30) < -hi) then I64.ofSignedInt (-hi) else s.getReg .x30) = I64.ofSignedInt (I64.toSignedInt (s.getReg .x30))
        simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hx_eq
  refine ⟨s13,
    by rw [stepN_cons 12 s s1 hs1, stepN_cons 11 s1 s2 hs2, stepN_cons 10 s2 s3 hs3, stepN_cons 9 s3 s4 hs4,
           stepN_cons 8 s4 s5 hs5, stepN_cons 7 s5 s6 hs6, stepN_cons 6 s6 s7 hs7, stepN_cons 5 s7 s8 hs8,
           stepN_cons 4 s8 s9 hs9, stepN_cons 3 s9 s10 hs10, stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12,
           stepN_cons 0 s12 s13 hs13, stepN_zero],
    by rw [hcd13, hcd12, hcd11, hcd10, hcd9, hcd8, hcd7, hcd6, hcd5, hcd4, hcd3, hcd2, hcd1],
    by rw [hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1]; simp only [BitVec.add_assoc]; rfl,
    by rw [hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    hcl_eq,
    fun r h26 h27 h28 h30 h31 => by
      rw [reg_ne hr13 _ h30, reg_ne hr12 _ h30, reg_ne hr11 _ h26, reg_ne hr10 _ h27, reg_ne hr9 _ h28,
          reg_ne hr8 _ h28, reg_ne hr7 _ h31, reg_ne hr6 _ h30, reg_ne hr5 _ h30, reg_ne hr4 _ h26,
          reg_ne hr3 _ h27, reg_ne hr2 _ h28, reg_ne hr1 _ h28],
    by rw [hco13, hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; simp only [CostVec.add_assoc]; rfl⟩

/-- **Real RV64IM `stepN` Execution Proof for `select(ctx_id)` (`cmd = 0`):**
    executes `candidateWords` through the full 20-step prologue, guard checks, and branchless
    4-arm signed argmax, proving `x10 = 0` (ok), `x11 = banditArgmax4 st.weights`, global
    weight optimality across all 4 arms, durable state preservation, and `s'.cost ≤ candidateCostBound`! -/
theorem candidate_v3_online_bandit_select_exec (st : BanditState) (ctxId : Word)
    (hinv : BanditInv st) (hctx : ctxId ≠ 0#64) (hpulls : st.totalPulls < {max_pulls}) :
    let s0 := initMachineState candidateWords (encodeBanditState st) 0#64 ctxId 0#64 0#64
    ∃ s', stepN 57 s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 9) ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = BitVec.ofNat 64 (banditArgmax4 st.weights).val ∧
      s'.getReg .x12 = 0#64 ∧
      (∀ a : Fin 4, (st.weights a).raw ≤ (st.weights (banditArgmax4 st.weights)).raw) ∧
      ({min_w} : Int) ≤ (st.weights (banditArgmax4 st.weights)).raw ∧
      readOutWordsAt OUT_BASE s'.mem 9 = encodeBanditState st := by
  intro s0
  obtain ⟨sp, hpro, hcd, hpc, hx1, hx16, hx12, hx13, _, hx6, hx8, hx9, hx18, hx5, hx7, hout9, hcop⟩ :=
    exec_prologue st 0#64 ctxId 0#64 0#64
  -- w20: BNE x12, x0, chk_obs (not taken: x12 = 0)
  have hd_raw := step_BNE sp .x12 .x0 {(i_obs - i_disp) * 4 & 0x1FFF}#13
    (by rw [hcd, hpc]; exact hc_{i_disp}) (by decide) (fun _ => by rw [hpc]; rfl)
  have hd_f : (sp.getReg .x12 != sp.getReg .x0) = false := by rw [hx12]; rfl
  rw [hd_f] at hd_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hd_raw
  obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_pc hd_raw
  have hp1 : s1.pc = CODE_BASE + 84#64 := by rw [hp1', hpc]; rfl
  -- w21: BEQ x13, x0, rej (not taken: ctxId != 0)
  have hg1_raw := step_BEQ s1 .x13 .x0 {(i_rej - (i_disp + 1)) * 4 & 0x1FFF}#13
    (by rw [hcd1', hcd, hp1]; exact hc_{i_disp + 1}) (by decide) (fun _ => by rw [hp1]; rfl)
  have hg1_f : (s1.getReg .x13 == s1.getReg .x0) = false := by
    rw [hr1, hx13, MachineState.getReg_x0]; exact beq_false_of_ne hctx
  rw [hg1_f] at hg1_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg1_raw
  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hg1_raw
  have hp2 : s2.pc = CODE_BASE + 88#64 := by rw [hp2', hp1]; rfl
  -- w22: BGEU x5, x7, rej (not taken: totalPulls < 1000000000)
  have hg2_raw := step_BGEU s2 .x5 .x7 {(i_rej - (i_disp + 2)) * 4 & 0x1FFF}#13
    (by rw [hcd2', hcd1', hcd, hp2]; exact hc_{i_disp + 2}) (by decide) (fun _ => by rw [hp2]; rfl)
  have hg2_f : (!BitVec.ult (s2.getReg .x5) (s2.getReg .x7)) = false := by
    simp only [hr2, hr1, hx5, hx7]; unfold BitVec.ult
    have htn : (BitVec.ofNat 64 st.totalPulls).toNat = st.totalPulls := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hm : (1000000000#64 : Word).toNat = 1000000000 := rfl
    rw [htn, hm]; simp [hpulls]
  rw [hg2_f] at hg2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hg2_raw
  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_pc hg2_raw
  have hp3 : s3.pc = CODE_BASE + 92#64 := by rw [hp3', hp2]; rfl
  -- w23: ADDI x11, x0, 0
  obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x11 .x0 0#12 (by rw [hcd3', hcd2', hcd1', hcd, hp3]; exact hc_{i_disp + 3}))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_am1}) := by rw [hp4', hp3]; rfl
  have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3', hcd2', hcd1', hcd]
  -- Argmax step 1 (arm 1, x8)
  obtain ⟨a1, ha1, hcda1, hpa1, hma1, ha1_6, ha1_11, ha1_o, hcoa1⟩ :=
    exec_argmax_step s4 .x8 1#12 (by decide)
      (by rw [hcd4, hp4]; exact hc_{i_am1}) (by rw [hcd4, hp4]; exact hc_{i_am1 + 1})
      (by rw [hcd4, hp4]; exact hc_{i_am1 + 2}) (by rw [hcd4, hp4]; exact hc_{i_am1 + 3})
      (by rw [hcd4, hp4]; exact hc_{i_am1 + 4}) (by rw [hcd4, hp4]; exact hc_{i_am1 + 5})
      (by rw [hcd4, hp4]; exact hc_{i_am1 + 6}) (by rw [hcd4, hp4]; exact hc_{i_am1 + 7})
      (by rw [hcd4, hp4]; exact hc_{i_am1 + 8}) (by rw [hcd4, hp4]; exact hc_{i_am1 + 9})
  have hpa1' : a1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_am2}) := by rw [hpa1, hp4]; rfl
  -- Argmax step 2 (arm 2, x9)
  obtain ⟨a2, ha2, hcda2, hpa2, hma2, ha2_6, ha2_11, ha2_o, hcoa2⟩ :=
    exec_argmax_step a1 .x9 2#12 (by decide)
      (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2}) (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 1})
      (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 2}) (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 3})
      (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 4}) (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 5})
      (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 6}) (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 7})
      (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 8}) (by rw [hcda1, hcd4, hpa1']; exact hc_{i_am2 + 9})
  have hpa2' : a2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_am3}) := by rw [hpa2, hpa1']; rfl
  -- Argmax step 3 (arm 3, x18)
  obtain ⟨a3, ha3, hcda3, hpa3, hma3, _, ha3_11, ha3_o, hcoa3⟩ :=
    exec_argmax_step a2 .x18 3#12 (by decide)
      (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3}) (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 1})
      (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 2}) (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 3})
      (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 4}) (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 5})
      (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 6}) (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 7})
      (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 8}) (by rw [hcda2, hcda1, hcd4, hpa2']; exact hc_{i_am3 + 9})
  have hpa3' : a3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_sel_ret}) := by rw [hpa3, hpa2']; rfl
  have hcda3' : a3.code = loadWords CODE_BASE candidateWords := by rw [hcda3, hcda2, hcda1, hcd4]
  -- Epilogue (w54..w56)
  obtain ⟨e1, he1, hep1', hecd1', hem1', heco1, her1⟩ :=
    mk_step_reg (by decide) (step_ADDI a3 .x10 .x0 0#12 (by rw [hcda3', hpa3']; exact hc_{i_sel_ret}))
  have hep1 : e1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_sel_ret + 1}) := by rw [hep1', hpa3']; rfl
  obtain ⟨e2, he2, hep2', hecd2', hem2', heco2, her2⟩ :=
    mk_step_reg (by decide) (step_ADDI e1 .x12 .x0 0#12 (by rw [hecd1', hcda3', hep1]; exact hc_{i_sel_ret + 1}))
  have hep2 : e2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_sel_ret + 2}) := by rw [hep2', hep1]; rfl
  have he2_x1 : e2.getReg .x1 = HALT_ADDR := by
    rw [reg_ne her2 _ (by decide), reg_ne her1 _ (by decide),
        ha3_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha2_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        ha1_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr4 _ (by decide), hr3, hr2, hr1, hx1]
  have he3_raw := step_JALR e2 .x0 .x1 0#12 (by rw [hecd2', hecd1', hcda3', hep2]; exact hc_{i_sel_ret + 2}) (by rw [he2_x1]; rfl)
  simp only [MachineState.setReg_x0] at he3_raw
  obtain ⟨e3, he3, hep3', _, hem3', heco3, her3⟩ := mk_step_pc he3_raw
  -- Connect word-level branchless argmax to mathematical `banditArgmax4`
  have ha3_x11_eq : a3.getReg .x11 = BitVec.ofNat 64 (banditArgmax4 st.weights).val := by
    have hs4_6 : s4.getReg .x6 = I64.ofSignedInt (st.weights ⟨0, by decide⟩).raw := by
      rw [reg_ne hr4 _ (by decide), hr3, hr2, hr1, hx6]
    have hs4_11 : s4.getReg .x11 = 0#64 := by rw [reg_eq hr4]; rfl
    have hs4_8 : s4.getReg .x8 = I64.ofSignedInt (st.weights ⟨1, by decide⟩).raw := by
      rw [reg_ne hr4 _ (by decide), hr3, hr2, hr1, hx8]
    have ha1_9 : a1.getReg .x9 = I64.ofSignedInt (st.weights ⟨2, by decide⟩).raw := by
      rw [ha1_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          reg_ne hr4 _ (by decide), hr3, hr2, hr1, hx9]
    have ha2_18 : a2.getReg .x18 = I64.ofSignedInt (st.weights ⟨3, by decide⟩).raw := by
      rw [ha2_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ha1_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          reg_ne hr4 _ (by decide), hr3, hr2, hr1, hx18]
    rw [ha3_11, ha2_6, ha2_11, ha1_6, ha1_11, hs4_6, hs4_11, hs4_8, ha1_9, ha2_18]
    have hw_toInt : ∀ a : Fin 4, (I64.ofSignedInt (st.weights a).raw).toInt = (st.weights a).raw := by
      intro a; have ⟨hlo, hhi⟩ := hinv.1 a
      exact I64.toSignedInt_ofSignedInt _ ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩
    unfold banditArgmaxStep banditArgmax4
    have hse1 : BitVec.signExtend 64 (1#12) = 1#64 := rfl
    have hse2 : BitVec.signExtend 64 (2#12) = 2#64 := rfl
    have hse3 : BitVec.signExtend 64 (3#12) = 3#64 := rfl
    rw [hse1, hse2, hse3]
    dsimp only
    simp only [BitVec.slt, hw_toInt]
    by_cases h01 : (st.weights ⟨0, by decide⟩).raw < (st.weights ⟨1, by decide⟩).raw <;>
      simp only [h01, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hw_toInt]
    · by_cases h12 : (st.weights ⟨1, by decide⟩).raw < (st.weights ⟨2, by decide⟩).raw <;>
        simp only [h12, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hw_toInt]
      · by_cases h23 : (st.weights ⟨2, by decide⟩).raw < (st.weights ⟨3, by decide⟩).raw <;>
          simp only [h23, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · by_cases h13 : (st.weights ⟨1, by decide⟩).raw < (st.weights ⟨3, by decide⟩).raw <;>
          simp only [h13, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    · by_cases h02 : (st.weights ⟨0, by decide⟩).raw < (st.weights ⟨2, by decide⟩).raw <;>
        simp only [h02, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hw_toInt]
      · by_cases h23 : (st.weights ⟨2, by decide⟩).raw < (st.weights ⟨3, by decide⟩).raw <;>
          simp only [h23, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
      · by_cases h03 : (st.weights ⟨0, by decide⟩).raw < (st.weights ⟨3, by decide⟩).raw <;>
          simp only [h03, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hrun57 : stepN 57 s0 = some e3 := by
    have h24 := stepN_trans hpro (by rw [stepN_cons 3 sp s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero])
    have h54 := stepN_trans (stepN_trans (stepN_trans h24 ha1) ha2) ha3
    exact stepN_trans h54 (by rw [stepN_cons 2 a3 e1 he1, stepN_cons 1 e1 e2 he2, stepN_cons 0 e2 e3 he3, stepN_zero])
  refine ⟨e3, hrun57, by rw [hep3', he2_x1]; rfl, ?_,
    by rw [her3, reg_ne her2 _ (by decide), reg_eq her1]; rfl,
    by rw [her3, reg_ne her2 _ (by decide), reg_ne her1 _ (by decide), ha3_x11_eq],
    by rw [her3, reg_eq her2]; rfl,
    banditArgmax4_optimal st.weights,
    (hinv.1 (banditArgmax4 st.weights)).1, ?_⟩
  · rw [heco3, heco2, heco1, hcoa3, hcoa2, hcoa1, hco4, hco3, hco2, hco1, hcop]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one]
  · apply List.ext_getElem
    · simp [readOutWordsAt_length, encodeBanditState]
    · intro j hj1 hj2
      rw [readOutWordsAt_getElem OUT_BASE e3.mem 9 j (by simp [encodeBanditState] at hj2; exact hj2)]
      rw [hem3', hem2', hem1', hma3, hma2, hma1, hm4', hm3', hm2', hm1']
      exact hout9 j (by simp [encodeBanditState] at hj2; exact hj2)

/-- **Real RV64IM `stepN` Execution Proof for `observe(arm, reward)` (`cmd = 1`):**
    executes `candidateWords` through prologue, guards, `DIV 10`, branchless `[-100, 100]`
    step clamp, branchless `[-10000, 10000]` weight clamp, durable state writeback, and return,
    proving exact bit-for-bit match with `banditObserveStep`, `BanditInv` preservation, and `CostBound`! -/
theorem candidate_v3_online_bandit_observe_exec (st : BanditState) (arm : Fin 4) (reward : Fixed {scale})
    (hinv : BanditInv st) (hrLo : 0 ≤ reward.raw) (hrHi : reward.raw ≤ 1000)
    (hpulls : st.totalPulls < {max_pulls}) :
    let s0 := initMachineState candidateWords (encodeBanditState st) 1#64
      (BitVec.ofNat 64 arm.val) (I64.ofSignedInt reward.raw) 0#64
    let st' := banditObserveStep st arm reward
    ∃ s', stepN 74 s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 9) ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = I64.ofSignedInt (st'.weights arm).raw ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 9 = encodeBanditState st' ∧
      BanditInv st' := by
  intro s0 st'
  have harm_lt : arm.val < 4 := arm.isLt
  have hpulls_a_le : st.pulls arm ≤ st.totalPulls := by
    have hsum := hinv.2.1
    rcases arm with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ => omega
  obtain ⟨sp, hpro, hcd, hpc, hx1, hx16, hx12, hx13, hx14, _, _, _, _, hx5, hx7, hout9, hcop⟩ :=
    exec_prologue st 1#64 (BitVec.ofNat 64 arm.val) (I64.ofSignedInt reward.raw) 0#64
  -- w20: BNE x12, x0, chk_obs (taken: x12 = 1)
  have hd_raw := step_BNE sp .x12 .x0 {(i_obs - i_disp) * 4 & 0x1FFF}#13
    (by rw [hcd, hpc]; exact hc_{i_disp}) (by decide) (fun _ => by rw [hpc]; rfl)
  have hd_t : (sp.getReg .x12 != sp.getReg .x0) = true := by rw [hx12]; rfl
  rw [hd_t] at hd_raw; simp only [↓reduceIte] at hd_raw
  obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_pc hd_raw
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs}) := by rw [hp1', hpc]; rfl
  have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hcd]
  -- chk_obs + 0,1: ADDI x28, x0, 1; BNE x12, x28, rej (not taken)
  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADDI s1 .x28 .x0 1#12 (by rw [hcd1, hp1]; exact hc_{i_obs}))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 1}) := by rw [hp2', hp1]; rfl
  have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
  have hs3_raw := step_BNE s2 .x12 .x28 {(i_rej - (i_obs + 1)) * 4 & 0x1FFF}#13
    (by rw [hcd2, hp2]; exact hc_{i_obs + 1}) (by decide) (fun _ => by rw [hp2]; rfl)
  have hs3_f : (s2.getReg .x12 != s2.getReg .x28) = false := by
    rw [reg_ne hr2 _ (by decide), hr1, hx12, reg_eq hr2]; rfl
  rw [hs3_f] at hs3_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs3_raw
  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_pc hs3_raw
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 2}) := by rw [hp3', hp2]; rfl
  have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
  -- chk_obs + 2,3: ADDI x28, x0, 4; BGEU x13, x28, rej (not taken: arm < 4)
  obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x28 .x0 4#12 (by rw [hcd3, hp3]; exact hc_{i_obs + 2}))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 3}) := by rw [hp4', hp3]; rfl
  have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
  have hs5_raw := step_BGEU s4 .x13 .x28 {(i_rej - (i_obs + 3)) * 4 & 0x1FFF}#13
    (by rw [hcd4, hp4]; exact hc_{i_obs + 3}) (by decide) (fun _ => by rw [hp4]; rfl)
  have hs4_x13 : s4.getReg .x13 = BitVec.ofNat 64 arm.val := by
    rw [reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx13]
  have hs5_f : (!BitVec.ult (s4.getReg .x13) (s4.getReg .x28)) = false := by
    rw [hs4_x13, reg_eq hr4]; unfold BitVec.ult
    have h4 : (s3.getReg .x0 + BitVec.signExtend 64 4#12).toNat = 4 := by rw [MachineState.getReg_x0]; rfl
    have ha : (BitVec.ofNat 64 arm.val).toNat = arm.val := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [h4, ha]; simp [harm_lt]
  rw [hs5_f] at hs5_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs5_raw
  obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_pc hs5_raw
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 4}) := by rw [hp5', hp4]; rfl
  have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
  -- chk_obs + 4,5: ADDI x28, x0, 1001; BGEU x14, x28, rej (not taken: 0 <= reward <= 1000)
  obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x28 .x0 1001#12 (by rw [hcd5, hp5]; exact hc_{i_obs + 4}))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 5}) := by rw [hp6', hp5]; rfl
  have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
  have hs6_x14 : s6.getReg .x14 = I64.ofSignedInt reward.raw := by
    rw [reg_ne hr6 _ (by decide), hr5, reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx14]
  have hrew_toNat : (I64.ofSignedInt reward.raw).toNat = reward.raw.toNat := by
    have h1 : I64.ofSignedInt reward.raw = BitVec.ofNat 64 reward.raw.toNat := by
      unfold I64.ofSignedInt
      have hnn : reward.raw = (reward.raw.toNat : Int) := by omega
      rw [hnn]; rfl
    rw [h1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hs7_raw := step_BGEU s6 .x14 .x28 {(i_rej - (i_obs + 5)) * 4 & 0x1FFF}#13
    (by rw [hcd6, hp6]; exact hc_{i_obs + 5}) (by decide) (fun _ => by rw [hp6]; rfl)
  have hs7_f : (!BitVec.ult (s6.getReg .x14) (s6.getReg .x28)) = false := by
    rw [hs6_x14, reg_eq hr6]; unfold BitVec.ult
    have h1001 : (s5.getReg .x0 + BitVec.signExtend 64 1001#12).toNat = 1001 := by rw [MachineState.getReg_x0]; rfl
    rw [h1001, hrew_toNat]; have hlt : reward.raw.toNat < 1001 := by omega
    simp [hlt]
  rw [hs7_f] at hs7_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs7_raw
  obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7⟩ := mk_step_pc hs7_raw
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 6}) := by rw [hp7', hp6]; rfl
  have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
  -- chk_obs + 6: BGEU x5, x7, rej (not taken: totalPulls < 1000000000)
  have hs8_raw := step_BGEU s7 .x5 .x7 {(i_rej - (i_obs + 6)) * 4 & 0x1FFF}#13
    (by rw [hcd7, hp7]; exact hc_{i_obs + 6}) (by decide) (fun _ => by rw [hp7]; rfl)
  have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 st.totalPulls := by
    rw [hr7, reg_ne hr6 _ (by decide), hr5, reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx5]
  have hs8_f : (!BitVec.ult (s7.getReg .x5) (s7.getReg .x7)) = false := by
    rw [hs7_x5, hr7, reg_ne hr6 _ (by decide), hr5, reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx7]
    unfold BitVec.ult
    have htn : (BitVec.ofNat 64 st.totalPulls).toNat = st.totalPulls := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hm : (1000000000#64 : Word).toNat = 1000000000 := rfl
    rw [htn, hm]; simp [hpulls]
  rw [hs8_f] at hs8_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs8_raw
  obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ := mk_step_pc hs8_raw
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 7}) := by rw [hp8', hp7]; rfl
  have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
  -- chk_obs + 7,8,9: SLLI x28, x13, 3; ADD x29, x16, x28; LD x6, x29, 0
  obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ :=
    mk_step_reg (by decide) (step_SLLI s8 .x28 .x13 3#6 (by rw [hcd8, hp8]; exact hc_{i_obs + 7}))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 8}) := by rw [hp9', hp8]; rfl
  have hcd9 : s9.code = loadWords CODE_BASE candidateWords := by rw [hcd9', hcd8]
  have hs9_x28 : s9.getReg .x28 = BitVec.ofNat 64 (8 * arm.val) := by
    rw [reg_eq hr9, hr8, hr7, reg_ne hr6 _ (by decide), hr5, hs4_x13]
    rcases arm with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  obtain ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩ :=
    mk_step_reg (by decide) (step_ADD s9 .x29 .x16 .x28 (by rw [hcd9, hp9]; exact hc_{i_obs + 8}))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 9}) := by rw [hp10', hp9]; rfl
  have hcd10 : s10.code = loadWords CODE_BASE candidateWords := by rw [hcd10', hcd9]
  have hs10_x29 : s10.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * arm.val) := by
    rw [reg_eq hr10, reg_ne hr9 _ (by decide), hr8, hr7, reg_ne hr6 _ (by decide), hr5,
        reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx16, hs9_x28]
  have hv_arm : isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * arm.val) + BitVec.signExtend 64 0#12) 8 = true := by
    rw [add_zero_imm, isValidAlignedAddr_eq_true, out_slot_toNat arm.val (by omega)]
    have hout : OUT_BASE.toNat = 0x40004000 := rfl
    have hrb : RAM_BASE.toNat = 0x40000000 := rfl
    have hre : RAM_END.toNat = 0x40010000 := rfl
    omega
  obtain ⟨s11, hs11, hp11', hcd11', hm11', hco11, hr11⟩ :=
    mk_step_reg (by decide) (step_LD s10 .x6 .x29 0#12 (by rw [hcd10, hp10]; exact hc_{i_obs + 9})
      (by rw [hs10_x29]; exact hv_arm))
  have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 10}) := by rw [hp11', hp10]; rfl
  have hcd11 : s11.code = loadWords CODE_BASE candidateWords := by rw [hcd11', hcd10]
  have hs11_x6 : s11.getReg .x6 = I64.ofSignedInt (st.weights arm).raw := by
    rw [reg_eq hr11, hm10', hm9', hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1', hs10_x29, add_zero_imm]
    rw [hout9 arm.val (by omega)]
    rcases arm with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  -- chk_obs + 10,11,12: SUB x30, x14, x6; ADDI x31, x0, 10; DIV x30, x30, x31
  obtain ⟨s12, hs12, hp12', hcd12', hm12', hco12, hr12⟩ :=
    mk_step_reg (by decide) (step_SUB s11 .x30 .x14 .x6 (by rw [hcd11, hp11]; exact hc_{i_obs + 10}))
  have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 11}) := by rw [hp12', hp11]; rfl
  have hcd12 : s12.code = loadWords CODE_BASE candidateWords := by rw [hcd12', hcd11]
  have hs12_x30 : s12.getReg .x30 = I64.ofSignedInt (reward.raw - (st.weights arm).raw) := by
    rw [reg_eq hr12, reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), reg_ne hr9 _ (by decide),
        hr8, hr7, hs6_x14, hs11_x6]
    have hadd : I64.ofSignedInt (reward.raw - (st.weights arm).raw) + I64.ofSignedInt (st.weights arm).raw =
        I64.ofSignedInt reward.raw := by
      unfold I64.ofSignedInt
      rw [← BitVec.ofInt_add]
      congr 1; omega
    have hcancel : ∀ x y : Word, (x + y) - y = x := by
      intro x y; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add]
      have hx := x.isLt; have hy := y.isLt; omega
    rw [← hadd, hcancel]
  obtain ⟨s13, hs13, hp13', hcd13', hm13', hco13, hr13⟩ :=
    mk_step_reg (by decide) (step_ADDI s12 .x31 .x0 10#12 (by rw [hcd12, hp12]; exact hc_{i_obs + 11}))
  have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 12}) := by rw [hp13', hp12]; rfl
  have hcd13 : s13.code = loadWords CODE_BASE candidateWords := by rw [hcd13', hcd12]
  obtain ⟨s14, hs14, hp14', hcd14', hm14', hco14, hr14⟩ :=
    mk_step_reg (by decide) (step_DIV s13 .x30 .x30 .x31 (by rw [hcd13, hp13]; exact hc_{i_obs + 12}))
  have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_sc_ld}) := by rw [hp14', hp13]; rfl
  have hcd14 : s14.code = loadWords CODE_BASE candidateWords := by rw [hcd14', hcd13]
  have ⟨hw_lo, hw_hi⟩ := hinv.1 arm
  have hs14_x30 : s14.getReg .x30 = I64.ofSignedInt (Int.tdiv (reward.raw - (st.weights arm).raw) 10) := by
    rw [reg_eq hr14, reg_ne hr13 _ (by decide), hs12_x30, reg_eq hr13]
    have h10 : s12.getReg .x0 + BitVec.signExtend 64 10#12 = 10#64 := rfl
    rw [h10]
    unfold rvDiv64
    have h10_ne0 : (10#64 == 0#64) = false := rfl
    have h10_nem1 : (10#64 == 0xffffffffffffffff#64) = false := rfl
    simp only [h10_ne0, h10_nem1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hdiff_toInt : (I64.ofSignedInt (reward.raw - (st.weights arm).raw)).toInt = reward.raw - (st.weights arm).raw :=
      I64.toSignedInt_ofSignedInt _ ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩
    have h10_toInt : (10#64 : Word).toInt = 10 := rfl
    rw [hdiff_toInt, h10_toInt]; rfl
  -- Step clamp: ADDI x31, x0, 100 + exec_clamp_sym_x30 (13 steps)
  obtain ⟨s15, hs15, hp15', hcd15', hm15', hco15, hr15⟩ :=
    mk_step_reg (by decide) (step_ADDI s14 .x31 .x0 100#12 (by rw [hcd14, hp14]; exact hc_{i_sc_ld}))
  have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_cl1}) := by rw [hp15', hp14]; rfl
  have hcd15 : s15.code = loadWords CODE_BASE candidateWords := by rw [hcd15', hcd14]
  obtain ⟨c1, hc1_run, hcdc1, hpc1, hmc1, hc1_30, hc1_o, hcoc1⟩ :=
    exec_clamp_sym_x30 s15 100 (by omega) (by decide) (by rw [reg_eq hr15]; rfl)
      (by rw [hcd15, hp15]; exact hc_{i_cl1}) (by rw [hcd15, hp15]; exact hc_{i_cl1 + 1})
      (by rw [hcd15, hp15]; exact hc_{i_cl1 + 2}) (by rw [hcd15, hp15]; exact hc_{i_cl1 + 3})
      (by rw [hcd15, hp15]; exact hc_{i_cl1 + 4}) (by rw [hcd15, hp15]; exact hc_{i_cl1 + 5})
      (by rw [hcd15, hp15]; exact hc_{i_cl1 + 6}) (by rw [hcd15, hp15]; exact hc_{i_cl1 + 7})
      (by rw [hcd15, hp15]; exact hc_{i_cl1 + 8}) (by rw [hcd15, hp15]; exact hc_{i_cl1 + 9})
      (by rw [hcd15, hp15]; exact hc_{i_cl1 + 10}) (by rw [hcd15, hp15]; exact hc_{i_cl1 + 11})
      (by rw [hcd15, hp15]; exact hc_{i_cl1 + 12})
  have hpc1' : c1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_wadd}) := by rw [hpc1, hp15]; rfl
  have hcdc1' : c1.code = loadWords CODE_BASE candidateWords := by rw [hcdc1, hcd15]
  let stepRaw := clampInt (Int.tdiv (reward.raw - (st.weights arm).raw) 10) (-100) 100
  have hstep_b : -100 ≤ stepRaw ∧ stepRaw ≤ 100 := clampInt_bounds _ (-100) 100 (by decide)
  have hq_bounds : -2 ^ 63 ≤ Int.tdiv (reward.raw - (st.weights arm).raw) 10 ∧
      Int.tdiv (reward.raw - (st.weights arm).raw) 10 ≤ 2 ^ 63 - 1 := by
    generalize hx : reward.raw - (st.weights arm).raw = x
    have hxb : -11000 ≤ x ∧ x ≤ 11000 := by omega
    cases x with
    | ofNat n =>
      have hn : (n : Int) ≤ 11000 := hxb.2
      change -2 ^ 63 ≤ ((n / 10 : Nat) : Int) ∧ ((n / 10 : Nat) : Int) ≤ 2 ^ 63 - 1
      omega
    | negSucc n =>
      have hn : (-11000 : Int) ≤ -((n + 1 : Nat) : Int) := hxb.1
      change -2 ^ 63 ≤ -(((n + 1) / 10 : Nat) : Int) ∧ -(((n + 1) / 10 : Nat) : Int) ≤ 2 ^ 63 - 1
      omega
  have hc1_x30_eq : c1.getReg .x30 = I64.ofSignedInt stepRaw := by
    rw [hc1_30, reg_ne hr15 _ (by decide), hs14_x30,
        I64.toSignedInt_ofSignedInt _ ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩]
  -- ADD x30, x6, x30; LUI x31, 2; ADDI x31, x31, 1808; exec_clamp_sym_x30 (13 steps)
  obtain ⟨s16, hs16, hp16', hcd16', hm16', hco16, hr16⟩ :=
    mk_step_reg (by decide) (step_ADD c1 .x30 .x6 .x30 (by rw [hcdc1', hpc1']; exact hc_{i_wadd}))
  have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_wadd + 1}) := by rw [hp16', hpc1']; rfl
  have hcd16 : s16.code = loadWords CODE_BASE candidateWords := by rw [hcd16', hcdc1']
  have hs16_x30 : s16.getReg .x30 = I64.ofSignedInt ((st.weights arm).raw + stepRaw) := by
    rw [reg_eq hr16, hc1_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr15 _ (by decide), reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide),
        reg_ne hr12 _ (by decide), hs11_x6, hc1_x30_eq]
    unfold I64.ofSignedInt; exact (BitVec.ofInt_add (st.weights arm).raw stepRaw).symm
  obtain ⟨s17, hs17, hp17', hcd17', hm17', hco17, hr17⟩ :=
    mk_step_reg (by decide) (step_LUI s16 .x31 2#20 (by rw [hcd16, hp16]; exact hc_{i_wadd + 1}))
  have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_wadd + 2}) := by rw [hp17', hp16]; rfl
  have hcd17 : s17.code = loadWords CODE_BASE candidateWords := by rw [hcd17', hcd16]
  obtain ⟨s18, hs18, hp18', hcd18', hm18', hco18, hr18⟩ :=
    mk_step_reg (by decide) (step_ADDI s17 .x31 .x31 1808#12 (by rw [hcd17, hp17]; exact hc_{i_wadd + 2}))
  have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_cl2}) := by rw [hp18', hp17]; rfl
  have hcd18 : s18.code = loadWords CODE_BASE candidateWords := by rw [hcd18', hcd17]
  obtain ⟨c2, hc2_run, hcdc2, hpc2, hmc2, hc2_30, hc2_o, hcoc2⟩ :=
    exec_clamp_sym_x30 s18 10000 (by omega) (by decide) (by rw [reg_eq hr18, reg_eq hr17]; rfl)
      (by rw [hcd18, hp18]; exact hc_{i_cl2}) (by rw [hcd18, hp18]; exact hc_{i_cl2 + 1})
      (by rw [hcd18, hp18]; exact hc_{i_cl2 + 2}) (by rw [hcd18, hp18]; exact hc_{i_cl2 + 3})
      (by rw [hcd18, hp18]; exact hc_{i_cl2 + 4}) (by rw [hcd18, hp18]; exact hc_{i_cl2 + 5})
      (by rw [hcd18, hp18]; exact hc_{i_cl2 + 6}) (by rw [hcd18, hp18]; exact hc_{i_cl2 + 7})
      (by rw [hcd18, hp18]; exact hc_{i_cl2 + 8}) (by rw [hcd18, hp18]; exact hc_{i_cl2 + 9})
      (by rw [hcd18, hp18]; exact hc_{i_cl2 + 10}) (by rw [hcd18, hp18]; exact hc_{i_cl2 + 11})
      (by rw [hcd18, hp18]; exact hc_{i_cl2 + 12})
  have hpc2' : c2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st}) := by rw [hpc2, hp18]; rfl
  have hcdc2' : c2.code = loadWords CODE_BASE candidateWords := by rw [hcdc2, hcd18]
  let nextWVal := clampInt ((st.weights arm).raw + stepRaw) (-10000) 10000
  have hc2_x30_eq : c2.getReg .x30 = I64.ofSignedInt nextWVal := by
    rw [hc2_30, reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), hs16_x30,
        I64.toSignedInt_ofSignedInt _ ⟨by unfold I64.MIN_INT; omega, by unfold I64.MAX_INT; omega⟩]
  have hc2_x29 : c2.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 * arm.val) := by
    rw [hc2_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide),
        hc1_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr15 _ (by decide), reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), hs10_x29]
  have hc2_x5 : c2.getReg .x5 = BitVec.ofNat 64 st.totalPulls := by
    rw [hc2_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide),
        hc1_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr15 _ (by decide), reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
        reg_ne hr9 _ (by decide), hr8, hs7_x5]
  have hc2_x16 : c2.getReg .x16 = OUT_BASE := by
    rw [hc2_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide),
        hc1_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr15 _ (by decide), reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
        reg_ne hr9 _ (by decide), hr8, hr7, reg_ne hr6 _ (by decide), hr5,
        reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx16]
  have hc2_mem : c2.mem = sp.mem := by
    rw [hmc2, hm18', hm17', hm16', hmc1, hm15', hm14', hm13', hm12', hm11', hm10', hm9', hm8', hm7', hm6', hm5', hm4', hm3', hm2', hm1']
  -- Store updated weight, pulls[arm]+1, totalPulls+1, and return (10 steps)
  have hptr32 : (OUT_BASE + BitVec.ofNat 64 (8 * arm.val)) + BitVec.signExtend 64 32#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (arm.val + 4)) := by
    apply BitVec.eq_of_toNat_eq
    have hout : OUT_BASE.toNat = 0x40004000 := rfl
    have h32 : (BitVec.signExtend 64 32#12).toNat = 32 := rfl
    rw [BitVec.toNat_add, out_slot_toNat arm.val (by omega), h32, out_slot_toNat (arm.val + 4) (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
  have hv_arm32 : isValidAlignedAddr ((OUT_BASE + BitVec.ofNat 64 (8 * arm.val)) + BitVec.signExtend 64 32#12) 8 = true := by
    rw [hptr32, isValidAlignedAddr_eq_true, out_slot_toNat (arm.val + 4) (by omega)]
    have hout : OUT_BASE.toNat = 0x40004000 := rfl
    have hrb : RAM_BASE.toNat = 0x40000000 := rfl
    have hre : RAM_END.toNat = 0x40010000 := rfl
    omega
  obtain ⟨w1, hw1, hpw1', hcdw1', hmw1', hcow1, hrw1⟩ :=
    mk_step_mem (step_SD c2 .x29 .x30 0#12 (by rw [hcdc2', hpc2']; exact hc_{i_obs_st}) (by rw [hc2_x29]; exact hv_arm))
  have hpw1 : w1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 1}) := by rw [hpw1', hpc2']; rfl
  have hcdw1 : w1.code = loadWords CODE_BASE candidateWords := by rw [hcdw1', hcdc2']
  obtain ⟨w2, hw2, hpw2', hcdw2', hmw2', hcow2, hrw2⟩ :=
    mk_step_reg (by decide) (step_LD w1 .x28 .x29 32#12 (by rw [hcdw1, hpw1]; exact hc_{i_obs_st + 1}) (by rw [hrw1, hc2_x29]; exact hv_arm32))
  have hpw2 : w2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 2}) := by rw [hpw2', hpw1]; rfl
  have hcdw2 : w2.code = loadWords CODE_BASE candidateWords := by rw [hcdw2', hcdw1]
  have hw2_x28 : w2.getReg .x28 = BitVec.ofNat 64 (st.pulls arm) := by
    rw [reg_eq hrw2, hmw1', hc2_mem, hrw1, hc2_x29, add_zero_imm, hptr32]
    rw [readDword_writeDword_out_slot _ arm.val (arm.val + 4) _ (by omega) (by omega)]
    have hne : arm.val + 4 ≠ arm.val := by omega
    simp only [hne, ↓reduceIte]
    rw [hout9 (arm.val + 4) (by omega)]
    rcases arm with ⟨idx, hidx⟩
    match idx, hidx with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  obtain ⟨w3, hw3, hpw3', hcdw3', hmw3', hcow3, hrw3⟩ :=
    mk_step_reg (by decide) (step_ADDI w2 .x28 .x28 1#12 (by rw [hcdw2, hpw2]; exact hc_{i_obs_st + 2}))
  have hpw3 : w3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 3}) := by rw [hpw3', hpw2]; rfl
  have hcdw3 : w3.code = loadWords CODE_BASE candidateWords := by rw [hcdw3', hcdw2]
  have hw3_x28 : w3.getReg .x28 = BitVec.ofNat 64 (st.pulls arm + 1) := by
    rw [reg_eq hrw3, hw2_x28]
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨w4, hw4, hpw4', hcdw4', hmw4', hcow4, hrw4⟩ :=
    mk_step_mem (step_SD w3 .x29 .x28 32#12 (by rw [hcdw3, hpw3]; exact hc_{i_obs_st + 3})
      (by rw [reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1, hc2_x29]; exact hv_arm32))
  have hpw4 : w4.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 4}) := by rw [hpw4', hpw3]; rfl
  have hcdw4 : w4.code = loadWords CODE_BASE candidateWords := by rw [hcdw4', hcdw3]
  obtain ⟨w5, hw5, hpw5', hcdw5', hmw5', hcow5, hrw5⟩ :=
    mk_step_reg (by decide) (step_ADDI w4 .x5 .x5 1#12 (by rw [hcdw4, hpw4]; exact hc_{i_obs_st + 4}))
  have hpw5 : w5.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 5}) := by rw [hpw5', hpw4]; rfl
  have hcdw5 : w5.code = loadWords CODE_BASE candidateWords := by rw [hcdw5', hcdw4]
  have hw5_x5 : w5.getReg .x5 = BitVec.ofNat 64 (st.totalPulls + 1) := by
    rw [reg_eq hrw5, hrw4, reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1, hc2_x5]
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.signExtend 64 1#12).toNat = 1 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨w6, hw6, hpw6', hcdw6', hmw6', hcow6, hrw6⟩ :=
    mk_step_mem (step_SD w5 .x16 .x5 64#12 (by rw [hcdw5, hpw5]; exact hc_{i_obs_st + 5})
      (by rw [reg_ne hrw5 _ (by decide), hrw4, reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1, hc2_x16]; decide))
  have hpw6 : w6.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 6}) := by rw [hpw6', hpw5]; rfl
  have hcdw6 : w6.code = loadWords CODE_BASE candidateWords := by rw [hcdw6', hcdw5]
  obtain ⟨w7, hw7, hpw7', hcdw7', hmw7', hcow7, hrw7⟩ :=
    mk_step_reg (by decide) (step_ADDI w6 .x10 .x0 0#12 (by rw [hcdw6, hpw6]; exact hc_{i_obs_st + 6}))
  have hpw7 : w7.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 7}) := by rw [hpw7', hpw6]; rfl
  have hcdw7 : w7.code = loadWords CODE_BASE candidateWords := by rw [hcdw7', hcdw6]
  obtain ⟨w8, hw8, hpw8', hcdw8', hmw8', hcow8, hrw8⟩ :=
    mk_step_reg (by decide) (step_ADDI w7 .x11 .x30 0#12 (by rw [hcdw7, hpw7]; exact hc_{i_obs_st + 7}))
  have hpw8 : w8.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 8}) := by rw [hpw8', hpw7]; rfl
  have hcdw8 : w8.code = loadWords CODE_BASE candidateWords := by rw [hcdw8', hcdw7]
  obtain ⟨w9, hw9, hpw9', hcdw9', hmw9', hcow9, hrw9⟩ :=
    mk_step_reg (by decide) (step_ADDI w8 .x12 .x0 0#12 (by rw [hcdw8, hpw8]; exact hc_{i_obs_st + 8}))
  have hpw9 : w9.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs_st + 9}) := by rw [hpw9', hpw8]; rfl
  have hw9_x1 : w9.getReg .x1 = HALT_ADDR := by
    rw [reg_ne hrw9 _ (by decide), reg_ne hrw8 _ (by decide), reg_ne hrw7 _ (by decide), hrw6,
        reg_ne hrw5 _ (by decide), hrw4, reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1,
        hc2_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr18 _ (by decide), reg_ne hr17 _ (by decide), reg_ne hr16 _ (by decide),
        hc1_o _ (by decide) (by decide) (by decide) (by decide) (by decide),
        reg_ne hr15 _ (by decide), reg_ne hr14 _ (by decide), reg_ne hr13 _ (by decide),
        reg_ne hr12 _ (by decide), reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide),
        reg_ne hr9 _ (by decide), hr8, hr7, reg_ne hr6 _ (by decide), hr5,
        reg_ne hr4 _ (by decide), hr3, reg_ne hr2 _ (by decide), hr1, hx1]
  have hw10_raw := step_JALR w9 .x0 .x1 0#12 (by rw [hcdw9', hcdw8, hpw9]; exact hc_{i_obs_st + 9}) (by rw [hw9_x1]; rfl)
  simp only [MachineState.setReg_x0] at hw10_raw
  obtain ⟨w10, hw10, hpw10', _, hmw10', hcow10, hrw10⟩ := mk_step_pc hw10_raw
  have hrun74 : stepN 74 s0 = some w10 := by
    have h35 := stepN_trans hpro
      (by rw [stepN_cons 14 sp s1 hs1, stepN_cons 13 s1 s2 hs2, stepN_cons 12 s2 s3 hs3, stepN_cons 11 s3 s4 hs4,
              stepN_cons 10 s4 s5 hs5, stepN_cons 9 s5 s6 hs6, stepN_cons 8 s6 s7 hs7, stepN_cons 7 s7 s8 hs8,
              stepN_cons 6 s8 s9 hs9, stepN_cons 5 s9 s10 hs10, stepN_cons 4 s10 s11 hs11, stepN_cons 3 s11 s12 hs12,
              stepN_cons 2 s12 s13 hs13, stepN_cons 1 s13 s14 hs14, stepN_cons 0 s14 s15 hs15, stepN_zero])
    have h51 := stepN_trans (stepN_trans h35 hc1_run)
      (by rw [stepN_cons 2 c1 s16 hs16, stepN_cons 1 s16 s17 hs17, stepN_cons 0 s17 s18 hs18, stepN_zero])
    have h64 := stepN_trans h51 hc2_run
    exact stepN_trans h64
      (by rw [stepN_cons 9 c2 w1 hw1, stepN_cons 8 w1 w2 hw2, stepN_cons 7 w2 w3 hw3, stepN_cons 6 w3 w4 hw4,
              stepN_cons 5 w4 w5 hw5, stepN_cons 4 w5 w6 hw6, stepN_cons 3 w6 w7 hw7, stepN_cons 2 w7 w8 hw8,
              stepN_cons 1 w8 w9 hw9, stepN_cons 0 w9 w10 hw10, stepN_zero])
  have hw_st'_arm : (st'.weights arm).raw = nextWVal := by simp [st', banditObserveStep, nextWVal, stepRaw]
  refine ⟨w10, hrun74, by rw [hpw10', hw9_x1]; rfl, ?_,
    by rw [hrw10, reg_ne hrw9 _ (by decide), reg_ne hrw8 _ (by decide), reg_eq hrw7]; rfl,
    by rw [hrw10, reg_ne hrw9 _ (by decide), reg_eq hrw8, reg_ne hrw7 _ (by decide), hrw6,
           reg_ne hrw5 _ (by decide), hrw4, reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1,
           hc2_x30_eq, add_zero_imm, hw_st'_arm],
    by rw [hrw10, reg_eq hrw9]; rfl, ?_,
    candidate_v3_online_bandit_inv_preserved.2 st arm reward hinv hrLo hrHi hpulls⟩
  · rw [hcow10, hcow9, hcow8, hcow7, hcow6, hcow5, hcow4, hcow3, hcow2, hcow1, hcoc2,
        hco18, hco17, hco16, hcoc1, hco15, hco14, hco13, hco12, hco11, hco10, hco9, hco8,
        hco7, hco6, hco5, hco4, hco3, hco2, hco1, hcop]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one]
  · apply List.ext_getElem
    · simp [readOutWordsAt_length, encodeBanditState]
    · intro j hj1 hj2
      have hj9 : j < 9 := by simp [encodeBanditState] at hj2; exact hj2
      rw [readOutWordsAt_getElem OUT_BASE w10.mem 9 j hj9]
      rw [hmw10', hmw9', hmw8', hmw7', hmw6', hmw5', hmw4', hmw3', hmw2', hmw1', hc2_mem]
      have h64_eq : w5.getReg .x16 + BitVec.signExtend 64 64#12 = OUT_BASE + BitVec.ofNat 64 (8 * 8) := by
        rw [reg_ne hrw5 _ (by decide), hrw4, reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1, hc2_x16]; rfl
      have hw3_29 : w3.getReg .x29 + BitVec.signExtend 64 32#12 = OUT_BASE + BitVec.ofNat 64 (8 * (arm.val + 4)) := by
        rw [reg_ne hrw3 _ (by decide), reg_ne hrw2 _ (by decide), hrw1, hc2_x29, hptr32]
      rw [h64_eq, hw5_x5, hw3_29, hw3_x28, hc2_x29, add_zero_imm, hc2_x30_eq]
      rw [readDword_writeDword_out_slot _ 8 j _ (by decide) hj9]
      rw [readDword_writeDword_out_slot _ (arm.val + 4) j _ (by omega) hj9]
      rw [readDword_writeDword_out_slot _ arm.val j _ (by omega) hj9]
      rw [hout9 j hj9]
      dsimp only [st', banditObserveStep, encodeBanditState, nextWVal, stepRaw]
      rcases arm with ⟨aidx, haidx⟩
      match aidx, haidx, j, hj9 with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _ | 0, _, 8, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _ | 1, _, 8, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _ | 2, _, 8, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _ | 3, _, 8, _ =>
        simp

/-- **Real RV64IM `stepN` Execution Proof for unknown `cmd` rejection:**
    executes `candidateWords` on any `cmd ≠ 0 ∧ cmd ≠ 1`, proving clean halt with
    `x10 = 1` (reject), `x11 = 0`, `x12 = 0`, and unchanged 9-word durable state! -/
theorem candidate_v3_online_bandit_reject_exec (st : BanditState) (cmd a0 a1 a2 : Word)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) :
    let s0 := initMachineState candidateWords (encodeBanditState st) cmd a0 a1 a2
    ∃ s', stepN 27 s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 9) ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWordsAt OUT_BASE s'.mem 9 = encodeBanditState st := by
  intro s0
  obtain ⟨sp, hpro, hcd, hpc, hx1, _, hx12, _, _, _, _, _, _, _, _, hout9, hcop⟩ :=
    exec_prologue st cmd a0 a1 a2
  have hd_raw := step_BNE sp .x12 .x0 {(i_obs - i_disp) * 4 & 0x1FFF}#13
    (by rw [hcd, hpc]; exact hc_{i_disp}) (by decide) (fun _ => by rw [hpc]; rfl)
  have hd_t : (sp.getReg .x12 != sp.getReg .x0) = true := by rw [hx12, MachineState.getReg_x0, bne_iff_ne]; exact h0
  rw [hd_t] at hd_raw; simp only [↓reduceIte] at hd_raw
  obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_pc hd_raw
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs}) := by rw [hp1', hpc]; rfl
  obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ :=
    mk_step_reg (by decide) (step_ADDI s1 .x28 .x0 1#12 (by rw [hcd1', hcd, hp1]; exact hc_{i_obs}))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_obs + 1}) := by rw [hp2', hp1]; rfl
  have hs3_raw := step_BNE s2 .x12 .x28 {(i_rej - (i_obs + 1)) * 4 & 0x1FFF}#13
    (by rw [hcd2', hcd1', hcd, hp2]; exact hc_{i_obs + 1}) (by decide) (fun _ => by rw [hp2]; rfl)
  have hs3_t : (s2.getReg .x12 != s2.getReg .x28) = true := by
    rw [reg_ne hr2 _ (by decide), hr1, hx12, reg_eq hr2]
    have h1v : s1.getReg .x0 + BitVec.signExtend 64 1#12 = 1#64 := rfl
    rw [h1v, bne_iff_ne]; exact h1
  rw [hs3_t] at hs3_raw; simp only [↓reduceIte] at hs3_raw
  obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_pc hs3_raw
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej}) := by rw [hp3', hp2]; rfl
  have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2', hcd1', hcd]
  obtain ⟨r1, hr1s, hpr1', hcdr1', hmr1', hcor1, hrr1⟩ :=
    mk_step_reg (by decide) (step_ADDI s3 .x10 .x0 1#12 (by rw [hcd3, hp3]; exact hc_{i_rej}))
  have hpr1 : r1.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej + 1}) := by rw [hpr1', hp3]; rfl
  obtain ⟨r2, hr2s, hpr2', hcdr2', hmr2', hcor2, hrr2⟩ :=
    mk_step_reg (by decide) (step_ADDI r1 .x11 .x0 0#12 (by rw [hcdr1', hcd3, hpr1]; exact hc_{i_rej + 1}))
  have hpr2 : r2.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej + 2}) := by rw [hpr2', hpr1]; rfl
  obtain ⟨r3, hr3s, hpr3', hcdr3', hmr3', hcor3, hrr3⟩ :=
    mk_step_reg (by decide) (step_ADDI r2 .x12 .x0 0#12 (by rw [hcdr2', hcdr1', hcd3, hpr2]; exact hc_{i_rej + 2}))
  have hpr3 : r3.pc = CODE_BASE + BitVec.ofNat 64 (4 * {i_rej + 3}) := by rw [hpr3', hpr2]; rfl
  have hr3_x1 : r3.getReg .x1 = HALT_ADDR := by
    rw [reg_ne hrr3 _ (by decide), reg_ne hrr2 _ (by decide), reg_ne hrr1 _ (by decide),
        hr3, reg_ne hr2 _ (by decide), hr1, hx1]
  have hr4_raw := step_JALR r3 .x0 .x1 0#12 (by rw [hcdr3', hcdr2', hcdr1', hcd3, hpr3]; exact hc_{i_rej + 3}) (by rw [hr3_x1]; rfl)
  simp only [MachineState.setReg_x0] at hr4_raw
  obtain ⟨r4, hr4s, hpr4', _, hmr4', hcor4, hrr4⟩ := mk_step_pc hr4_raw
  refine ⟨r4,
    stepN_trans hpro (by rw [stepN_cons 6 sp s1 hs1, stepN_cons 5 s1 s2 hs2, stepN_cons 4 s2 s3 hs3,
                             stepN_cons 3 s3 r1 hr1s, stepN_cons 2 r1 r2 hr2s, stepN_cons 1 r2 r3 hr3s,
                             stepN_cons 0 r3 r4 hr4s, stepN_zero]),
    by rw [hpr4', hr3_x1]; rfl, ?_,
    by rw [hrr4, reg_ne hrr3 _ (by decide), reg_ne hrr2 _ (by decide), reg_eq hrr1]; rfl,
    by rw [hrr4, reg_ne hrr3 _ (by decide), reg_eq hrr2]; rfl,
    by rw [hrr4, reg_eq hrr3]; rfl, ?_⟩
  · rw [hcor4, hcor3, hcor2, hcor1, hco3, hco2, hco1, hcop]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one]
  · apply List.ext_getElem
    · simp [readOutWordsAt_length, encodeBanditState]
    · intro j hj1 hj2
      have hj9 : j < 9 := by simp [encodeBanditState] at hj2; exact hj2
      rw [readOutWordsAt_getElem OUT_BASE r4.mem 9 j hj9, hmr4', hmr3', hmr2', hmr1', hm3', hm2', hm1']
      exact hout9 j hj9

/-- CostBound validity, v3 code capacity (`MAX_V3_CODE_WORDS`), step budget (`≤ {budget_const}`),
    and exact unit probability mass of `banditUniformArms`. -/
theorem candidate_v3_online_bandit_binary_valid :
    candidateCostBound.valid ∧
    candidateWords.length ≤ MAX_V3_CODE_WORDS ∧
    candidateCostBound.totalSteps 9 ≤ {budget_const} ∧
    NNRat.equiv (probOf banditUniformArms (fun _ => true)) NNRat.one :=
  ⟨by decide, by decide, by decide, probOf_true banditUniformArms⟩
"""
    return words, cost, sol


def compile_v3_causal_pricing(spec: ParsedSpec) -> Tuple[List[int], CostBound, str]:
    """Compile `specs/v3/causal_pricing.wrela` to a real seed-free 12-instruction RV64IM binary
    with full `stepN` soundness, universal entropy independence, Core #7 interventional
    monotonicity under `do(price = price + 100)`, counterfactual fairness under
    `do(protected_group = g')`, and `WithinBudget` (`≤ 256`)."""
    budget_const = spec.budget["constVal"]
    # Pure ABI scalar args (0 arrays):
    #   x11 = price (Fixed<100>), x12 = protected_group (U64, structurally unread!),
    #   x13 = demand_signal (Fixed<100>), x14 = base_cost (Fixed<100>)
    # Outputs:
    #   quoted_price    = price                              ∈ [base_cost, 10 * base_cost]
    #   expected_demand = (1000 - (price * 100) / base_cost) + demand_signal / 100 ∈ [0, 1000]
    a = _V3SymAsm()
    a.emit("ADDI", 5, 0, 100)       # 0:  x5 = 100
    a.emit("MUL",  6, 11, 5)        # 1:  x6 = price * 100
    a.emit("DIVU", 6, 6, 14)        # 2:  x6 = (price * 100) / base_cost ∈ [100, 1000]
    a.emit("ADDI", 7, 0, 1000)      # 3:  x7 = 1000
    a.emit("SUB",  6, 7, 6)         # 4:  x6 = 1000 - ratio ∈ [0, 900]
    a.emit("DIVU", 7, 13, 5)        # 5:  x7 = demand_signal / 100 ∈ [0, 100]
    a.emit("ADD",  6, 6, 7)         # 6:  x6 = expected_demand ∈ [0, 1000]
    a.emit("SD",  16, 11, 0)        # 7:  OUT_BASE[0] = quoted_price
    a.emit("SD",  16, 6, 8)         # 8:  OUT_BASE[1] = expected_demand
    a.emit("ADDI", 10, 11, 0)       # 9:  x10 = quoted_price
    a.emit("ADDI", 11, 6, 0)        # 10: x11 = expected_demand
    a.emit("JALR", 0, 1, 0)         # 11: ret to HALT_ADDR

    words, leans = a.resolve()
    cost = CostBound.linear(0, 6, 0, 2, 0, 1, 0, 3)
    words_lean = fmt_words_lean(words)
    cost_lean = cost.to_lean()
    fetch_block = _V3SymAsm.emit_fetch_lemmas(leans, include_fetch_at=False)

    sol = f"""import Wrela.Constitution.Bridge
import Wrela.Constitution.SpecBridge
import Wrela.Core.DataAndStreams

open Wrela.Semantics
open Wrela.Isa.Rv64
open Wrela.Constitution
open Wrela.Constitution.SpecBridge
open Wrela.Core.DataAndStreams

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : Wrela.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl
{STEP_OPAQUE_HELPERS}
{COMMON_PURE_HELPERS}
{fetch_block}
/-- Admissible input domain of `specs/v3/causal_pricing.wrela`. -/
def ValidCausalInput (price group signal baseCost : Nat) : Prop :=
  100 ≤ baseCost ∧ baseCost ≤ 100000 ∧
  baseCost ≤ price ∧ price ≤ 10 * baseCost ∧
  group < 4 ∧ signal ≤ 10000

/-- Reference float-free causal pricing policy:
    `quoted_price = price`, `expected_demand = (1000 - (price * 100) / baseCost) + signal / 100`. -/
def causalQuotedPrice (price : Nat) : Nat := price

def causalExpectedDemand (price signal baseCost : Nat) : Nat :=
  (1000 - (price * 100) / baseCost) + signal / 100

theorem causalExpectedDemand_bounds (price group signal baseCost : Nat)
    (hv : ValidCausalInput price group signal baseCost) :
    causalExpectedDemand price signal baseCost ≤ 1000 ∧
    100 ≤ (price * 100) / baseCost ∧ (price * 100) / baseCost ≤ 1000 := by
  obtain ⟨hbLo, _, hpLo, hpHi, _, hsHi⟩ := hv
  have hlo : 100 ≤ (price * 100) / baseCost := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hhi : (price * 100) / baseCost ≤ 1000 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  have hsig : signal / 100 ≤ 100 := by omega
  unfold causalExpectedDemand
  exact ⟨by omega, hlo, hhi⟩

/-- Core #7 Interventional Monotonicity under `do(price = price + fixed_raw(100))`:
    increasing price by `100` (`$1.00`) never increases `expected_demand`. -/
theorem causal_pricing_interventional_monotonicity
    (price group signal baseCost : Nat)
    (hv : ValidCausalInput price group signal baseCost)
    (_hv2 : price + 100 ≤ 10 * baseCost) :
    causalExpectedDemand (price + 100) signal baseCost ≤
      causalExpectedDemand price signal baseCost := by
  obtain ⟨hbLo, _, _, _, _, _⟩ := hv
  have hdiv : (price * 100) / baseCost ≤ ((price + 100) * 100) / baseCost :=
    Nat.div_le_div_right (by omega)
  unfold causalExpectedDemand
  omega

/-- Core #7 Counterfactual Fairness under `do(protected_group = g2)`:
    intervening on `protected_group` leaves `quoted_price` (and `expected_demand`) identical. -/
theorem causal_pricing_counterfactual_fairness
    (price g1 g2 signal baseCost : Nat)
    (_hv1 : ValidCausalInput price g1 signal baseCost)
    (_hv2 : ValidCausalInput price g2 signal baseCost) :
    causalQuotedPrice price = causalQuotedPrice price ∧
    causalExpectedDemand price signal baseCost = causalExpectedDemand price signal baseCost :=
  ⟨rfl, rfl⟩

/-- Full RV64IM `stepN` soundness for `causal_pricing`, universally quantified over ALL
    hardware Zkr `entropyTape`s and `seedOpstTape`s via `stepN_independent_of_entropy`! -/
theorem candidate_v3_causal_pricing_correct
    (price group signal baseCost : Nat)
    (hv : ValidCausalInput price group signal baseCost)
    (entropyTape : Nat → Word) (seedOpstTape : Nat → SeedOpst) :
    candidateCostBound.valid ∧
    candidateWords.length ≤ MAX_V3_CODE_WORDS ∧
    candidateCostBound.totalSteps 1 ≤ {budget_const} ∧
    ∃ steps s',
      stepN steps (initPureState candidateWords
        {{ arrays := [], scalars := [BitVec.ofNat 64 price, BitVec.ofNat 64 group,
                                     BitVec.ofNat 64 signal, BitVec.ofNat 64 baseCost] }}
        entropyTape seedOpstTape) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 1) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (causalQuotedPrice price) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (causalExpectedDemand price signal baseCost) ∧
      readOutWordsAt OUT_BASE s'.mem 2 =
        [BitVec.ofNat 64 (causalQuotedPrice price), BitVec.ofNat 64 (causalExpectedDemand price signal baseCost)] := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  obtain ⟨hbLo, hbHi, hpLo, hpHi, hgLt, hsHi⟩ := hv
  have ⟨hdemLe, hratLo, hratHi⟩ := causalExpectedDemand_bounds price group signal baseCost ⟨hbLo, hbHi, hpLo, hpHi, hgLt, hsHi⟩
  let inp : PureInput := {{ arrays := [], scalars := [BitVec.ofNat 64 price, BitVec.ofNat 64 group,
                                                       BitVec.ofNat 64 signal, BitVec.ofNat 64 baseCost] }}
  let s0 := initPureState candidateWords inp
  have hdef : ∃ steps s',
      stepN steps s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 1) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (causalQuotedPrice price) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (causalExpectedDemand price signal baseCost) ∧
      readOutWordsAt OUT_BASE s'.mem 2 =
        [BitVec.ofNat 64 (causalQuotedPrice price), BitVec.ofNat 64 (causalExpectedDemand price signal baseCost)] := by
    have hs0_x1  : s0.getReg .x1  = HALT_ADDR := rfl
    have hs0_x11 : s0.getReg .x11 = BitVec.ofNat 64 price := by simp [s0, inp, initPureState, initPureStateAtFrame, initPureRegsAt, pureMetaArgs, MachineState.getReg]
    have hs0_x13 : s0.getReg .x13 = BitVec.ofNat 64 signal := by simp [s0, inp, initPureState, initPureStateAtFrame, initPureRegsAt, pureMetaArgs, MachineState.getReg]
    have hs0_x14 : s0.getReg .x14 = BitVec.ofNat 64 baseCost := by simp [s0, inp, initPureState, initPureStateAtFrame, initPureRegsAt, pureMetaArgs, MachineState.getReg]
    have hs0_x16 : s0.getReg .x16 = OUT_BASE := rfl
    obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ :=
      mk_step_reg (by decide) (step_ADDI s0 .x5 .x0 100#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hc_0))
    have hp1 : s1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
    have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
    have hs1_x5 : s1.getReg .x5 = 100#64 := by rw [reg_eq hr1]; rfl
    obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ :=
      mk_step_reg (by decide) (step_MUL s1 .x6 .x11 .x5 (by rw [hcd1, hp1]; exact hc_1))
    have hp2 : s2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
    have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
    have hs2_x6 : s2.getReg .x6 = BitVec.ofNat 64 (price * 100) := by
      rw [reg_eq hr2, reg_ne hr1 _ (by decide), hs0_x11, hs1_x5]
      apply BitVec.eq_of_toNat_eq
      have h100 : (100#64 : Word).toNat = 100 := rfl
      have hpm : price % 2 ^ 64 = price := Nat.mod_eq_of_lt (by omega)
      have hpm2 : (price * 100) % 2 ^ 64 = price * 100 := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h100, hpm, hpm2]
    obtain ⟨s3, hs3, hp3', hcd3', _, hco3, hr3⟩ :=
      mk_step_reg (by decide) (step_DIVU s2 .x6 .x6 .x14 (by rw [hcd2, hp2]; exact hc_2))
    have hp3 : s3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
    have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
    have hs3_x6 : s3.getReg .x6 = BitVec.ofNat 64 ((price * 100) / baseCost) := by
      rw [reg_eq hr3, hs2_x6, reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hs0_x14]
      unfold rvDivu64
      have hne0 : (BitVec.ofNat 64 baseCost == 0#64) = false := by
        apply beq_false_of_ne; intro hz
        have := congrArg BitVec.toNat hz
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have hpm2 : (price * 100) % 2 ^ 64 = price * 100 := Nat.mod_eq_of_lt (by omega)
      have hbm : baseCost % 2 ^ 64 = baseCost := Nat.mod_eq_of_lt (by omega)
      have hrm : ((price * 100) / baseCost) % 2 ^ 64 = (price * 100) / baseCost := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, hpm2, hbm, hrm]
    obtain ⟨s4, hs4, hp4', hcd4', _, hco4, hr4⟩ :=
      mk_step_reg (by decide) (step_ADDI s3 .x7 .x0 1000#12 (by rw [hcd3, hp3]; exact hc_3))
    have hp4 : s4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
    have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
    have hs4_x7 : s4.getReg .x7 = 1000#64 := by rw [reg_eq hr4]; rfl
    obtain ⟨s5, hs5, hp5', hcd5', _, hco5, hr5⟩ :=
      mk_step_reg (by decide) (step_SUB s4 .x6 .x7 .x6 (by rw [hcd4, hp4]; exact hc_4))
    have hp5 : s5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
    have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
    have hs5_x6 : s5.getReg .x6 = BitVec.ofNat 64 (1000 - (price * 100) / baseCost) := by
      rw [reg_eq hr5, hs4_x7, reg_ne hr4 _ (by decide), hs3_x6]
      apply BitVec.eq_of_toNat_eq
      have h1000 : (1000#64 : Word).toNat = 1000 := rfl
      have hrm : ((price * 100) / baseCost) % 2 ^ 64 = (price * 100) / baseCost := Nat.mod_eq_of_lt (by omega)
      have hdm : (1000 - (price * 100) / baseCost) % 2 ^ 64 = 1000 - (price * 100) / baseCost := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_sub, h1000, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hrm, hdm]
      omega
    obtain ⟨s6, hs6, hp6', hcd6', _, hco6, hr6⟩ :=
      mk_step_reg (by decide) (step_DIVU s5 .x7 .x13 .x5 (by rw [hcd5, hp5]; exact hc_5))
    have hp6 : s6.pc = CODE_BASE + 24#64 := by rw [hp6', hp5]; rfl
    have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
    have hs6_x7 : s6.getReg .x7 = BitVec.ofNat 64 (signal / 100) := by
      rw [reg_eq hr6,
          reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide),
          reg_ne hr2 _ (by decide), reg_ne hr1 _ (by decide), hs0_x13,
          reg_ne hr5 _ (by decide), reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide),
          reg_ne hr2 _ (by decide), hs1_x5]
      unfold rvDivu64
      have hne0 : ((100#64 : Word) == 0#64) = false := rfl
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      have h100 : (100#64 : Word).toNat = 100 := rfl
      have hsm : signal % 2 ^ 64 = signal := Nat.mod_eq_of_lt (by omega)
      have hqm : (signal / 100) % 2 ^ 64 = signal / 100 := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, h100, hsm, hqm]
    obtain ⟨s7, hs7, hp7', hcd7', _, hco7, hr7⟩ :=
      mk_step_reg (by decide) (step_ADD s6 .x6 .x6 .x7 (by rw [hcd6, hp6]; exact hc_6))
    have hp7 : s7.pc = CODE_BASE + 28#64 := by rw [hp7', hp6]; rfl
    have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
    have hs7_x6 : s7.getReg .x6 = BitVec.ofNat 64 (causalExpectedDemand price signal baseCost) := by
      rw [reg_eq hr7, reg_ne hr6 _ (by decide), hs5_x6, hs6_x7]
      apply BitVec.eq_of_toNat_eq
      unfold causalExpectedDemand
      have hdm : (1000 - (price * 100) / baseCost) % 2 ^ 64 = 1000 - (price * 100) / baseCost := Nat.mod_eq_of_lt (by omega)
      have hqm : (signal / 100) % 2 ^ 64 = signal / 100 := Nat.mod_eq_of_lt (by omega)
      have htm : (1000 - (price * 100) / baseCost + signal / 100) % 2 ^ 64 =
          1000 - (price * 100) / baseCost + signal / 100 := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hdm, hqm, htm]
    have hs7_x16 : s7.getReg .x16 = OUT_BASE := by
      rw [reg_ne hr7 _ (by decide), reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide),
          reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide),
          reg_ne hr1 _ (by decide), hs0_x16]
    have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 price := by
      rw [reg_ne hr7 _ (by decide), reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide),
          reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide),
          reg_ne hr1 _ (by decide), hs0_x11]
    obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8⟩ :=
      mk_step_mem (step_SD s7 .x16 .x11 0#12 (by rw [hcd7, hp7]; exact hc_7) (by rw [hs7_x16]; decide))
    have hp8 : s8.pc = CODE_BASE + 32#64 := by rw [hp8', hp7]; rfl
    have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
    obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9⟩ :=
      mk_step_mem (step_SD s8 .x16 .x6 8#12 (by rw [hcd8, hp8]; exact hc_8) (by rw [hr8, hs7_x16]; decide))
    have hp9 : s9.pc = CODE_BASE + 36#64 := by rw [hp9', hp8]; rfl
    have hcd9 : s9.code = loadWords CODE_BASE candidateWords := by rw [hcd9', hcd8]
    obtain ⟨s10, hs10, hp10', hcd10', hm10', hco10, hr10⟩ :=
      mk_step_reg (by decide) (step_ADDI s9 .x10 .x11 0#12 (by rw [hcd9, hp9]; exact hc_9))
    have hp10 : s10.pc = CODE_BASE + 40#64 := by rw [hp10', hp9]; rfl
    have hcd10 : s10.code = loadWords CODE_BASE candidateWords := by rw [hcd10', hcd9]
    obtain ⟨s11, hs11, hp11', hcd11', hm11', hco11, hr11⟩ :=
      mk_step_reg (by decide) (step_ADDI s10 .x11 .x6 0#12 (by rw [hcd10, hp10]; exact hc_10))
    have hp11 : s11.pc = CODE_BASE + 44#64 := by rw [hp11', hp10]; rfl
    have hs11_x1 : s11.getReg .x1 = HALT_ADDR := by
      rw [reg_ne hr11 _ (by decide), reg_ne hr10 _ (by decide), hr9, hr8,
          reg_ne hr7 _ (by decide), reg_ne hr6 _ (by decide), reg_ne hr5 _ (by decide),
          reg_ne hr4 _ (by decide), reg_ne hr3 _ (by decide), reg_ne hr2 _ (by decide),
          reg_ne hr1 _ (by decide), hs0_x1]
    have hs12_raw := step_JALR s11 .x0 .x1 0#12 (by rw [hcd11', hcd10, hp11]; exact hc_11) (by rw [hs11_x1]; rfl)
    simp only [MachineState.setReg_x0] at hs12_raw
    obtain ⟨s12, hs12, hp12', _, hm12', hco12, hr12⟩ := mk_step_pc hs12_raw
    refine ⟨12, s12,
      by rw [stepN_cons 11 s0 s1 hs1, stepN_cons 10 s1 s2 hs2, stepN_cons 9 s2 s3 hs3,
             stepN_cons 8 s3 s4 hs4, stepN_cons 7 s4 s5 hs5, stepN_cons 6 s5 s6 hs6,
             stepN_cons 5 s6 s7 hs7, stepN_cons 4 s7 s8 hs8, stepN_cons 3 s8 s9 hs9,
             stepN_cons 2 s9 s10 hs10, stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero],
      by rw [hp12', hs11_x1]; rfl, ?_, ?_, ?_, ?_⟩
    · rw [hco12, hco11, hco10, hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, s0]
    · rw [hr12, reg_ne hr11 _ (by decide), reg_eq hr10, hr9, hr8, hs7_x11, add_zero_imm]; rfl
    · rw [hr12, reg_eq hr11, reg_ne hr10 _ (by decide), hr9, hr8, hs7_x6, add_zero_imm]
    · have hmem : s12.mem = writeDword (writeDword s7.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (BitVec.ofNat 64 price))
          (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (BitVec.ofNat 64 (causalExpectedDemand price signal baseCost)) := by
        rw [hm12', hm11', hm10', hm9', hm8', hr8, hr8, hs7_x16, hs7_x11, hs7_x6]; rfl
      change [readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
              readDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1))] = _
      rw [hmem, readDword_writeDword_disjoint _ _ _ _ (by decide) (by decide) (by decide),
          readDword_writeDword_same, readDword_writeDword_same]; rfl
  obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hout⟩ := hdef
  have hcode : CodeNoSeed s0.code := codeNoSeed_loadWords CODE_BASE candidateWords candidateWords_noSeed
  obtain ⟨s2', hrun2, hregs, hmem, hpc2, hcost2, _⟩ :=
    stepN_independent_of_entropy hcode hrun entropyTape seedOpstTape
  have hreg : ∀ r, s2'.getReg r = s'.getReg r := fun r => by unfold MachineState.getReg; rw [hregs]
  exact ⟨steps, s2', hrun2, hpc2.trans hpc, by rw [hcost2]; exact hcost,
    by rw [hreg, hx10], by rw [hreg, hx11], by rw [hmem]; exact hout⟩
"""
    return words, cost, sol


# ---------------------------------------------------------------------------
# Compiler dispatch & CLI
# ---------------------------------------------------------------------------

def _compile_spec_inner(
    spec: ParsedSpec,
    opt: str,
    stdlib: Optional[str],
    target: str = "rv64im",
) -> Tuple[List[int], CostBound, str]:
    fam = spec.task_family
    if target == "rv64im_zbb":
        if fam == "seats":
            return compile_seats_zbb(spec)
        raise RuntimeError(
            f"--target rv64im_zbb is not supported for task family '{fam}' "
            f"(param={spec.task_param}); refusing silent scalar rv64im fallback"
        )
    if target == "rv64imv":
        if fam == "dot_product":
            return compile_dot_product_rvv(spec)
        raise RuntimeError(
            f"--target rv64imv is not supported for task family '{fam}'; "
            "refusing silent scalar rv64im fallback"
        )
    if fam == "v3_bytes_filter":
        return compile_v3_bytes_filter(spec)
    if fam == "v3_rmq_pg_worker":
        return compile_v3_rmq_pg_worker(spec)
    if fam == "v3_sealed_auction":
        return compile_v3_sealed_auction(spec)
    if fam == "v3_dbsp_running_sum":
        return compile_v3_dbsp_running_sum(spec)
    if fam == "v3_ml_scorer":
        return compile_v3_ml_scorer(spec)
    if fam == "v3_online_bandit":
        return compile_v3_online_bandit(spec)
    if fam == "v3_causal_pricing":
        return compile_v3_causal_pricing(spec)
    if fam in ("argmin", "argmax"):
        if opt == "naive":
            return compile_extremum_naive(spec)
        if stdlib and (spec.task_param in ("smallest", "any")):
            return compile_extremum_fast_stdlib(spec, stdlib)
        return compile_extremum_fast_standalone(spec)
    elif fam == "contains":
        if stdlib == "WrelaSymExec":
            return compile_contains_stdlib(spec, stdlib)
        return compile_contains_standalone(spec)
    elif fam == "firstIndex":
        return compile_first_index(spec)
    elif fam == "countPred":
        return compile_count_pred(spec)
    elif fam == "sumMod64":
        return compile_sum_mod64(spec)
    elif fam == "is_sorted":
        if stdlib == "WrelaSymExec":
            return compile_is_sorted_stdlib(spec, stdlib)
        return compile_is_sorted_standalone(spec)
    elif fam == "binary_search":
        return compile_binary_search(spec)
    elif fam == "dot_product":
        return compile_dot_product(spec)
    elif fam == "seats":
        return compile_seats(spec)
    elif fam == "ledger":
        return compile_ledger(spec)
    elif fam == "rate_limiter":
        return compile_rate_limiter(spec)
    elif fam == "echo_ledger":
        return compile_echo_ledger(spec)
    raise RuntimeError(f"unsupported task family: {fam}")


def compile_spec(
    spec: ParsedSpec,
    opt: str,
    stdlib: Optional[str],
    target: str = "rv64im",
) -> Tuple[List[int], CostBound, str]:
    words, cost, sol = _compile_spec_inner(spec, opt, stdlib, target=target)
    sol = _inject_fast_noseed(sol, words)
    return words, cost, sol


def main(argv: List[str]) -> int:
    parser = argparse.ArgumentParser(
        description="Wrela v2/v3 Stage-1 untrusted RV64IM / Zbb / RVV compiler & Lean 4 proof generator"
    )
    parser.add_argument("spec_path", help="Path to input .wrela specification file")
    parser.add_argument("--out", required=True, help="Output directory for prog.bin, cost.txt, Solution.lean")
    parser.add_argument("--opt", choices=["naive", "fast"], default="fast", help="Optimization profile (default: fast)")
    parser.add_argument("--stdlib", default=None, help="Optional Lean stdlib module name (e.g. WrelaSymExec, WrelaRv64Lib)")
    parser.add_argument(
        "--target",
        choices=["rv64im", "rv64im_zbb", "rv64imv"],
        default="rv64im",
        help="Target ISA backend (default: rv64im)",
    )
    args = parser.parse_args(argv)

    root = find_repo_root()
    spec_path = Path(args.spec_path)
    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)

    spec = load_spec(spec_path, root)
    words, cost, sol_lean = compile_spec(spec, args.opt, args.stdlib, target=args.target)

    bin_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
    (out_dir / "prog.bin").write_bytes(bin_bytes)
    (out_dir / "cost.txt").write_text(cost.to_csv() + "\n", encoding="utf-8")
    (out_dir / "Solution.lean").write_text(sol_lean, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
