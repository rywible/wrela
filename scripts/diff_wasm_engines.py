#!/usr/bin/env python3
"""
4-Engine Differential Oracle for `wasm_int` (`WrelaTargets.Isa.Wasm`).

Executes the EXACT SAME `.wasm` binary bytes across FOUR independent runners:
  1. Lean `wasm_diff_runner` (`WrelaTargets.Isa.Wasm` — Tier 0B formal model)
  2. W3C reference interpreter (`wasm`)
  3. `wasmtime` (`-W simd=n -W relaxed-simd=n ...`)
  4. `node` (V8)

Suites:
  A. Deterministic seeded well-typed program generator (`--count N`, default 220)
     covering ALL 102 `wasm_int` instructions across i32/i64 arithmetic,
     comparisons, bitops, shifts/rotates, conversions, all scalar load/store
     widths & unaligned offsets, memory.size, locals, block/loop/if/else/br/
     br_if/return/call/drop/select, and runtime traps.
  B. Directed edge-case suite: all 8 zero-divisor traps, INT32_MIN/-1 &
     INT64_MIN/-1 traps, INT_MIN%-1 == 0, shift/rotate masking (0/31/32/33/63/
     64/65/-1), clz/ctz/popcnt boundaries, unaligned last-valid-byte vs 1-byte
     OOB traps, 32-bit addr+offset non-wrapping overflow OOB trap, nested
     structured control, polymorphic unreachable stack, recursive direct call.
  C. Malformed binary & validation-error negative corpus (rejected by Lean AND
     by all 3 general Wasm engines).
  D. Valid general Wasm OUT-OF-PROFILE negative corpus (floats, SIMD, shared
     memory, unbounded memory, memory.grow, imports, start, table/call_indirect,
     globals, data section, overlong LEB128, >MAX_WASM_PAGES) — strictly rejected
     by Lean `wasm_int` even when general Wasm engines accept them.
  E. Dynamic `Lean.collectAxioms` audit across ALL constants in
     `WrelaTargets.Isa.Wasm` (0 `sorryAx`, strictly <= `{propext, Quot.sound,
     Classical.choice}`, 0 warnings, 0 forbidden source tokens).

Requires ZERO unexplained discrepancies. Records exact seed, bytes, and per-engine
outputs on any mismatch.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_diff_runner"
WASM_LEAN_PATH = REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "Wasm.lean"

INT32_MIN = -2147483648
INT32_MAX = 2147483647
INT64_MIN = -9223372036854775808
INT64_MAX = 9223372036854775807

ALL_102_INSTRS = {
    # Control (11)
    "unreachable", "nop", "block", "loop", "if", "br", "br_if", "return", "call", "drop", "select",
    # Locals (3)
    "local.get", "local.set", "local.tee",
    # Memory (20)
    "i32.load", "i64.load",
    "i32.load8_s", "i32.load8_u", "i32.load16_s", "i32.load16_u",
    "i64.load8_s", "i64.load8_u", "i64.load16_s", "i64.load16_u",
    "i64.load32_s", "i64.load32_u",
    "i32.store", "i64.store", "i32.store8", "i32.store16",
    "i64.store8", "i64.store16", "i64.store32",
    "memory.size",
    # Constants (2)
    "i32.const", "i64.const",
    # i32 ops (29)
    "i32.eqz", "i32.eq", "i32.ne", "i32.lt_s", "i32.lt_u",
    "i32.gt_s", "i32.gt_u", "i32.le_s", "i32.le_u", "i32.ge_s", "i32.ge_u",
    "i32.clz", "i32.ctz", "i32.popcnt",
    "i32.add", "i32.sub", "i32.mul", "i32.div_s", "i32.div_u", "i32.rem_s", "i32.rem_u",
    "i32.and", "i32.or", "i32.xor", "i32.shl", "i32.shr_s", "i32.shr_u", "i32.rotl", "i32.rotr",
    # i64 ops (29)
    "i64.eqz", "i64.eq", "i64.ne", "i64.lt_s", "i64.lt_u",
    "i64.gt_s", "i64.gt_u", "i64.le_s", "i64.le_u", "i64.ge_s", "i64.ge_u",
    "i64.clz", "i64.ctz", "i64.popcnt",
    "i64.add", "i64.sub", "i64.mul", "i64.div_s", "i64.div_u", "i64.rem_s", "i64.rem_u",
    "i64.and", "i64.or", "i64.xor", "i64.shl", "i64.shr_s", "i64.shr_u", "i64.rotl", "i64.rotr",
    # Conversions (8)
    "i32.wrap_i64", "i64.extend_i32_s", "i64.extend_i32_u",
    "i32.extend8_s", "i32.extend16_s", "i64.extend8_s", "i64.extend16_s", "i64.extend32_s",
}
assert len(ALL_102_INSTRS) == 102

# ---------------------------------------------------------------------------
# Canonical Wasm Binary Encoder
# ---------------------------------------------------------------------------
TY_I32 = 0x7F
TY_I64 = 0x7E
TY_F32 = 0x7D
TY_F64 = 0x7C
TY_V128 = 0x7B
BT_VOID = 0x40


def u32_leb(n: int) -> bytes:
    assert 0 <= n < (1 << 32), f"u32 out of range: {n}"
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def s_leb(val: int) -> bytes:
    out = bytearray()
    while True:
        b = val & 0x7F
        val >>= 7
        if (val == 0 and (b & 0x40) == 0) or (val == -1 and (b & 0x40) != 0):
            out.append(b)
            return bytes(out)
        out.append(b | 0x80)


def s32_leb(val: int) -> bytes:
    val = ((val + (1 << 31)) & 0xFFFFFFFF) - (1 << 31)
    return s_leb(val)


def s64_leb(val: int) -> bytes:
    val = ((val + (1 << 63)) & 0xFFFFFFFFFFFFFFFF) - (1 << 63)
    return s_leb(val)


def vec(items: list[bytes]) -> bytes:
    return u32_leb(len(items)) + b"".join(items)


def enc_name(s: str) -> bytes:
    raw = s.encode("utf-8")
    return u32_leb(len(raw)) + raw


def enc_section(sec_id: int, payload: bytes) -> bytes:
    return bytes([sec_id]) + u32_leb(len(payload)) + payload


def enc_functype(params: list[int], results: list[int]) -> bytes:
    return bytes([0x60]) + u32_leb(len(params)) + bytes(params) + u32_leb(len(results)) + bytes(results)


def enc_body(locals_decl: list[tuple[int, int]], body_bytes: bytes) -> bytes:
    loc_vec = vec([u32_leb(cnt) + bytes([ty]) for cnt, ty in locals_decl])
    payload = loc_vec + body_bytes + b"\x0B"
    return u32_leb(len(payload)) + payload


def build_module(
    types: list[tuple[list[int], list[int]]],
    funcs: list[int],
    codes: list[tuple[list[tuple[int, int]], bytes]],
    exports: list[tuple[str, int, int]],
    memory: tuple[int, int] | None = None,
) -> bytes:
    out = bytearray(b"\x00asm\x01\x00\x00\x00")
    if types:
        out += enc_section(1, vec([enc_functype(p, r) for p, r in types]))
    if funcs:
        out += enc_section(3, vec([u32_leb(t) for t in funcs]))
    if memory is not None:
        min_p, max_p = memory
        out += enc_section(5, vec([b"\x01" + u32_leb(min_p) + u32_leb(max_p)]))
    if exports:
        out += enc_section(7, vec([enc_name(name) + bytes([kind]) + u32_leb(idx) for name, kind, idx in exports]))
    if codes:
        out += enc_section(10, vec([enc_body(locs, b) for locs, b in codes]))
    return bytes(out)


# Instruction constructors with coverage tracking
class CodeBuilder:
    def __init__(self, cov: set[str] | None = None):
        self.buf = bytearray()
        self.cov = cov

    def _hit(self, name: str) -> None:
        if self.cov is not None:
            self.cov.add(name)

    def raw(self, bs: bytes) -> "CodeBuilder":
        self.buf += bs
        return self

    def op(self, name: str, byte_val: int) -> "CodeBuilder":
        self._hit(name)
        self.buf.append(byte_val)
        return self

    def unreachable(self) -> "CodeBuilder": return self.op("unreachable", 0x00)
    def nop(self) -> "CodeBuilder": return self.op("nop", 0x01)

    def block(self, bt: int, inner: bytes) -> "CodeBuilder":
        self._hit("block")
        self.buf += bytes([0x02, bt]) + inner + b"\x0B"
        return self

    def loop(self, bt: int, inner: bytes) -> "CodeBuilder":
        self._hit("loop")
        self.buf += bytes([0x03, bt]) + inner + b"\x0B"
        return self

    def if_(self, bt: int, then_b: bytes, else_b: bytes | None = None) -> "CodeBuilder":
        self._hit("if")
        self.buf += bytes([0x04, bt]) + then_b
        if else_b is not None:
            self.buf += b"\x05" + else_b
        self.buf += b"\x0B"
        return self

    def br(self, l: int) -> "CodeBuilder":
        self._hit("br")
        self.buf += b"\x0C" + u32_leb(l)
        return self

    def br_if(self, l: int) -> "CodeBuilder":
        self._hit("br_if")
        self.buf += b"\x0D" + u32_leb(l)
        return self

    def return_(self) -> "CodeBuilder": return self.op("return", 0x0F)

    def call(self, idx: int) -> "CodeBuilder":
        self._hit("call")
        self.buf += b"\x10" + u32_leb(idx)
        return self

    def drop(self) -> "CodeBuilder": return self.op("drop", 0x1A)
    def select(self) -> "CodeBuilder": return self.op("select", 0x1B)

    def local_get(self, i: int) -> "CodeBuilder":
        self._hit("local.get"); self.buf += b"\x20" + u32_leb(i); return self

    def local_set(self, i: int) -> "CodeBuilder":
        self._hit("local.set"); self.buf += b"\x21" + u32_leb(i); return self

    def local_tee(self, i: int) -> "CodeBuilder":
        self._hit("local.tee"); self.buf += b"\x22" + u32_leb(i); return self

    def memop(self, name: str, opcode: int, align: int, offset: int) -> "CodeBuilder":
        self._hit(name)
        self.buf += bytes([opcode]) + u32_leb(align) + u32_leb(offset)
        return self

    def memory_size(self) -> "CodeBuilder":
        self._hit("memory.size"); self.buf += b"\x3F\x00"; return self

    def i32_const(self, v: int) -> "CodeBuilder":
        self._hit("i32.const"); self.buf += b"\x41" + s32_leb(v); return self

    def i64_const(self, v: int) -> "CodeBuilder":
        self._hit("i64.const"); self.buf += b"\x42" + s64_leb(v); return self

    def finish(self) -> bytes:
        return bytes(self.buf)


I32_CMP_OPS = [
    ("i32.eq", 0x46), ("i32.ne", 0x47), ("i32.lt_s", 0x48), ("i32.lt_u", 0x49),
    ("i32.gt_s", 0x4A), ("i32.gt_u", 0x4B), ("i32.le_s", 0x4C), ("i32.le_u", 0x4D),
    ("i32.ge_s", 0x4E), ("i32.ge_u", 0x4F),
]
I64_CMP_OPS = [
    ("i64.eq", 0x51), ("i64.ne", 0x52), ("i64.lt_s", 0x53), ("i64.lt_u", 0x54),
    ("i64.gt_s", 0x55), ("i64.gt_u", 0x56), ("i64.le_s", 0x57), ("i64.le_u", 0x58),
    ("i64.ge_s", 0x59), ("i64.ge_u", 0x5A),
]
I32_UN_OPS = [
    ("i32.eqz", 0x45), ("i32.clz", 0x67), ("i32.ctz", 0x68), ("i32.popcnt", 0x69),
    ("i32.extend8_s", 0xC0), ("i32.extend16_s", 0xC1),
]
I32_BIN_SAFE = [
    ("i32.add", 0x6A), ("i32.sub", 0x6B), ("i32.mul", 0x6C),
    ("i32.and", 0x71), ("i32.or", 0x72), ("i32.xor", 0x73),
    ("i32.shl", 0x74), ("i32.shr_s", 0x75), ("i32.shr_u", 0x76),
    ("i32.rotl", 0x77), ("i32.rotr", 0x78),
]
I32_BIN_DIV = [
    ("i32.div_s", 0x6D), ("i32.div_u", 0x6E), ("i32.rem_s", 0x6F), ("i32.rem_u", 0x70),
]
I64_UN_OPS = [
    ("i64.clz", 0x79), ("i64.ctz", 0x7A), ("i64.popcnt", 0x7B),
    ("i64.extend8_s", 0xC2), ("i64.extend16_s", 0xC3), ("i64.extend32_s", 0xC4),
]
I64_BIN_SAFE = [
    ("i64.add", 0x7C), ("i64.sub", 0x7D), ("i64.mul", 0x7E),
    ("i64.and", 0x83), ("i64.or", 0x84), ("i64.xor", 0x85),
    ("i64.shl", 0x86), ("i64.shr_s", 0x87), ("i64.shr_u", 0x88),
    ("i64.rotl", 0x89), ("i64.rotr", 0x8A),
]
I64_BIN_DIV = [
    ("i64.div_s", 0x7F), ("i64.div_u", 0x80), ("i64.rem_s", 0x81), ("i64.rem_u", 0x82),
]
LOAD_I32_OPS = [
    ("i32.load", 0x28, 2, 4), ("i32.load8_s", 0x2C, 0, 1), ("i32.load8_u", 0x2D, 0, 1),
    ("i32.load16_s", 0x2E, 1, 2), ("i32.load16_u", 0x2F, 1, 2),
]
LOAD_I64_OPS = [
    ("i64.load", 0x29, 3, 8), ("i64.load8_s", 0x30, 0, 1), ("i64.load8_u", 0x31, 0, 1),
    ("i64.load16_s", 0x32, 1, 2), ("i64.load16_u", 0x33, 1, 2),
    ("i64.load32_s", 0x34, 2, 4), ("i64.load32_u", 0x35, 2, 4),
]
STORE_I32_OPS = [
    ("i32.store", 0x36, 2, 4), ("i32.store8", 0x3A, 0, 1), ("i32.store16", 0x3B, 1, 2),
]
STORE_I64_OPS = [
    ("i64.store", 0x37, 3, 8), ("i64.store8", 0x3C, 0, 1),
    ("i64.store16", 0x3D, 1, 2), ("i64.store32", 0x3E, 2, 4),
]


@dataclass
class DiffCase:
    name: str
    suite: str  # "generated" | "edge"
    wasm_bytes: bytes
    func: str
    args: list[tuple[str, int]]
    ret_type: str  # "i32" | "i64"
    mem_slice: tuple[int, int] | None = None
    fuel: int = 50000


@dataclass
class NegCase:
    name: str
    category: str  # "malformed" | "out_of_profile"
    wasm_bytes: bytes
    expected_lean_status: str  # "decode_err" | "validate_err"
    expected_err_substr: str


# ---------------------------------------------------------------------------
# Suite A: Deterministic Seeded Well-Typed `wasm_int` Generator
# ---------------------------------------------------------------------------
def rand_i32(rng: random.Random) -> int:
    choices = [0, 1, -1, 2, -2, 7, -7, 31, 32, 33, 63, 64, 127, 128, 255,
               32767, -32768, INT32_MAX, INT32_MIN, rng.randint(INT32_MIN, INT32_MAX)]
    return rng.choice(choices) if rng.random() < 0.45 else rng.randint(INT32_MIN, INT32_MAX)


def rand_i64(rng: random.Random) -> int:
    choices = [0, 1, -1, 2, -2, 63, 64, 65, 127, 128, 255, INT32_MAX, INT32_MIN,
               INT64_MAX, INT64_MIN, rng.randint(INT64_MIN, INT64_MAX)]
    return rng.choice(choices) if rng.random() < 0.45 else rng.randint(INT64_MIN, INT64_MAX)


def gen_i32_expr(rng: random.Random, cb: CodeBuilder, depth: int, allow_div_trap: bool) -> None:
    if depth <= 0 or rng.random() < 0.25:
        pick = rng.randrange(4)
        if pick == 0:
            cb.local_get(rng.choice([0, 1, 2]))
        elif pick == 1:
            cb.i32_const(rand_i32(rng))
        elif pick == 2:
            cb.local_get(3).op("i32.wrap_i64", 0xA7)
        else:
            cb.local_get(4).op("i64.eqz", 0x50)
        return
    kind = rng.randrange(7)
    if kind == 0:
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        name, op = rng.choice(I32_UN_OPS)
        cb.op(name, op)
    elif kind == 1:
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        name, op = rng.choice(I32_BIN_SAFE)
        cb.op(name, op)
    elif kind == 2:
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        if not allow_div_trap:
            # Make divisor nonzero and avoid -1 on INT32_MIN unless testing traps
            cb.i32_const(1).op("i32.or", 0x72)
            # Avoid -1 when div_s by clearing bit 1? Or just (d | 2) which is never 0 and never -1!
            cb.i32_const(2).op("i32.or", 0x72)
            cb.i32_const(0xFFFFFFFE - (1 << 32)).op("i32.and", 0x71)
            # Now divisor has bit 1 = 1 and bit 0 = 0, so divisor != 0 and divisor != -1!
        name, op = rng.choice(I32_BIN_DIV)
        cb.op(name, op)
    elif kind == 3:
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        name, op = rng.choice(I32_CMP_OPS)
        cb.op(name, op)
    elif kind == 4:
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        name, op = rng.choice(I64_CMP_OPS)
        cb.op(name, op)
    elif kind == 5:
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        cb.select()
    else:
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        cb.local_tee(2).nop()
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        cb.drop()


def gen_i64_expr(rng: random.Random, cb: CodeBuilder, depth: int, allow_div_trap: bool) -> None:
    if depth <= 0 or rng.random() < 0.25:
        pick = rng.randrange(4)
        if pick == 0:
            cb.local_get(rng.choice([3, 4]))
        elif pick == 1:
            cb.i64_const(rand_i64(rng))
        elif pick == 2:
            cb.local_get(rng.choice([0, 1])).op("i64.extend_i32_s", 0xAC)
        else:
            cb.local_get(rng.choice([0, 1])).op("i64.extend_i32_u", 0xAD)
        return
    kind = rng.randrange(5)
    if kind == 0:
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        name, op = rng.choice(I64_UN_OPS)
        cb.op(name, op)
    elif kind == 1:
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        name, op = rng.choice(I64_BIN_SAFE)
        cb.op(name, op)
    elif kind == 2:
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        if not allow_div_trap:
            # Bit 1 = 1, bit 0 = 0 => never 0, never -1
            cb.i64_const(2).op("i64.or", 0x84)
            cb.i64_const(-2).op("i64.and", 0x83)
        name, op = rng.choice(I64_BIN_DIV)
        cb.op(name, op)
    elif kind == 3:
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        gen_i32_expr(rng, cb, depth - 1, allow_div_trap)
        cb.select()
    else:
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        cb.local_tee(4)
        gen_i64_expr(rng, cb, depth - 1, allow_div_trap)
        cb.op("i64.xor", 0x85)


def generate_random_cases(count: int, seed: int, cov: set[str]) -> list[DiffCase]:
    rng = random.Random(seed)
    cases: list[DiffCase] = []
    for idx in range(count):
        template = idx % 5
        a0 = rand_i32(rng)
        a1 = rand_i32(rng)
        b0 = rand_i64(rng)
        if template == 0:
            # Pure i32/i64 expression tree -> returns i32
            # Params: 0=i32, 1=i32; locals: 2=i32, 3=i64, 4=i64
            allow_trap = (idx % 17 == 0)
            cb = CodeBuilder(cov)
            cb.i64_const(b0).local_set(3)
            cb.local_get(0).op("i64.extend_i32_s", 0xAC).i64_const(rand_i64(rng)).op("i64.xor", 0x85).local_set(4)
            gen_i32_expr(rng, cb, 3, allow_trap)
            cb.local_set(2)
            gen_i32_expr(rng, cb, 3, allow_trap)
            cb.local_get(2).op("i32.xor", 0x73)
            mod = build_module(
                types=[([TY_I32, TY_I32], [TY_I32])],
                funcs=[0],
                codes=[([(1, TY_I32), (2, TY_I64)], cb.finish())],
                exports=[("run", 0, 0)],
            )
            cases.append(DiffCase(f"gen_{idx:03d}_i32expr", "generated", mod, "run",
                                  [("i32", a0), ("i32", a1)], "i32"))
        elif template == 1:
            # Pure i64/mixed expression tree -> returns i64
            cb = CodeBuilder(cov)
            allow_trap = (idx % 19 == 0)
            cb.i32_const(a0).local_set(0)
            cb.i32_const(a1).local_set(1)
            cb.local_get(0).local_get(1).op("i32.add", 0x6A).local_set(2)
            # params: 0=i32, 1=i32; locals: 2=i32, 3=i64, 4=i64
            cb.i64_const(b0).local_set(3)
            cb.i64_const(rand_i64(rng)).local_set(4)
            gen_i64_expr(rng, cb, 3, allow_trap)
            cb.local_set(4)
            gen_i64_expr(rng, cb, 3, allow_trap)
            cb.local_get(4).op("i64.add", 0x7C)
            mod = build_module(
                types=[([TY_I32, TY_I32], [TY_I64])],
                funcs=[0],
                codes=[([(1, TY_I32), (2, TY_I64)], cb.finish())],
                exports=[("run", 0, 0)],
            )
            cases.append(DiffCase(f"gen_{idx:03d}_i64expr", "generated", mod, "run",
                                  [("i32", a0), ("i32", a1)], "i64"))
        elif template == 2:
            # Linear memory: stores, unaligned offsets, all load widths, memory.size
            cb = CodeBuilder(cov)
            pages = rng.choice([1, 2])
            # Params: 0=i32, 1=i32; locals: 2=i32, 3=i64, 4=i64
            cb.i64_const(b0).local_set(3)
            cb.i64_const(rand_i64(rng)).local_set(4)
            # Perform 4 stores into [0..64)
            for _ in range(4):
                addr = rng.randint(0, 48)
                off = rng.randint(0, 7)
                if rng.random() < 0.5:
                    sname, sop, nat_a, _ = rng.choice(STORE_I32_OPS)
                    al = rng.randint(0, nat_a)
                    cb.i32_const(addr)
                    gen_i32_expr(rng, cb, 1, False)
                    cb.memop(sname, sop, al, off)
                else:
                    sname, sop, nat_a, _ = rng.choice(STORE_I64_OPS)
                    al = rng.randint(0, nat_a)
                    cb.i32_const(addr)
                    gen_i64_expr(rng, cb, 1, False)
                    cb.memop(sname, sop, al, off)
            # Mix loads + memory.size into an i64 accumulator
            cb.memory_size().op("i64.extend_i32_u", 0xAD).local_set(4)
            for _ in range(4):
                addr = rng.randint(0, 48)
                off = rng.randint(0, 7)
                if rng.random() < 0.5:
                    lname, lop, nat_a, _ = rng.choice(LOAD_I32_OPS)
                    al = rng.randint(0, nat_a)
                    cb.i32_const(addr).memop(lname, lop, al, off).op("i64.extend_i32_s", 0xAC)
                else:
                    lname, lop, nat_a, _ = rng.choice(LOAD_I64_OPS)
                    al = rng.randint(0, nat_a)
                    cb.i32_const(addr).memop(lname, lop, al, off)
                cb.local_get(4).op("i64.add", 0x7C).local_set(4)
            cb.local_get(4)
            mod = build_module(
                types=[([TY_I32, TY_I32], [TY_I64])],
                funcs=[0],
                codes=[([(1, TY_I32), (2, TY_I64)], cb.finish())],
                exports=[("run", 0, 0), ("memory", 2, 0)],
                memory=(pages, pages),
            )
            cases.append(DiffCase(f"gen_{idx:03d}_mem", "generated", mod, "run",
                                  [("i32", a0), ("i32", a1)], "i64", mem_slice=(0, 64)))
        elif template == 3:
            # Structured control flow: block, loop with br_if, if/else, br, return
            cb = CodeBuilder(cov)
            # Params: 0=i32 (n), 1=i32 (seed); locals: 2=i32 (acc), 3=i32 (i)
            iters = rng.randint(1, 25)
            cb.i32_const(iters).local_set(3)
            cb.local_get(1).local_set(2)
            # Loop counting down local 3 from iters to 0
            loop_inner = CodeBuilder(cov)
            # if (i & 1) { acc = acc * 3 + i } else { acc = acc ^ (i << 2) }
            then_b = CodeBuilder(cov)
            then_b.local_get(2).i32_const(3).op("i32.mul", 0x6C).local_get(3).op("i32.add", 0x6A).local_set(2)
            else_b = CodeBuilder(cov)
            else_b.local_get(2).local_get(3).i32_const(2).op("i32.shl", 0x74).op("i32.xor", 0x73).local_set(2)
            loop_inner.local_get(3).i32_const(1).op("i32.and", 0x71).if_(BT_VOID, then_b.finish(), else_b.finish())
            # Also exercise void if without else
            noelse_b = CodeBuilder(cov)
            noelse_b.local_get(2).i32_const(7).op("i32.add", 0x6A).local_set(2)
            loop_inner.local_get(3).i32_const(2).op("i32.and", 0x71).if_(BT_VOID, noelse_b.finish(), None)
            # Decrement i and br_if 0
            loop_inner.local_get(3).i32_const(1).op("i32.sub", 0x6B).local_tee(3).br_if(0)
            cb.block(BT_VOID, CodeBuilder(cov).loop(BT_VOID, loop_inner.finish()).finish())
            # Typed block with conditional early br
            blk_inner = CodeBuilder(cov)
            br_then = CodeBuilder(cov)
            br_then.local_get(2).i32_const(0x1357).op("i32.xor", 0x73).br(1)
            blk_inner.local_get(0).i32_const(1).op("i32.and", 0x71).if_(BT_VOID, br_then.finish(), None)
            blk_inner.local_get(2).local_get(0).op("i32.add", 0x6A)
            cb.block(TY_I32, blk_inner.finish())
            if rng.random() < 0.5:
                cb.return_()
            mod = build_module(
                types=[([TY_I32, TY_I32], [TY_I32])],
                funcs=[0],
                codes=[([(2, TY_I32)], cb.finish())],
                exports=[("run", 0, 0)],
            )
            cases.append(DiffCase(f"gen_{idx:03d}_ctrl", "generated", mod, "run",
                                  [("i32", a0), ("i32", a1)], "i32"))
        else:
            # Multi-function direct call (helper + entry)
            # helper(x: i32, y: i64) -> i64
            hcb = CodeBuilder(cov)
            # Params: 0=i32, 1=i64; locals: 2=i32, 3=i64, 4=i64
            hcb.local_get(0).op("i64.extend_i32_s", 0xAC).local_get(1).op("i64.mul", 0x7E)
            hcb.i64_const(rand_i64(rng)).op("i64.xor", 0x85)
            hcb.local_get(0).i32_const(7).op("i32.and", 0x71).op("i64.extend_i32_u", 0xAD).op("i64.rotl", 0x89)
            # entry(x: i32, y: i32) -> i64: calls helper twice and combines
            ecb = CodeBuilder(cov)
            ecb.local_get(0).local_get(1).op("i64.extend_i32_u", 0xAD).call(0)
            ecb.local_get(1).local_get(0).op("i64.extend_i32_s", 0xAC).call(0)
            ecb.op("i64.sub", 0x7D)
            if idx % 23 == 0:
                # Occasional unreachable trap branch
                trap_b = CodeBuilder(cov).unreachable().finish()
                ecb.drop().i32_const(1).if_(BT_VOID, trap_b, None).i64_const(0)
            mod = build_module(
                types=[([TY_I32, TY_I64], [TY_I64]), ([TY_I32, TY_I32], [TY_I64])],
                funcs=[0, 1],
                codes=[([], hcb.finish()), ([], ecb.finish())],
                exports=[("run", 0, 1)],
            )
            cases.append(DiffCase(f"gen_{idx:03d}_call", "generated", mod, "run",
                                  [("i32", a0), ("i32", a1)], "i64"))
    return cases


# ---------------------------------------------------------------------------
# Suite B: Directed Edge-Case Suite
# ---------------------------------------------------------------------------
def build_edge_cases(cov: set[str]) -> list[DiffCase]:
    cases: list[DiffCase] = []

    def add_bin32(name: str, op_name: str, op_byte: int, a: int, b: int) -> None:
        cb = CodeBuilder(cov).local_get(0).local_get(1).op(op_name, op_byte)
        mod = build_module([([TY_I32, TY_I32], [TY_I32])], [0], [([], cb.finish())], [("run", 0, 0)])
        cases.append(DiffCase(name, "edge", mod, "run", [("i32", a), ("i32", b)], "i32"))

    def add_bin64(name: str, op_name: str, op_byte: int, a: int, b: int) -> None:
        cb = CodeBuilder(cov).local_get(0).local_get(1).op(op_name, op_byte)
        mod = build_module([([TY_I64, TY_I64], [TY_I64])], [0], [([], cb.finish())], [("run", 0, 0)])
        cases.append(DiffCase(name, "edge", mod, "run", [("i64", a), ("i64", b)], "i64"))

    def add_un32(name: str, op_name: str, op_byte: int, a: int) -> None:
        cb = CodeBuilder(cov).local_get(0).op(op_name, op_byte)
        mod = build_module([([TY_I32], [TY_I32])], [0], [([], cb.finish())], [("run", 0, 0)])
        cases.append(DiffCase(name, "edge", mod, "run", [("i32", a)], "i32"))

    def add_un64(name: str, op_name: str, op_byte: int, a: int) -> None:
        cb = CodeBuilder(cov).local_get(0).op(op_name, op_byte)
        mod = build_module([([TY_I64], [TY_I64])], [0], [([], cb.finish())], [("run", 0, 0)])
        cases.append(DiffCase(name, "edge", mod, "run", [("i64", a)], "i64"))

    # 1. All 8 zero-divisor traps
    for op_name, op_byte in I32_BIN_DIV:
        add_bin32(f"edge_divzero_{op_name}", op_name, op_byte, 42, 0)
    for op_name, op_byte in I64_BIN_DIV:
        add_bin64(f"edge_divzero_{op_name}", op_name, op_byte, 42, 0)

    # 2. INT_MIN / -1 (trap) and INT_MIN % -1 == 0 (no trap)
    add_bin32("edge_i32_div_s_min_neg1", "i32.div_s", 0x6D, INT32_MIN, -1)
    add_bin32("edge_i32_rem_s_min_neg1", "i32.rem_s", 0x6F, INT32_MIN, -1)
    add_bin64("edge_i64_div_s_min_neg1", "i64.div_s", 0x7F, INT64_MIN, -1)
    add_bin64("edge_i64_rem_s_min_neg1", "i64.rem_s", 0x81, INT64_MIN, -1)

    # 3. Signed div/rem truncation-toward-zero sign combinations
    for (a, b, tag) in [(-7, 2, "neg_pos"), (7, -2, "pos_neg"), (-7, -2, "neg_neg")]:
        add_bin32(f"edge_i32_div_s_{tag}", "i32.div_s", 0x6D, a, b)
        add_bin32(f"edge_i32_rem_s_{tag}", "i32.rem_s", 0x6F, a, b)
        add_bin64(f"edge_i64_div_s_{tag}", "i64.div_s", 0x7F, a, b)
        add_bin64(f"edge_i64_rem_s_{tag}", "i64.rem_s", 0x81, a, b)

    # 4. Shift & rotate masking (0, 31, 32, 33, 63, 64, 65, -1)
    for cnt in [0, 31, 32, 33, -1]:
        for op_name, op_byte in [("i32.shl", 0x74), ("i32.shr_s", 0x75), ("i32.shr_u", 0x76),
                                 ("i32.rotl", 0x77), ("i32.rotr", 0x78)]:
            add_bin32(f"edge_{op_name}_{cnt}", op_name, op_byte, INT32_MIN + 0x12345, cnt)
    for cnt in [0, 63, 64, 65, -1]:
        for op_name, op_byte in [("i64.shl", 0x86), ("i64.shr_s", 0x87), ("i64.shr_u", 0x88),
                                 ("i64.rotl", 0x89), ("i64.rotr", 0x8A)]:
            add_bin64(f"edge_{op_name}_{cnt}", op_name, op_byte, INT64_MIN + 0x123456789, cnt)

    # 5. clz / ctz / popcnt & sign-extension edge values
    for val, tag in [(0, "0"), (1, "1"), (-1, "neg1"), (INT32_MIN, "min"), (0x0F0F0080, "mix")]:
        add_un32(f"edge_i32_clz_{tag}", "i32.clz", 0x67, val)
        add_un32(f"edge_i32_ctz_{tag}", "i32.ctz", 0x68, val)
        add_un32(f"edge_i32_popcnt_{tag}", "i32.popcnt", 0x69, val)
    for val, tag in [(0, "0"), (1, "1"), (-1, "neg1"), (INT64_MIN, "min")]:
        add_un64(f"edge_i64_clz_{tag}", "i64.clz", 0x79, val)
        add_un64(f"edge_i64_ctz_{tag}", "i64.ctz", 0x7A, val)
        add_un64(f"edge_i64_popcnt_{tag}", "i64.popcnt", 0x7B, val)
    add_un32("edge_i32_extend8_s_neg", "i32.extend8_s", 0xC0, 0x00000080)
    add_un32("edge_i32_extend16_s_neg", "i32.extend16_s", 0xC1, 0x00008001)
    add_un64("edge_i64_extend8_s_neg", "i64.extend8_s", 0xC2, 0x80)
    add_un64("edge_i64_extend16_s_neg", "i64.extend16_s", 0xC3, 0x8001)
    add_un64("edge_i64_extend32_s_neg", "i64.extend32_s", 0xC4, 0x80000001)

    # 6. Memory boundary: last valid byte vs 1-byte OOB traps (1 page = 65536 B)
    mem_load_checks = [
        ("u8_inbounds_65535", "i32.load8_u", 0x2D, 0, 0, 65535, "i32"),
        ("u8_oob_65536", "i32.load8_u", 0x2D, 0, 0, 65536, "i32"),
        ("u16_inbounds_65534", "i32.load16_u", 0x2F, 0, 0, 65534, "i32"),
        ("u16_oob_65535", "i32.load16_u", 0x2F, 0, 0, 65535, "i32"),
        ("u32_inbounds_65532", "i32.load", 0x28, 0, 0, 65532, "i32"),
        ("u32_oob_65533", "i32.load", 0x28, 0, 0, 65533, "i32"),
        ("u64_inbounds_65528", "i64.load", 0x29, 0, 0, 65528, "i64"),
        ("u64_oob_65529", "i64.load", 0x29, 0, 0, 65529, "i64"),
        # 32-bit addr + offset overflow WITHOUT wraparound: addr=0xFFFFFFFF (-1), offset=1 => ea=2^32 (MUST TRAP!)
        ("addr_offset_wrap_oob", "i32.load8_u", 0x2D, 0, 1, -1, "i32"),
        ("addr_offset_large_oob", "i32.load", 0x28, 0, 16, -8, "i32"),
        # Unaligned in-bounds with nonzero offset at last valid byte (65520 + 12 = 65532)
        ("unaligned_offset_inbounds", "i32.load", 0x28, 0, 12, 65520, "i32"),
        ("unaligned_offset_oob", "i32.load", 0x28, 0, 13, 65520, "i32"),
    ]
    for name, op_name, op_byte, al, off, addr, rty in mem_load_checks:
        ty_code = TY_I32 if rty == "i32" else TY_I64
        cb = CodeBuilder(cov)
        # Write sentinel bytes near end of page so loads read non-zero data too
        cb.i32_const(65528).i64_const(0x0123456789ABCDEF).memop("i64.store", 0x37, 0, 0)
        cb.local_get(0).memop(op_name, op_byte, al, off)
        mod = build_module([([TY_I32], [ty_code])], [0], [([], cb.finish())],
                           [("run", 0, 0), ("memory", 2, 0)], memory=(1, 1))
        cases.append(DiffCase(f"edge_mem_{name}", "edge", mod, "run", [("i32", addr)], rty))

    # Store 1-byte OOB trap + 32-bit wrap OOB store trap
    for name, addr, off in [("store32_oob_65533", 65533, 0), ("store32_wrap_oob", -1, 1),
                            ("store64_oob_65529", 65529, 0)]:
        cb = CodeBuilder(cov)
        if "64" in name:
            cb.local_get(0).i64_const(0xCAFEBABE).memop("i64.store", 0x37, 0, off).i32_const(1)
        else:
            cb.local_get(0).i32_const(0x12345678).memop("i32.store", 0x36, 0, off).i32_const(1)
        mod = build_module([([TY_I32], [TY_I32])], [0], [([], cb.finish())],
                           [("run", 0, 0), ("memory", 2, 0)], memory=(1, 1))
        cases.append(DiffCase(f"edge_mem_{name}", "edge", mod, "run", [("i32", addr)], "i32"))

    # 7. Deep structured control flow: Euclidean GCD loop + recursive factorial + polymorphic unreachable stack
    # GCD(a, b) via loop + br_if
    gcd_loop = CodeBuilder(cov)
    # if (b == 0) br 1 (exit outer block)
    gcd_loop.local_get(1).op("i32.eqz", 0x45).br_if(1)
    # t = a % b; a = b; b = t; br 0
    gcd_loop.local_get(0).local_get(1).op("i32.rem_u", 0x70).local_set(2)
    gcd_loop.local_get(1).local_set(0)
    gcd_loop.local_get(2).local_set(1)
    gcd_loop.br(0)
    gcd_cb = CodeBuilder(cov)
    gcd_cb.block(BT_VOID, CodeBuilder(cov).loop(BT_VOID, gcd_loop.finish()).finish())
    gcd_cb.local_get(0)
    gcd_mod = build_module([([TY_I32, TY_I32], [TY_I32])], [0], [([(1, TY_I32)], gcd_cb.finish())], [("run", 0, 0)])
    cases.append(DiffCase("edge_ctrl_gcd_1071_462", "edge", gcd_mod, "run", [("i32", 1071), ("i32", 462)], "i32"))
    cases.append(DiffCase("edge_ctrl_gcd_zero", "edge", gcd_mod, "run", [("i32", 99), ("i32", 0)], "i32"))

    # Recursive factorial via direct call
    fact_then = CodeBuilder(cov).i64_const(1).finish()
    fact_else = CodeBuilder(cov)
    fact_else.local_get(0).op("i64.extend_i32_u", 0xAD)
    fact_else.local_get(0).i32_const(1).op("i32.sub", 0x6B).call(0).op("i64.mul", 0x7E)
    fact_cb = CodeBuilder(cov).local_get(0).i32_const(1).op("i32.le_u", 0x4D).if_(TY_I64, fact_then, fact_else.finish())
    fact_mod = build_module([([TY_I32], [TY_I64])], [0], [([], fact_cb.finish())], [("run", 0, 0)])
    cases.append(DiffCase("edge_ctrl_fact_12", "edge", fact_mod, "run", [("i32", 12)], "i64"))

    # Polymorphic unreachable stack after `return` inside a typed block (valid Wasm:
    # `i32.add` pops two polymorphic bottom values and pushes concrete `i32`; `drop` restores `[⊥]`,
    # then `i64.mul` pops two `⊥` and pushes concrete `i64`; `drop` restores `[⊥]` satisfying `block (result i32)`)
    poly_blk = CodeBuilder(cov)
    poly_blk.i32_const(777).return_().op("i32.add", 0x6A).drop().op("i64.mul", 0x7E).drop()
    poly_cb = CodeBuilder(cov).block(TY_I32, poly_blk.finish())
    poly_mod = build_module([([], [TY_I32])], [0], [([], poly_cb.finish())], [("run", 0, 0)])
    cases.append(DiffCase("edge_ctrl_polymorphic_after_return", "edge", poly_mod, "run", [], "i32"))

    # Explicit unreachable trap
    unr_cb = CodeBuilder(cov).unreachable()
    unr_mod = build_module([([], [TY_I32])], [0], [([], unr_cb.finish())], [("run", 0, 0)])
    cases.append(DiffCase("edge_trap_unreachable", "edge", unr_mod, "run", [], "i32"))

    # 8. Signed vs unsigned comparison & bitmask edge suite (guarantees deterministic
    #    102/102 instruction coverage independent of PRNG seed).
    cmp32_cb = CodeBuilder(cov)
    cmp32_cb.i32_const(0).local_set(2)
    for bit_i, (op_name, op_byte) in enumerate(I32_CMP_OPS):
        cmp32_cb.local_get(0).local_get(1).op(op_name, op_byte)
        cmp32_cb.i32_const(bit_i).op("i32.shl", 0x74)
        cmp32_cb.local_get(2).op("i32.or", 0x72).local_set(2)
    cmp32_cb.local_get(2).local_get(0).local_get(1).op("i32.and", 0x71).op("i32.xor", 0x73)
    cmp32_cb.local_get(0).local_get(1).op("i32.mul", 0x6C).local_get(2).select().nop().local_tee(2)
    cmp32_mod = build_module([([TY_I32, TY_I32], [TY_I32])], [0], [([(1, TY_I32)], cmp32_cb.finish())], [("run", 0, 0)])
    cases.append(DiffCase("edge_cmp32_signed_vs_unsigned", "edge", cmp32_mod, "run", [("i32", -1), ("i32", 1)], "i32"))

    cmp64_cb = CodeBuilder(cov)
    cmp64_cb.i64_const(0).local_set(2)
    for bit_i, (op_name, op_byte) in enumerate(I64_CMP_OPS):
        cmp64_cb.local_get(0).local_get(1).op(op_name, op_byte).op("i64.extend_i32_u", 0xAD)
        cmp64_cb.i64_const(bit_i).op("i64.shl", 0x86)
        cmp64_cb.local_get(2).op("i64.or", 0x84).local_set(2)
    cmp64_cb.local_get(0).op("i64.eqz", 0x50).op("i64.extend_i32_s", 0xAC)
    cmp64_cb.local_get(2).op("i64.add", 0x7C)
    cmp64_cb.local_get(0).local_get(1).op("i64.and", 0x83).op("i64.sub", 0x7D)
    cmp64_cb.local_get(0).op("i32.wrap_i64", 0xA7).op("i64.extend_i32_s", 0xAC).op("i64.xor", 0x85)
    cmp64_mod = build_module([([TY_I64, TY_I64], [TY_I64])], [0], [([(1, TY_I64)], cmp64_cb.finish())], [("run", 0, 0)])
    cases.append(DiffCase("edge_cmp64_signed_vs_unsigned", "edge", cmp64_mod, "run", [("i64", INT64_MIN), ("i64", 1)], "i64"))

    # Narrow stores + signed/unsigned sub-word loads + memory.size
    narrow_cb = CodeBuilder(cov)
    narrow_cb.i32_const(0).i32_const(0x80).memop("i32.store8", 0x3A, 0, 0)
    narrow_cb.i32_const(2).i32_const(0x8001).memop("i32.store16", 0x3B, 1, 0)
    narrow_cb.i32_const(4).i64_const(0x81).memop("i64.store8", 0x3C, 0, 0)
    narrow_cb.i32_const(6).i64_const(0x8002).memop("i64.store16", 0x3D, 1, 0)
    narrow_cb.i32_const(8).i64_const(0x80000003).memop("i64.store32", 0x3E, 2, 0)
    narrow_cb.memory_size().op("i64.extend_i32_u", 0xAD)
    narrow_cb.i32_const(0).memop("i32.load8_s", 0x2C, 0, 0).op("i64.extend_i32_s", 0xAC).op("i64.add", 0x7C)
    narrow_cb.i32_const(2).memop("i32.load16_s", 0x2E, 1, 0).op("i64.extend_i32_s", 0xAC).op("i64.add", 0x7C)
    narrow_cb.i32_const(4).memop("i64.load8_s", 0x30, 0, 0).op("i64.add", 0x7C)
    narrow_cb.i32_const(4).memop("i64.load8_u", 0x31, 0, 0).op("i64.add", 0x7C)
    narrow_cb.i32_const(6).memop("i64.load16_s", 0x32, 1, 0).op("i64.add", 0x7C)
    narrow_cb.i32_const(6).memop("i64.load16_u", 0x33, 1, 0).op("i64.add", 0x7C)
    narrow_cb.i32_const(8).memop("i64.load32_s", 0x34, 2, 0).op("i64.add", 0x7C)
    narrow_cb.i32_const(8).memop("i64.load32_u", 0x35, 2, 0).op("i64.add", 0x7C)
    narrow_mod = build_module([([], [TY_I64])], [0], [([], narrow_cb.finish())],
                              [("run", 0, 0), ("memory", 2, 0)], memory=(1, 1))
    cases.append(DiffCase("edge_mem_narrow_store_signext_loads", "edge", narrow_mod, "run", [], "i64", mem_slice=(0, 16)))

    return cases


# ---------------------------------------------------------------------------
# Suites C & D: Negative Rejection Corpora (Malformed vs Out-of-Profile)
# ---------------------------------------------------------------------------
def build_negative_cases() -> list[NegCase]:
    negs: list[NegCase] = []

    # --- Suite C: Malformed binaries & invalid Wasm (rejected by Lean AND all 3 general engines) ---
    negs.append(NegCase("malformed_bad_magic", "malformed",
                        b"\x00bad\x01\x00\x00\x00", "decode_err", "badMagic"))
    negs.append(NegCase("malformed_bad_version", "malformed",
                        b"\x00asm\x02\x00\x00\x00", "decode_err", "badVersion"))
    negs.append(NegCase("malformed_truncated_hdr", "malformed",
                        b"\x00asm\x01", "decode_err", "truncated"))
    valid_min = build_module([([], [TY_I32])], [0], [([], b"\x41\x2A")], [("f", 0, 0)])
    negs.append(NegCase("malformed_trailing_garbage", "malformed",
                        valid_min + b"\xFF", "decode_err", "unsupportedSection"))
    # Out-of-order sections: code (10) before type (1)
    ooo = (b"\x00asm\x01\x00\x00\x00"
           + enc_section(10, vec([enc_body([], b"\x41\x01")]))
           + enc_section(1, vec([enc_functype([], [TY_I32])])))
    negs.append(NegCase("malformed_out_of_order_sections", "malformed",
                        ooo, "decode_err", "outOfOrderSection"))
    # Duplicate type section
    dup = (b"\x00asm\x01\x00\x00\x00"
           + enc_section(1, vec([enc_functype([], [TY_I32])]))
           + enc_section(1, vec([enc_functype([], [TY_I32])])))
    negs.append(NegCase("malformed_duplicate_section", "malformed",
                        dup, "decode_err", "outOfOrderSection"))
    # Non-canonical 5th byte overflow in i32.const LEB128 (0x08 sets bit 3=1, bit 4..6=0 -> invalid in Wasm spec too!)
    bad_leb = build_module([([], [TY_I32])], [0], [([], b"\x41\x80\x80\x80\x80\x08")], [("f", 0, 0)])
    negs.append(NegCase("malformed_i32_leb_overflow_bits", "malformed",
                        bad_leb, "decode_err", "nonCanonicalLeb"))
    # Truncated function body (missing 0x0B end)
    trunc_body = (b"\x00asm\x01\x00\x00\x00"
                  + enc_section(1, vec([enc_functype([], [TY_I32])]))
                  + enc_section(3, vec([u32_leb(0)]))
                  + enc_section(10, vec([u32_leb(3) + b"\x00\x41\x01"])))
    negs.append(NegCase("malformed_truncated_body", "malformed",
                        trunc_body, "decode_err", "unterminatedBlock"))
    # Validation errors (valid binary syntax, invalid Wasm typing/limits -> rejected by Lean AND all 3 engines)
    type_mismatch = build_module([([], [TY_I32])], [0], [([], b"\x42\x01\x41\x02\x6A")], [("f", 0, 0)])
    negs.append(NegCase("malformed_val_type_mismatch", "malformed",
                        type_mismatch, "validate_err", "typeMismatch"))
    stack_under = build_module([([], [TY_I32])], [0], [([], b"\x6A")], [("f", 0, 0)])
    negs.append(NegCase("malformed_val_stack_underflow", "malformed",
                        stack_under, "validate_err", "stackUnderflow"))
    bad_align = build_module([([TY_I32], [TY_I32])], [0], [([], b"\x20\x00\x28\x03\x00")],
                             [("f", 0, 0)], memory=(1, 1))
    negs.append(NegCase("malformed_val_bad_align", "malformed",
                        bad_align, "validate_err", "badAlignment"))
    bad_if = build_module([([TY_I32], [TY_I32])], [0], [([], b"\x20\x00\x04\x7F\x41\x01\x0B")], [("f", 0, 0)])
    negs.append(NegCase("malformed_val_if_no_else_result", "malformed",
                        bad_if, "validate_err", "ifWithoutElseHasResult"))
    dup_exp = build_module([([], [TY_I32])], [0], [([], b"\x41\x01")], [("f", 0, 0), ("f", 0, 0)])
    negs.append(NegCase("malformed_val_duplicate_export", "malformed",
                        dup_exp, "validate_err", "duplicateExport"))
    bad_label = build_module([([], [TY_I32])], [0], [([], b"\x0C\x05")], [("f", 0, 0)])
    negs.append(NegCase("malformed_val_invalid_label", "malformed",
                        bad_label, "validate_err", "invalidLabel"))
    # Polymorphic stack with concrete type mismatch after `return`: `i32.add` pushes concrete i32,
    # then `i64.mul` expects i64 -> must be rejected by Lean AND all 3 general engines!
    bad_poly = build_module([([], [TY_I32])], [0],
                            [([], b"\x02\x7F\x41\x01\x0F\x6A\x7E\x1A\x0B")], [("f", 0, 0)])
    negs.append(NegCase("malformed_val_polymorphic_concrete_mismatch", "malformed",
                        bad_poly, "validate_err", "typeMismatch"))

    # --- Suite D: Valid general Wasm modules OUT OF `wasm_int` profile (STRICTLY REJECTED by Lean) ---
    # 1. Float opcode: f32.add
    f32_mod = (b"\x00asm\x01\x00\x00\x00"
               + enc_section(1, vec([enc_functype([TY_F32, TY_F32], [TY_F32])]))
               + enc_section(3, vec([u32_leb(0)]))
               + enc_section(7, vec([enc_name("f") + b"\x00\x00"]))
               + enc_section(10, vec([enc_body([], b"\x20\x00\x20\x01\x92")])))
    negs.append(NegCase("out_of_profile_float_f32_add", "out_of_profile",
                        f32_mod, "decode_err", "floatForbidden"))
    # 2. Float opcode inside i32-typed function (f64.const + drop + i32.const 0)
    f64_body_mod = build_module([([], [TY_I32])], [0],
                                [([], b"\x44" + b"\x00" * 8 + b"\x1A\x41\x00")], [("f", 0, 0)])
    negs.append(NegCase("out_of_profile_float_f64_const", "out_of_profile",
                        f64_body_mod, "decode_err", "floatForbidden"))
    # 3. SIMD v128.const + drop + i32.const 0
    simd_mod = build_module([([], [TY_I32])], [0],
                            [([], b"\xFD\x0C" + b"\x00" * 16 + b"\x1A\x41\x00")], [("f", 0, 0)])
    negs.append(NegCase("out_of_profile_simd_v128_const", "out_of_profile",
                        simd_mod, "decode_err", "simdForbidden"))
    # 4. Shared memory (flags = 0x03)
    shared_mem_mod = (b"\x00asm\x01\x00\x00\x00"
                      + enc_section(5, vec([b"\x03\x01\x01"])))
    negs.append(NegCase("out_of_profile_shared_memory", "out_of_profile",
                        shared_mem_mod, "decode_err", "sharedMemoryForbidden"))
    # 5. Unbounded memory (flags = 0x00, no max)
    unbounded_mem_mod = (b"\x00asm\x01\x00\x00\x00"
                         + enc_section(5, vec([b"\x00\x01"])))
    negs.append(NegCase("out_of_profile_unbounded_memory", "out_of_profile",
                        unbounded_mem_mod, "decode_err", "unboundedMemoryForbidden"))
    # 6. memory.grow (0x40 0x00)
    mem_grow_mod = build_module([([], [TY_I32])], [0],
                                [([], b"\x41\x01\x40\x00")], [("f", 0, 0)], memory=(1, 2))
    negs.append(NegCase("out_of_profile_memory_grow", "out_of_profile",
                        mem_grow_mod, "decode_err", "memoryGrowForbidden"))
    # 7. Import section (section 2)
    imp_mod = (b"\x00asm\x01\x00\x00\x00"
               + enc_section(1, vec([enc_functype([], [])]))
               + enc_section(2, vec([enc_name("env") + enc_name("host") + b"\x00\x00"])))
    negs.append(NegCase("out_of_profile_import_section", "out_of_profile",
                        imp_mod, "decode_err", "forbiddenImportSection"))
    # 8. Start section (section 8)
    start_mod = (b"\x00asm\x01\x00\x00\x00"
                 + enc_section(1, vec([enc_functype([], [])]))
                 + enc_section(3, vec([u32_leb(0)]))
                 + enc_section(8, u32_leb(0))
                 + enc_section(10, vec([enc_body([], b"")])))
    negs.append(NegCase("out_of_profile_start_section", "out_of_profile",
                        start_mod, "decode_err", "forbiddenStartSection"))
    # 9. Table section + call_indirect
    table_mod = (b"\x00asm\x01\x00\x00\x00"
                 + enc_section(1, vec([enc_functype([], [])]))
                 + enc_section(3, vec([u32_leb(0)]))
                 + enc_section(4, vec([b"\x70\x00\x01"]))
                 + enc_section(10, vec([enc_body([], b"\x41\x00\x11\x00\x00")])))
    negs.append(NegCase("out_of_profile_table_call_indirect", "out_of_profile",
                        table_mod, "decode_err", "forbiddenTableSection"))
    # 10. Global section (section 6)
    global_mod = (b"\x00asm\x01\x00\x00\x00"
                  + enc_section(6, vec([bytes([TY_I32, 0x00]) + b"\x41\x05\x0B"])))
    negs.append(NegCase("out_of_profile_global_section", "out_of_profile",
                        global_mod, "decode_err", "forbiddenGlobalSection"))
    # 11. Data section (section 11)
    data_mod = (b"\x00asm\x01\x00\x00\x00"
                + enc_section(5, vec([b"\x01\x01\x01"]))
                + enc_section(11, vec([b"\x00\x41\x00\x0B\x02\xAA\xBB"])))
    negs.append(NegCase("out_of_profile_data_section", "out_of_profile",
                        data_mod, "decode_err", "forbiddenDataSection"))
    # 12. Valid general-Wasm overlong LEB128 (`i32.const 0` encoded as `0x80 0x00`) -> REJECTED by canonical Lean decoder!
    overlong_mod = build_module([([], [TY_I32])], [0], [([], b"\x41\x80\x00")], [("f", 0, 0)])
    negs.append(NegCase("out_of_profile_overlong_leb128", "out_of_profile",
                        overlong_mod, "decode_err", "overlongLeb"))
    # 13. Valid general-Wasm memory exceeding MAX_WASM_PAGES (2048 > 1024)
    huge_mem_mod = build_module([([], [TY_I32])], [0], [([], b"\x41\x01")], [("f", 0, 0)], memory=(1, 2048))
    negs.append(NegCase("out_of_profile_memory_exceeds_limit", "out_of_profile",
                        huge_mem_mod, "validate_err", "memoryExceedsLimit"))

    return negs


# ---------------------------------------------------------------------------
# Engine Runners
# ---------------------------------------------------------------------------
def run_lean_batch(runner_bin: Path, cases: list[tuple[Path, str, list[tuple[str, int]], tuple[int, int] | None, int]]) -> list[dict[str, Any]]:
    lines = []
    for path, func, args, mslice, fuel in cases:
        args_csv = ",".join(f"{t}:{v}" for t, v in args)
        slice_str = f"{mslice[0]}:{mslice[1]}" if mslice else ""
        lines.append(f"{path}\t{func}\t{args_csv}\t\t{slice_str}\t{fuel}")
    proc = subprocess.run(
        [str(runner_bin), "--batch"],
        input=("\n".join(lines) + "\n").encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"wasm_diff_runner failed (rc={proc.returncode}):\n{proc.stderr.decode(errors='replace')}")
    out_lines = [ln for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
    assert len(out_lines) == len(cases), f"Lean batch count mismatch: {len(out_lines)} vs {len(cases)}"
    return [json.loads(ln) for ln in out_lines]


NODE_BATCH_SCRIPT = r"""
const fs = require('node:fs');
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const out = [];
for (const tc of input) {
  try {
    const bytes = fs.readFileSync(tc.path);
    const mod = new WebAssembly.Module(bytes);
    if (!tc.func) {
      out.push({ status: 'ok', results: [], mem_slice_hex: '' });
      continue;
    }
    const inst = new WebAssembly.Instance(mod, {});
    const fn = inst.exports[tc.func];
    const jsArgs = tc.args.map(a => a.type === 'i64' ? BigInt(a.value) : (Number(a.value) | 0));
    try {
      const rv = fn(...jsArgs);
      let results = [];
      if (rv !== undefined) {
        if (tc.ret_type === 'i64') {
          results = [{ type: 'i64', signed: BigInt.asIntN(64, rv).toString() }];
        } else {
          results = [{ type: 'i32', signed: (rv | 0).toString() }];
        }
      }
      let memHex = '';
      if (tc.mem_slice && inst.exports.memory) {
        const [off, len] = tc.mem_slice;
        const view = new Uint8Array(inst.exports.memory.buffer, off, len);
        memHex = Buffer.from(view).toString('hex');
      }
      out.push({ status: 'ok', results, mem_slice_hex: memHex });
    } catch (e) {
      out.push({ status: 'trap', results: [], mem_slice_hex: '', error: String(e) });
    }
  } catch (e) {
    out.push({ status: 'compile_err', results: [], mem_slice_hex: '', error: String(e) });
  }
}
process.stdout.write(JSON.stringify(out));
"""


def run_node_batch(spec_list: list[dict[str, Any]]) -> list[dict[str, Any]]:
    proc = subprocess.run(
        ["node", "-e", NODE_BATCH_SCRIPT],
        input=json.dumps(spec_list).encode("utf-8"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"node batch failed (rc={proc.returncode}):\n{proc.stderr.decode(errors='replace')}")
    return json.loads(proc.stdout.decode("utf-8"))


def run_wasmtime_one(path: Path, func: str, args: list[tuple[str, int]], ret_type: str) -> dict[str, Any]:
    cmd = [
        "wasmtime", "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", "simd=n",
        "-W", "relaxed-simd=n",
        "-W", "threads=n",
        "-W", "shared-memory=n",
        "-W", "multi-memory=n",
        "-W", "memory64=n",
        "--invoke", func,
        str(path),
    ] + [str(v) for _, v in args]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20.0, check=False)
    if proc.returncode == 0:
        lines = [ln.strip() for ln in proc.stdout.decode("utf-8").splitlines() if ln.strip()]
        val_str = lines[-1] if lines else ""
        return {"status": "ok", "results": [{"type": ret_type, "signed": val_str}]}
    err = proc.stderr.decode("utf-8", errors="replace").strip()
    if "trap" in err.lower() or "unreachable" in err.lower() or "out of bounds" in err.lower() or "division by zero" in err.lower() or "integer overflow" in err.lower():
        return {"status": "trap", "results": [], "error": err.splitlines()[-1] if err else ""}
    return {"status": "err", "results": [], "error": err.splitlines()[-1] if err else f"rc={proc.returncode}"}


def run_wasmtime_validate_only(path: Path) -> bool:
    """Return True if wasmtime compiles/validates the module with default general-Wasm flags."""
    proc = subprocess.run(
        ["wasmtime", "compile", "-C", "cache=n", "-C", "parallel-compilation=n", "-o", "/dev/null", str(path)],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20.0, check=False,
    )
    return proc.returncode == 0


def bytes_to_wast_hex(bs: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in bs)


def run_w3c_positive_batch(cases: list[DiffCase], lean_results: list[dict[str, Any]], workdir: Path) -> None:
    """Verify EXACT SAME .wasm bytes on W3C wasm 3.0.0 reference interpreter against Lean's exact outcomes."""
    wast_lines: list[str] = []
    for tc, lr in zip(cases, lean_results):
        hex_str = bytes_to_wast_hex(tc.wasm_bytes)
        wast_lines.append(f'(module binary "{hex_str}")')
        arg_str = " ".join(f'({t}.const {v})' for t, v in tc.args)
        inv = f'(invoke "{tc.func}" {arg_str})'
        if lr["status"] == "ok":
            rv = lr["results"][0]
            wast_lines.append(f'(assert_return {inv} ({rv["type"]}.const {rv["signed"]}))')
        elif lr["status"] == "trap":
            wast_lines.append(f'(assert_trap {inv} "")')
        else:
            raise AssertionError(f"Unexpected Lean status on positive case {tc.name}: {lr}")
    wast_path = workdir / "positive_w3c.wast"
    wast_path.write_text("\n".join(wast_lines) + "\n", encoding="utf-8")
    proc = subprocess.run(["wasm", str(wast_path)], stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120.0, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"W3C wasm 3.0.0 positive assertion failure:\n"
            f"stdout: {proc.stdout.decode(errors='replace')}\n"
            f"stderr: {proc.stderr.decode(errors='replace')}"
        )


def run_w3c_malformed_check(neg: NegCase, workdir: Path) -> bool:
    """Return True if W3C wasm 3.0.0 rejects this binary (either malformed or invalid)."""
    hex_str = bytes_to_wast_hex(neg.wasm_bytes)
    # Try loading directly as a module; non-zero exit means W3C rejected it!
    p = workdir / f"w3c_neg_{neg.name}.wasm"
    p.write_bytes(neg.wasm_bytes)
    proc = subprocess.run(["wasm", "-d", str(p)], stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20.0, check=False)
    return proc.returncode != 0


def get_tool_version(cmd: list[str]) -> str:
    proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          timeout=15.0, check=False)
    txt = (proc.stdout.decode(errors="replace") + "\n" + proc.stderr.decode(errors="replace")).strip()
    return txt.splitlines()[0] if txt else "unknown"


def run_dynamic_axiom_audit(workdir: Path) -> dict[str, Any]:
    """Run dynamic `Lean.collectAxioms` across ALL constants in `WrelaTargets.Isa.Wasm`
    plus static forbidden-keyword scan of `Wasm.lean`."""
    audit_script = workdir / "wasm_dynamic_axioms.lean"
    audit_script.write_text(
        """import Lean
import WrelaTargets.Isa.Wasm

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let modName := `WrelaTargets.Isa.Wasm
  let some idx := env.getModuleIdx? modName
    | throwError "module not found: {modName}"
  let constNames := env.header.moduleData[idx.toNat]!.constNames
  let mut total := 0
  let mut thmCount := 0
  let mut seenAxioms : List Name := []
  let mut bad : List (Name × List Name) := []
  for c in constNames do
    total := total + 1
    if let some (.thmInfo _) := env.find? c then
      thmCount := thmCount + 1
    let axioms ← Lean.collectAxioms c
    for a in axioms do
      if !(seenAxioms.contains a) then
        seenAxioms := seenAxioms ++ [a]
    let extra := axioms.toList.filter (fun a => !(allowed.contains a))
    if !extra.isEmpty then
      bad := (c, extra) :: bad
  if !bad.isEmpty then
    throwError "FORBIDDEN AXIOMS in {modName}: {bad}"
  let axStr := String.intercalate "," (seenAxioms.map toString)
  IO.println s!"DYNAMIC_AXIOM_AUDIT_OK module={modName} constants={total} theorems={thmCount} axioms=[{axStr}] forbidden=0"
""",
        encoding="utf-8",
    )
    proc = subprocess.run(
        ["lake", "env", "lean", str(audit_script)],
        cwd=str(REPO_ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=180.0,
        check=False,
    )
    combined = proc.stdout.decode("utf-8", errors="replace") + "\n" + proc.stderr.decode("utf-8", errors="replace")
    if proc.returncode != 0:
        raise RuntimeError(f"Dynamic Lean.collectAxioms audit failed (rc={proc.returncode}):\n{combined}")
    if re.search(r"(?m)^warning:", combined):
        raise RuntimeError(f"Lean emitted warning during dynamic axiom audit:\n{combined}")
    m = re.search(
        r"DYNAMIC_AXIOM_AUDIT_OK module=WrelaTargets\.Isa\.Wasm constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
        combined,
    )
    if not m:
        raise RuntimeError(f"Could not parse DYNAMIC_AXIOM_AUDIT_OK output:\n{combined}")

    # Static forbidden-keyword scan using audit_tcb_defs comment/string stripper
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import audit_tcb_defs  # noqa: E402

    bad_re = re.compile(r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b")
    code = audit_tcb_defs.strip_lean_comments(WASM_LEAN_PATH.read_text(encoding="utf-8"), strip_strings=True)
    hits = [
        hm.group(0)
        for hm in bad_re.finditer(code)
        if not ((hm.start() > 0 and code[hm.start() - 1] == "'") or (hm.end() < len(code) and code[hm.end()] == "'"))
    ]
    if hits:
        raise RuntimeError(f"Forbidden Lean tokens in {WASM_LEAN_PATH}: {sorted(set(hits))}")

    axioms_list = [a.strip() for a in m.group(3).split(",") if a.strip()]
    return {
        "module": "WrelaTargets.Isa.Wasm",
        "constants": int(m.group(1)),
        "theorems": int(m.group(2)),
        "axioms": sorted(axioms_list),
        "forbidden_tokens": 0,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="4-Engine Differential Oracle for wasm_int")
    ap.add_argument("--count", type=int, default=220, help="Number of seeded generated programs (>= 200)")
    ap.add_argument("--seed", type=int, default=20261228, help="Deterministic PRNG seed")
    ap.add_argument("--runner", type=Path, default=DEFAULT_RUNNER, help="Path to Lean wasm_diff_runner binary")
    ap.add_argument("--jobs", type=int, default=min(16, max(4, (os.cpu_count() or 4))), help="Wasmtime worker threads")
    ap.add_argument("--skip-axiom-audit", action="store_true", help="Skip dynamic Lean.collectAxioms audit")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON report")
    args = ap.parse_args()

    t_start = time.perf_counter()

    if not args.runner.is_file():
        print(f"ERROR: Lean runner not found at {args.runner}. Run `lake build wasm_diff_runner` first.", file=sys.stderr)
        return 2
    for tool in ("wasm", "wasmtime", "node"):
        if not shutil.which(tool):
            print(f"ERROR: required Wasm engine '{tool}' not found on PATH", file=sys.stderr)
            return 2

    versions = {
        "w3c_wasm": get_tool_version(["wasm", "-v"]),
        "wasmtime": get_tool_version(["wasmtime", "--version"]),
        "node": get_tool_version(["node", "--version"]),
    }

    cov: set[str] = set()
    gen_cases = generate_random_cases(args.count, args.seed, cov)
    edge_cases = build_edge_cases(cov)
    all_pos = gen_cases + edge_cases
    neg_cases = build_negative_cases()

    missing_instrs = sorted(ALL_102_INSTRS - cov)
    assert not missing_instrs, f"Missing wasm_int instruction coverage: {missing_instrs}"

    discrepancies: list[dict[str, Any]] = []
    axiom_audit: dict[str, Any] | None = None
    axiom_s = 0.0

    with tempfile.TemporaryDirectory(prefix="wrela_wasm_diff_") as tmp:
        workdir = Path(tmp)
        if not args.skip_axiom_audit:
            t0 = time.perf_counter()
            axiom_audit = run_dynamic_axiom_audit(workdir)
            axiom_s = time.perf_counter() - t0
        # Write exact .wasm bytes for all positive cases
        pos_paths: list[Path] = []
        for i, tc in enumerate(all_pos):
            p = workdir / f"pos_{i:04d}_{tc.name}.wasm"
            p.write_bytes(tc.wasm_bytes)
            pos_paths.append(p)

        # 1. Lean wasm_diff_runner (batch)
        t0 = time.perf_counter()
        lean_pos = run_lean_batch(
            args.runner,
            [(p, tc.func, tc.args, tc.mem_slice, tc.fuel) for p, tc in zip(pos_paths, all_pos)],
        )
        lean_pos_s = time.perf_counter() - t0

        # Check every positive case decoded, validated, round-tripped, and did not run out of fuel
        for tc, lr in zip(all_pos, lean_pos):
            if lr["status"] not in ("ok", "trap") or not lr.get("roundtrip_ok", False):
                discrepancies.append({
                    "case": tc.name, "suite": tc.suite, "seed": args.seed,
                    "reason": "lean_unexpected_status_or_roundtrip",
                    "wasm_hex": tc.wasm_bytes.hex(),
                    "lean": lr,
                })

        # 2. Node/V8 (batch — checks both return values AND linear memory slice!)
        t0 = time.perf_counter()
        node_spec = [
            {
                "path": str(p),
                "func": tc.func,
                "args": [{"type": t, "value": str(v)} for t, v in tc.args],
                "ret_type": tc.ret_type,
                "mem_slice": list(tc.mem_slice) if tc.mem_slice else None,
            }
            for p, tc in zip(pos_paths, all_pos)
        ]
        node_pos = run_node_batch(node_spec)
        node_pos_s = time.perf_counter() - t0

        # 3. Wasmtime (parallel thread pool over exact same .wasm files)
        t0 = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            wt_pos = list(pool.map(
                lambda item: run_wasmtime_one(item[0], item[1].func, item[1].args, item[1].ret_type),
                zip(pos_paths, all_pos),
            ))
        wt_pos_s = time.perf_counter() - t0

        # Compare Lean vs Node vs Wasmtime on EVERY positive + edge case
        for tc, lr, nr, wr in zip(all_pos, lean_pos, node_pos, wt_pos):
            lean_status = lr["status"]
            node_status = nr["status"]
            wt_status = wr["status"]
            ok = (lean_status == node_status == wt_status)
            if ok and lean_status == "ok":
                l_val = lr["results"][0]["signed"]
                n_val = nr["results"][0]["signed"]
                w_val = wr["results"][0]["signed"]
                if not (l_val == n_val == w_val):
                    ok = False
                if tc.mem_slice and lr["mem_slice_hex"] != nr["mem_slice_hex"]:
                    ok = False
            if not ok:
                discrepancies.append({
                    "case": tc.name, "suite": tc.suite, "seed": args.seed,
                    "args": tc.args, "wasm_sha256": hashlib.sha256(tc.wasm_bytes).hexdigest(),
                    "wasm_hex": tc.wasm_bytes.hex(),
                    "lean": lr, "node": nr, "wasmtime": wr,
                })

        # 4. W3C reference interpreter (`wasm 3.0.0`) on EXACT SAME .wasm bytes
        t0 = time.perf_counter()
        if not discrepancies:
            run_w3c_positive_batch(all_pos, lean_pos, workdir)
        w3c_pos_s = time.perf_counter() - t0

        # --- Negative Suites C (malformed) & D (out-of-profile) ---
        t0 = time.perf_counter()
        neg_paths: list[Path] = []
        for i, nc in enumerate(neg_cases):
            p = workdir / f"neg_{i:03d}_{nc.name}.wasm"
            p.write_bytes(nc.wasm_bytes)
            neg_paths.append(p)

        lean_neg = run_lean_batch(args.runner, [(p, "", [], None, 1000) for p in neg_paths])
        node_neg = run_node_batch([{"path": str(p), "func": "", "args": [], "ret_type": "i32", "mem_slice": None} for p in neg_paths])

        malformed_count = 0
        out_of_profile_count = 0
        out_of_profile_accepted_by_general = 0

        for nc, p, lr, nr in zip(neg_cases, neg_paths, lean_neg, node_neg):
            err_txt = lr.get("error") or ""
            if lr["status"] != nc.expected_lean_status or nc.expected_err_substr not in err_txt:
                discrepancies.append({
                    "case": nc.name, "category": nc.category,
                    "reason": "lean_negative_mismatch",
                    "expected_status": nc.expected_lean_status,
                    "expected_substr": nc.expected_err_substr,
                    "lean": lr,
                    "wasm_hex": nc.wasm_bytes.hex(),
                })
                continue

            if nc.category == "malformed":
                malformed_count += 1
                w3c_rej = run_w3c_malformed_check(nc, workdir)
                wt_ok = run_wasmtime_validate_only(p)
                node_rej = (nr["status"] == "compile_err")
                if not (w3c_rej and (not wt_ok) and node_rej):
                    discrepancies.append({
                        "case": nc.name, "category": "malformed",
                        "reason": "general_engine_failed_to_reject_malformed",
                        "w3c_rejected": w3c_rej, "wasmtime_accepted": wt_ok, "node_rejected": node_rej,
                        "lean": lr, "wasm_hex": nc.wasm_bytes.hex(),
                    })
            else:
                out_of_profile_count += 1
                # Out-of-profile: MUST be rejected by Lean (already asserted above);
                # record whether general Wasm engines accept it (demonstrating subset enforcement!)
                if nr["status"] == "ok":
                    out_of_profile_accepted_by_general += 1

        neg_s = time.perf_counter() - t0

    total_s = time.perf_counter() - t_start
    ok_count = sum(1 for r in lean_pos if r["status"] == "ok")
    trap_count = sum(1 for r in lean_pos if r["status"] == "trap")

    summary = {
        "seed": args.seed,
        "engines": versions,
        "axiom_audit": axiom_audit,
        "instruction_coverage": {"covered": len(cov), "total": len(ALL_102_INSTRS)},
        "counts": {
            "generated_positive": len(gen_cases),
            "directed_edge": len(edge_cases),
            "total_executed_4engine": len(all_pos),
            "outcomes_ok": ok_count,
            "outcomes_trap": trap_count,
            "negative_malformed": malformed_count,
            "negative_out_of_profile": out_of_profile_count,
            "out_of_profile_accepted_by_v8": out_of_profile_accepted_by_general,
            "discrepancies": len(discrepancies),
        },
        "timings_sec": {
            "axiom_audit": round(axiom_s, 3),
            "lean_positive": round(lean_pos_s, 3),
            "node_positive": round(node_pos_s, 3),
            "wasmtime_positive": round(wt_pos_s, 3),
            "w3c_positive": round(w3c_pos_s, 3),
            "negatives": round(neg_s, 3),
            "total": round(total_s, 3),
        },
        "discrepancies": discrepancies,
    }

    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("=" * 72)
    print("4-Engine Wasm Differential Oracle (`wasm_int`)")
    print("=" * 72)
    print(f"  Seed:                    {args.seed}")
    print(f"  Engines:                 Lean wasm_diff_runner | {versions['w3c_wasm']} | {versions['wasmtime']} | node {versions['node']}")
    if axiom_audit is not None:
        print(
            f"  Dynamic axiom audit:     {axiom_audit['module']} "
            f"constants={axiom_audit['constants']} theorems={axiom_audit['theorems']} "
            f"axioms={axiom_audit['axioms']} forbidden=0"
        )
    print(f"  Instruction coverage:    {len(cov)}/{len(ALL_102_INSTRS)} wasm_int ops")
    print(f"  Generated programs:      {len(gen_cases)}")
    print(f"  Directed edge cases:     {len(edge_cases)}")
    print(f"  Total 4-engine cases:    {len(all_pos)} ({ok_count} ok, {trap_count} trap)")
    print(f"  Negative (malformed):    {malformed_count} (rejected by Lean + W3C + Wasmtime + Node)")
    print(f"  Negative (out-profile):  {out_of_profile_count} (strictly rejected by Lean; {out_of_profile_accepted_by_general} accepted by general Node/V8)")
    print(f"  Timings (s):             axiom={axiom_s:.2f}s lean={lean_pos_s:.2f}s node={node_pos_s:.2f}s wasmtime={wt_pos_s:.2f}s w3c={w3c_pos_s:.2f}s neg={neg_s:.2f}s total={total_s:.2f}s")
    print(f"  Discrepancies:           {len(discrepancies)}")
    print("=" * 72)

    if discrepancies:
        print("DISCREPANCIES DETECTED:", file=sys.stderr)
        print(json.dumps(discrepancies[:5], indent=2), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
