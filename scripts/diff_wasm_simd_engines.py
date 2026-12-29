#!/usr/bin/env python3
"""
4-Engine SIMD Differential Oracle for `wasm_simd128` (`WrelaTargets.Isa.WasmSimd`).

Executes the EXACT SAME `.wasm` binary bytes across FOUR independent engines:
  1. Lean `wasm_simd_diff_runner` (`WrelaTargets.Isa.WasmSimd` — Tier 0B formal model)
  2. W3C reference interpreter (`wasm 3.0.0`)
  3. `wasmtime` (`-W simd=y -W relaxed-simd=n`)
  4. `node` (V8)

Suites:
  A. Deterministic seeded well-typed `wasm_simd128` program generator (`--count N`,
     default 220) covering ALL 18 integer SIMD opcodes plus `v128` locals,
     `select`/`drop` on `v128`, `v128` block/if result types, internal `v128` helper
     calls, unaligned 16-byte loads/stores, and mixed scalar/SIMD control flow.
  B. Directed edge-case suite:
     - All 18 integer SIMD instructions & little-endian byte/lane layout
     - Lane boundaries (`0..3` for `i32x4`, `0..1` for `i64x2`)
     - Unaligned 16-byte loads/stores (offsets 1, 3, 7, 15; align 0..4)
     - Last valid 16-byte address (`65520`) vs 1-byte OOB overrun traps (`65521`)
       and 32-bit wraparound traps (`addr = -1, offset = 1`) for load AND store
     - Shift mask boundaries (`0, 1, 31, 32, 63, 64, 65, -1, INT32_MIN, INT32_MAX`)
     - Maximal `u64`/`i64` arithmetic edge values
     - Both reference SIMD workloads (`dot_u16` U16->U64 and ordered `U32` `mask_batch`)
       across zero, odd, vector-multiple, and remainder-tail lengths verified
       against exact Python reference oracles AND asserting `cost.simd > 0`
     - Conservative scalar parity check (`wasm_diff_runner` == `wasm_simd_diff_runner`)
  C. Malformed / invalid SIMD negative corpus (bad lanes `i32x4 >= 4`, `i64x2 >= 2`,
     bad alignment `align = 5`) — rejected by Lean AND all 3 general engines.
  D. Out-of-profile negative corpus:
     - Relaxed SIMD (`i8x16.relaxed_swizzle`), float SIMD (`f32x4.add`, `f64x2.add`,
       `f32x4.splat`, `f64x2.splat`), unsupported SIMD opcodes (`i8x16.add`,
       `v128.bitselect`), `v128` in exported function param/result (`exportUsesV128`),
       shared memory, atomics, `memory.grow`, imports, start, table, scalar float
     - Scalar `wasm_int` decoder (`wasm_diff_runner`) strictly rejecting SIMD code
     - Live `wasmtime -W simd=n -W relaxed-simd=n` rejecting SIMD modules while
       accepting scalar equivalents!

Requires ZERO discrepancies across all 4 engines.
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
import struct
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
WASM_SIMD_LEAN_PATH = REPO_ROOT / "lean" / "targets" / "WrelaTargets" / "Isa" / "WasmSimd.lean"
DEFAULT_SIMD_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_simd_diff_runner"
DEFAULT_SCALAR_RUNNER = REPO_ROOT / ".lake" / "build" / "bin" / "wasm_diff_runner"

INT32_MIN = -2147483648
INT32_MAX = 2147483647
INT64_MIN = -9223372036854775808
INT64_MAX = 9223372036854775807

ALL_18_SIMD_OPS = {
    "v128.load",
    "v128.store",
    "v128.const",
    "v128.not",
    "v128.and",
    "v128.andnot",
    "v128.or",
    "v128.xor",
    "i32x4.eq",
    "i32x4.extract_lane",
    "i64x2.splat",
    "i64x2.extract_lane",
    "i64x2.replace_lane",
    "i64x2.add",
    "i64x2.sub",
    "i64x2.mul",
    "i64x2.shl",
    "i64x2.shr_u",
}
assert len(ALL_18_SIMD_OPS) == 18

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


class SimdCodeBuilder:
    def __init__(self, cov: set[str] | None = None):
        self.buf = bytearray()
        self.cov = cov

    def _hit(self, name: str) -> None:
        if self.cov is not None:
            self.cov.add(name)

    def raw(self, bs: bytes) -> "SimdCodeBuilder":
        self.buf += bs
        return self

    def op(self, byte_val: int) -> "SimdCodeBuilder":
        self.buf.append(byte_val)
        return self

    def block(self, bt: int, inner: bytes) -> "SimdCodeBuilder":
        self.buf += bytes([0x02, bt]) + inner + b"\x0B"
        return self

    def loop(self, bt: int, inner: bytes) -> "SimdCodeBuilder":
        self.buf += bytes([0x03, bt]) + inner + b"\x0B"
        return self

    def if_(self, bt: int, then_b: bytes, else_b: bytes | None = None) -> "SimdCodeBuilder":
        self.buf += bytes([0x04, bt]) + then_b
        if else_b is not None:
            self.buf += b"\x05" + else_b
        self.buf += b"\x0B"
        return self

    def br(self, l: int) -> "SimdCodeBuilder":
        self.buf += b"\x0C" + u32_leb(l); return self

    def br_if(self, l: int) -> "SimdCodeBuilder":
        self.buf += b"\x0D" + u32_leb(l); return self

    def return_(self) -> "SimdCodeBuilder":
        self.buf.append(0x0F); return self

    def call(self, idx: int) -> "SimdCodeBuilder":
        self.buf += b"\x10" + u32_leb(idx); return self

    def drop(self) -> "SimdCodeBuilder":
        self.buf.append(0x1A); return self

    def select(self) -> "SimdCodeBuilder":
        self.buf.append(0x1B); return self

    def local_get(self, i: int) -> "SimdCodeBuilder":
        self.buf += b"\x20" + u32_leb(i); return self

    def local_set(self, i: int) -> "SimdCodeBuilder":
        self.buf += b"\x21" + u32_leb(i); return self

    def local_tee(self, i: int) -> "SimdCodeBuilder":
        self.buf += b"\x22" + u32_leb(i); return self

    def i32_const(self, v: int) -> "SimdCodeBuilder":
        self.buf += b"\x41" + s32_leb(v); return self

    def i64_const(self, v: int) -> "SimdCodeBuilder":
        self.buf += b"\x42" + s64_leb(v); return self

    def memop(self, opcode: int, align: int, offset: int) -> "SimdCodeBuilder":
        self.buf += bytes([opcode]) + u32_leb(align) + u32_leb(offset); return self

    # --- Integer SIMD instructions ---
    def v128_load(self, align: int = 0, offset: int = 0) -> "SimdCodeBuilder":
        self._hit("v128.load")
        self.buf += b"\xFD" + u32_leb(0) + u32_leb(align) + u32_leb(offset)
        return self

    def v128_store(self, align: int = 0, offset: int = 0) -> "SimdCodeBuilder":
        self._hit("v128.store")
        self.buf += b"\xFD" + u32_leb(11) + u32_leb(align) + u32_leb(offset)
        return self

    def v128_const_bytes(self, raw16: bytes) -> "SimdCodeBuilder":
        assert len(raw16) == 16
        self._hit("v128.const")
        self.buf += b"\xFD" + u32_leb(12) + raw16
        return self

    def v128_const_i64x2(self, lo: int, hi: int) -> "SimdCodeBuilder":
        return self.v128_const_bytes(struct.pack("<QQ", lo & 0xFFFFFFFFFFFFFFFF, hi & 0xFFFFFFFFFFFFFFFF))

    def v128_const_i32x4(self, l0: int, l1: int, l2: int, l3: int) -> "SimdCodeBuilder":
        return self.v128_const_bytes(struct.pack("<IIII", l0 & 0xFFFFFFFF, l1 & 0xFFFFFFFF,
                                                 l2 & 0xFFFFFFFF, l3 & 0xFFFFFFFF))

    def i64x2_splat(self) -> "SimdCodeBuilder":
        self._hit("i64x2.splat"); self.buf += b"\xFD" + u32_leb(18); return self

    def i32x4_extract_lane(self, lane: int) -> "SimdCodeBuilder":
        self._hit("i32x4.extract_lane"); self.buf += b"\xFD" + u32_leb(27) + bytes([lane]); return self

    def i64x2_extract_lane(self, lane: int) -> "SimdCodeBuilder":
        self._hit("i64x2.extract_lane"); self.buf += b"\xFD" + u32_leb(29) + bytes([lane]); return self

    def i64x2_replace_lane(self, lane: int) -> "SimdCodeBuilder":
        self._hit("i64x2.replace_lane"); self.buf += b"\xFD" + u32_leb(30) + bytes([lane]); return self

    def i32x4_eq(self) -> "SimdCodeBuilder":
        self._hit("i32x4.eq"); self.buf += b"\xFD" + u32_leb(55); return self

    def v128_not(self) -> "SimdCodeBuilder":
        self._hit("v128.not"); self.buf += b"\xFD" + u32_leb(77); return self

    def v128_and(self) -> "SimdCodeBuilder":
        self._hit("v128.and"); self.buf += b"\xFD" + u32_leb(78); return self

    def v128_andnot(self) -> "SimdCodeBuilder":
        self._hit("v128.andnot"); self.buf += b"\xFD" + u32_leb(79); return self

    def v128_or(self) -> "SimdCodeBuilder":
        self._hit("v128.or"); self.buf += b"\xFD" + u32_leb(80); return self

    def v128_xor(self) -> "SimdCodeBuilder":
        self._hit("v128.xor"); self.buf += b"\xFD" + u32_leb(81); return self

    def i64x2_shl(self) -> "SimdCodeBuilder":
        self._hit("i64x2.shl"); self.buf += b"\xFD" + u32_leb(203); return self

    def i64x2_shr_u(self) -> "SimdCodeBuilder":
        self._hit("i64x2.shr_u"); self.buf += b"\xFD" + u32_leb(205); return self

    def i64x2_add(self) -> "SimdCodeBuilder":
        self._hit("i64x2.add"); self.buf += b"\xFD" + u32_leb(206); return self

    def i64x2_sub(self) -> "SimdCodeBuilder":
        self._hit("i64x2.sub"); self.buf += b"\xFD" + u32_leb(209); return self

    def i64x2_mul(self) -> "SimdCodeBuilder":
        self._hit("i64x2.mul"); self.buf += b"\xFD" + u32_leb(213); return self

    def finish(self) -> bytes:
        return bytes(self.buf)


@dataclass
class SimdDiffCase:
    name: str
    suite: str  # "generated" | "edge" | "workload" | "scalar_parity"
    wasm_bytes: bytes
    func: str
    args: list[tuple[str, int]]
    ret_type: str  # "i32" | "i64"
    mem_slice: tuple[int, int] | None = None
    fuel: int = 200000
    expected_oracle: int | None = None
    expected_mem_hex: str | None = None
    require_simd_cost_pos: bool = False
    require_mem16_obs_pos: bool = False


@dataclass
class NegCase:
    name: str
    category: str  # "malformed" | "out_of_profile"
    wasm_bytes: bytes
    expected_lean_status: str  # "decode_err" | "validate_err"
    expected_err_substr: str


# ---------------------------------------------------------------------------
# Random generators for Suite A (>= 220 well-typed wasm_simd128 programs)
# ---------------------------------------------------------------------------
def rand_i32(rng: random.Random) -> int:
    choices = [0, 1, -1, 2, 7, 31, 32, 33, 63, 64, 65, 127, 255,
               INT32_MAX, INT32_MIN, rng.randint(INT32_MIN, INT32_MAX)]
    return rng.choice(choices) if rng.random() < 0.45 else rng.randint(INT32_MIN, INT32_MAX)


def rand_i64(rng: random.Random) -> int:
    choices = [0, 1, -1, 2, -2, 63, 64, 65, 0xFFFF, 0xFFFFFFFF,
               INT32_MAX, INT32_MIN, INT64_MAX, INT64_MIN,
               rng.randint(INT64_MIN, INT64_MAX)]
    return rng.choice(choices) if rng.random() < 0.45 else rng.randint(INT64_MIN, INT64_MAX)


def rand_v128_bytes(rng: random.Random) -> bytes:
    if rng.random() < 0.3:
        lo = rand_i64(rng) & 0xFFFFFFFFFFFFFFFF
        hi = rand_i64(rng) & 0xFFFFFFFFFFFFFFFF
        return struct.pack("<QQ", lo, hi)
    return bytes(rng.randrange(256) for _ in range(16))


def gen_v128_expr(rng: random.Random, cb: SimdCodeBuilder, depth: int) -> None:
    """Emit well-typed `v128` expression using locals 0,1=i64, 2=i32, 3,4=v128."""
    if depth <= 0 or rng.random() < 0.25:
        pick = rng.randrange(4)
        if pick == 0:
            cb.local_get(rng.choice([3, 4]))
        elif pick == 1:
            cb.v128_const_bytes(rand_v128_bytes(rng))
        elif pick == 2:
            cb.local_get(rng.choice([0, 1])).i64x2_splat()
        else:
            cb.local_get(rng.choice([3, 4])).local_get(rng.choice([0, 1])).i64x2_replace_lane(rng.choice([0, 1]))
        return
    kind = rng.randrange(7)
    if kind == 0:
        gen_v128_expr(rng, cb, depth - 1)
        cb.v128_not()
    elif kind == 1:
        gen_v128_expr(rng, cb, depth - 1)
        gen_v128_expr(rng, cb, depth - 1)
        op_choice = rng.randrange(5)
        if op_choice == 0: cb.v128_and()
        elif op_choice == 1: cb.v128_andnot()
        elif op_choice == 2: cb.v128_or()
        elif op_choice == 3: cb.v128_xor()
        else: cb.i32x4_eq()
    elif kind == 2:
        gen_v128_expr(rng, cb, depth - 1)
        gen_v128_expr(rng, cb, depth - 1)
        op_choice = rng.randrange(3)
        if op_choice == 0: cb.i64x2_add()
        elif op_choice == 1: cb.i64x2_sub()
        else: cb.i64x2_mul()
    elif kind == 3:
        gen_v128_expr(rng, cb, depth - 1)
        if rng.random() < 0.5:
            cb.local_get(2)
        else:
            cb.i32_const(rng.choice([0, 1, 7, 16, 31, 32, 48, 63, 64, 65, -1]))
        if rng.random() < 0.5:
            cb.i64x2_shl()
        else:
            cb.i64x2_shr_u()
    elif kind == 4:
        gen_v128_expr(rng, cb, depth - 1)
        cb.local_get(rng.choice([0, 1])).i64x2_replace_lane(rng.choice([0, 1]))
    elif kind == 5:
        # `select` on v128!
        gen_v128_expr(rng, cb, depth - 1)
        gen_v128_expr(rng, cb, depth - 1)
        cb.local_get(2).i32_const(rng.randint(0, 3)).op(0x71)  # i32.and
        cb.select()
    else:
        # `local.tee` + `drop` on v128
        gen_v128_expr(rng, cb, depth - 1)
        cb.local_tee(4)
        gen_v128_expr(rng, cb, depth - 1)
        cb.drop()


def generate_random_simd_cases(count: int, seed: int, cov: set[str]) -> list[SimdDiffCase]:
    rng = random.Random(seed)
    cases: list[SimdDiffCase] = []
    for idx in range(count):
        template = idx % 6
        x0 = rand_i64(rng)
        x1 = rand_i64(rng)
        s0 = rand_i32(rng)
        if template == 0:
            # Pure v128 expression tree -> extract i64 lanes and fold
            cb = SimdCodeBuilder(cov)
            # params: 0=i64, 1=i64, 2=i32; locals: 3=v128, 4=v128
            cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(3)
            cb.v128_const_bytes(rand_v128_bytes(rng)).local_set(4)
            gen_v128_expr(rng, cb, 3)
            cb.local_tee(3)
            cb.i64x2_extract_lane(0)
            cb.local_get(3).i64x2_extract_lane(1)
            cb.op(0x85)  # i64.xor
            mod = build_module(
                types=[([TY_I64, TY_I64, TY_I32], [TY_I64])],
                funcs=[0],
                codes=[([(2, TY_V128)], cb.finish())],
                exports=[("run", 0, 0)],
            )
            cases.append(SimdDiffCase(f"gen_{idx:03d}_v128_i64", "generated", mod, "run",
                                      [("i64", x0), ("i64", x1), ("i32", s0)], "i64",
                                      require_simd_cost_pos=True))
        elif template == 1:
            # i32x4.eq + i32x4.extract_lane across all 4 lanes -> returns i32
            cb = SimdCodeBuilder(cov)
            cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(3)
            cb.v128_const_bytes(rand_v128_bytes(rng)).local_set(4)
            gen_v128_expr(rng, cb, 2)
            gen_v128_expr(rng, cb, 2)
            cb.i32x4_eq().local_set(3)
            cb.local_get(3).i32x4_extract_lane(0)
            cb.local_get(3).i32x4_extract_lane(1).i32_const(3).op(0x6C).op(0x73)  # *3 ^
            cb.local_get(3).i32x4_extract_lane(2).i32_const(5).op(0x6C).op(0x6A)  # *5 +
            cb.local_get(3).i32x4_extract_lane(3).i32_const(7).op(0x6C).op(0x73)  # *7 ^
            mod = build_module(
                types=[([TY_I64, TY_I64, TY_I32], [TY_I32])],
                funcs=[0],
                codes=[([(2, TY_V128)], cb.finish())],
                exports=[("run", 0, 0)],
            )
            cases.append(SimdDiffCase(f"gen_{idx:03d}_i32x4_eq", "generated", mod, "run",
                                      [("i64", x0), ("i64", x1), ("i32", s0)], "i32",
                                      require_simd_cost_pos=True))
        elif template == 2:
            # Unaligned v128.store + v128.load + scalar overlapping loads/stores
            cb = SimdCodeBuilder(cov)
            cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(3)
            cb.v128_const_bytes(rand_v128_bytes(rng)).local_set(4)
            for _ in range(3):
                addr = rng.choice([0, 1, 3, 7, 15, 16, 23, 32, 41])
                off = rng.choice([0, 1, 3, 7])
                al = rng.randint(0, 4)
                cb.i32_const(addr)
                gen_v128_expr(rng, cb, 2)
                cb.v128_store(al, off)
            # Load back unaligned and combine with scalar i32.load8_u
            addr_l = rng.choice([0, 1, 3, 7, 15, 21, 33])
            off_l = rng.choice([0, 1, 5])
            al_l = rng.randint(0, 4)
            cb.i32_const(addr_l).v128_load(al_l, off_l).local_set(3)
            cb.local_get(3).i64x2_extract_lane(0)
            cb.local_get(3).i64x2_extract_lane(1).op(0x7C)  # i64.add
            cb.i32_const(addr_l + off_l).memop(0x2D, 0, 0).op(0xAD).op(0x85)  # load8_u extend_u xor
            mod = build_module(
                types=[([TY_I64, TY_I64, TY_I32], [TY_I64])],
                funcs=[0],
                codes=[([(2, TY_V128)], cb.finish())],
                exports=[("run", 0, 0), ("memory", 2, 0)],
                memory=(1, 1),
            )
            cases.append(SimdDiffCase(f"gen_{idx:03d}_v128_mem", "generated", mod, "run",
                                      [("i64", x0), ("i64", x1), ("i32", s0)], "i64",
                                      mem_slice=(0, 64), require_simd_cost_pos=True,
                                      require_mem16_obs_pos=True))
        elif template == 3:
            # Internal helper call taking and returning `v128`! (Host ABI stays scalar!)
            # func 0 (internal): (v128, v128, i32) -> (v128)
            hcb = SimdCodeBuilder(cov)
            hcb.local_get(0).local_get(1).i64x2_add()
            hcb.local_get(0).local_get(1).v128_andnot()
            hcb.v128_xor()
            hcb.local_get(2).i64x2_shl()
            hcb.local_get(1).local_get(2).i64x2_shr_u()
            hcb.i64x2_sub()
            # func 1 (exported): (i64, i64, i32) -> (i64)
            ecb = SimdCodeBuilder(cov)
            ecb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(3)
            ecb.v128_const_bytes(rand_v128_bytes(rng)).local_set(4)
            ecb.local_get(3).local_get(4).local_get(2).call(0)
            ecb.local_get(3).i64x2_mul().local_set(3)
            ecb.local_get(3).i64x2_extract_lane(0)
            ecb.local_get(3).i64x2_extract_lane(1).op(0x7D)  # i64.sub
            mod = build_module(
                types=[([TY_V128, TY_V128, TY_I32], [TY_V128]), ([TY_I64, TY_I64, TY_I32], [TY_I64])],
                funcs=[0, 1],
                codes=[([], hcb.finish()), ([(2, TY_V128)], ecb.finish())],
                exports=[("run", 0, 1)],
            )
            cases.append(SimdDiffCase(f"gen_{idx:03d}_v128_call", "generated", mod, "run",
                                      [("i64", x0), ("i64", x1), ("i32", s0)], "i64",
                                      require_simd_cost_pos=True))
        elif template == 4:
            # Structured control flow with `v128` block/if result types and loop accumulation
            cb = SimdCodeBuilder(cov)
            # params: 0=i64, 1=i64, 2=i32; locals: 3=v128, 4=v128, 5=i32 (loop counter)
            iters = rng.randint(2, 12)
            cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(3)
            cb.v128_const_bytes(rand_v128_bytes(rng)).local_set(4)
            cb.i32_const(iters).local_set(5)
            # Loop updating v128 accumulator
            loop_b = SimdCodeBuilder(cov)
            then_b = SimdCodeBuilder(cov).local_get(3).local_get(4).i64x2_add().finish()
            else_b = SimdCodeBuilder(cov).local_get(3).local_get(4).v128_xor().finish()
            loop_b.local_get(5).i32_const(1).op(0x71).if_(TY_V128, then_b, else_b).local_set(3)
            loop_b.local_get(4).local_get(5).i64x2_shr_u().v128_not().local_set(4)
            loop_b.local_get(5).i32_const(1).op(0x6B).local_tee(5).br_if(0)
            cb.block(BT_VOID, SimdCodeBuilder(cov).loop(BT_VOID, loop_b.finish()).finish())
            # Typed v128 block with conditional early br
            blk_b = SimdCodeBuilder(cov)
            br_t = SimdCodeBuilder(cov).local_get(3).local_get(4).v128_or().br(1).finish()
            blk_b.local_get(2).i32_const(1).op(0x71).if_(BT_VOID, br_t, None)
            blk_b.local_get(3).local_get(4).i64x2_mul()
            cb.block(TY_V128, blk_b.finish()).local_set(3)
            cb.local_get(3).i64x2_extract_lane(0).local_get(3).i64x2_extract_lane(1).op(0x85)
            mod = build_module(
                types=[([TY_I64, TY_I64, TY_I32], [TY_I64])],
                funcs=[0],
                codes=[([(2, TY_V128), (1, TY_I32)], cb.finish())],
                exports=[("run", 0, 0)],
            )
            cases.append(SimdDiffCase(f"gen_{idx:03d}_v128_ctrl", "generated", mod, "run",
                                      [("i64", x0), ("i64", x1), ("i32", s0)], "i64",
                                      require_simd_cost_pos=True))
        else:
            # Mixed memory + occasional intentional 1-byte OOB v128 trap
            cb = SimdCodeBuilder(cov)
            cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(3)
            if idx % 29 == 0:
                # Intentional OOB v128.load at 65521
                cb.i32_const(65521).v128_load(0, 0).i64x2_extract_lane(0)
                req_simd = False
                req_m16 = True
            else:
                addr = rng.choice([0, 1, 7, 15, 65520])
                cb.i32_const(addr).local_get(3).v128_store(0, 0)
                cb.i32_const(addr).v128_load(0, 0).local_set(4)
                cb.local_get(4).i64x2_extract_lane(0).local_get(4).i64x2_extract_lane(1).op(0x7C)
                req_simd = True
                req_m16 = True
            mod = build_module(
                types=[([TY_I64, TY_I64, TY_I32], [TY_I64])],
                funcs=[0],
                codes=[([(2, TY_V128)], cb.finish())],
                exports=[("run", 0, 0), ("memory", 2, 0)],
                memory=(1, 1),
            )
            cases.append(SimdDiffCase(f"gen_{idx:03d}_v128_boundary", "generated", mod, "run",
                                      [("i64", x0), ("i64", x1), ("i32", s0)], "i64",
                                      require_simd_cost_pos=req_simd,
                                      require_mem16_obs_pos=req_m16))
    return cases


# ---------------------------------------------------------------------------
# SIMD Workload Builders (`dot_u16` and `mask_batch`)
# ---------------------------------------------------------------------------
def build_dot_u16_simd_module(xs: list[int], ys: list[int], cov: set[str]) -> bytes:
    """Self-contained `wasm_simd128` dot_u16 module (U16 -> exact U64).
    func 0: dot_u16(a_ptr, b_ptr, n) -> i64
    func 1 (exported `run`): initializes arrays in linear memory and calls dot_u16."""
    assert len(xs) == len(ys)
    n = len(xs)
    a_ptr = 0
    b_ptr = 4096

    # func 0: dot_u16(a_ptr:0, b_ptr:1, n:2) -> i64
    # locals: 3=i(i32), 4=off(i32), 5=va(v128), 6=vb(v128), 7=mask16(v128), 8=vacc(v128), 9=acc(i64)
    f0 = SimdCodeBuilder(cov)
    f0.i32_const(0).local_set(3)
    f0.v128_const_i64x2(0x000000000000FFFF, 0x000000000000FFFF).local_set(7)
    f0.i64_const(0).i64x2_splat().local_set(8)

    # Vector loop: 8 u16s per 16-byte v128.load
    vloop = SimdCodeBuilder(cov)
    vloop.local_get(3).i32_const(8).op(0x6A).local_get(2).op(0x4B).br_if(1)  # i+8 >_u n -> br_if done
    vloop.local_get(3).i32_const(1).op(0x74).local_set(4)  # off = i << 1
    vloop.local_get(0).local_get(4).op(0x6A).v128_load(0, 0).local_set(5)  # va
    vloop.local_get(1).local_get(4).op(0x6A).v128_load(0, 0).local_set(6)  # vb
    # sub-lanes (0, 4)
    vloop.local_get(8).local_get(5).local_get(7).v128_and().local_get(6).local_get(7).v128_and().i64x2_mul().i64x2_add().local_set(8)
    # sub-lanes (1, 5)
    vloop.local_get(8).local_get(5).i32_const(16).i64x2_shr_u().local_get(7).v128_and()
    vloop.local_get(6).i32_const(16).i64x2_shr_u().local_get(7).v128_and().i64x2_mul().i64x2_add().local_set(8)
    # sub-lanes (2, 6)
    vloop.local_get(8).local_get(5).i32_const(32).i64x2_shr_u().local_get(7).v128_and()
    vloop.local_get(6).i32_const(32).i64x2_shr_u().local_get(7).v128_and().i64x2_mul().i64x2_add().local_set(8)
    # sub-lanes (3, 7)
    vloop.local_get(8).local_get(5).i32_const(48).i64x2_shr_u()
    vloop.local_get(6).i32_const(48).i64x2_shr_u().i64x2_mul().i64x2_add().local_set(8)
    vloop.local_get(3).i32_const(8).op(0x6A).local_set(3)
    vloop.br(0)
    f0.block(BT_VOID, SimdCodeBuilder(cov).loop(BT_VOID, vloop.finish()).finish())

    # Reduce 2x u64 lanes
    f0.local_get(8).i64x2_extract_lane(0).local_get(8).i64x2_extract_lane(1).op(0x7C).local_set(9)

    # Scalar remainder tail (0..7 elements, zero out-of-range reads)
    tloop = SimdCodeBuilder(cov)
    tloop.local_get(3).local_get(2).op(0x4F).br_if(1)  # i >=_u n -> br_if done
    tloop.local_get(3).i32_const(1).op(0x74).local_set(4)
    tloop.local_get(9)
    tloop.local_get(0).local_get(4).op(0x6A).memop(0x33, 0, 0)  # i64.load16_u
    tloop.local_get(1).local_get(4).op(0x6A).memop(0x33, 0, 0)  # i64.load16_u
    tloop.op(0x7E).op(0x7C).local_set(9)  # mul, add
    tloop.local_get(3).i32_const(1).op(0x6A).local_set(3)
    tloop.br(0)
    f0.block(BT_VOID, SimdCodeBuilder(cov).loop(BT_VOID, tloop.finish()).finish())
    f0.local_get(9)

    # func 1 (exported `run`): store xs/ys into memory, call dot_u16
    f1 = SimdCodeBuilder(cov)
    for idx, (xv, yv) in enumerate(zip(xs, ys)):
        f1.i32_const(a_ptr + 2 * idx).i32_const(xv).memop(0x3B, 0, 0)  # i32.store16
        f1.i32_const(b_ptr + 2 * idx).i32_const(yv).memop(0x3B, 0, 0)
    f1.i32_const(a_ptr).i32_const(b_ptr).i32_const(n).call(0)

    return build_module(
        types=[([TY_I32, TY_I32, TY_I32], [TY_I64]), ([], [TY_I64])],
        funcs=[0, 1],
        codes=[([(2, TY_I32), (4, TY_V128), (1, TY_I64)], f0.finish()), ([], f1.finish())],
        exports=[("run", 0, 1), ("memory", 2, 0)],
        memory=(1, 1),
    )


def build_mask_batch_simd_module(reqs: list[int], avail: int, cov: set[str]) -> bytes:
    """Self-contained `wasm_simd128` ordered U32 mask batch module:
    `(required[j] & available) == required[j]`.
    func 0: mask_batch(req_ptr, out_ptr, n, avail) -> i32
    func 1 (exported `run`): initializes req[], calls mask_batch, returns (count << 32) | fnv32(out[0..n))."""
    n = len(reqs)
    req_ptr = 0
    out_ptr = 4096

    # func 0: mask_batch(req_ptr:0, out_ptr:1, n:2, avail:3) -> i32
    # locals: 4=j(i32), 5=cnt(i32), 6=m0, 7=m1, 8=m2, 9=m3, 10=req(i32), 11=avail64(i64),
    #         12=vavail(v128), 13=vreq(v128), 14=veq(v128)
    f0 = SimdCodeBuilder(cov)
    # avail64 = (u64(avail) << 32) | u64(avail)
    f0.local_get(3).op(0xAD).i64_const(32).op(0x86)  # extend_i32_u, shl 32
    f0.local_get(3).op(0xAD).op(0x84).local_set(11)  # or
    f0.local_get(11).i64x2_splat().local_set(12)
    f0.i32_const(0).local_set(4)
    f0.i32_const(0).local_set(5)

    # Vector loop: 4 u32 masks per iteration
    vloop = SimdCodeBuilder(cov)
    vloop.local_get(4).i32_const(4).op(0x6A).local_get(2).op(0x4B).br_if(1)
    vloop.local_get(0).local_get(4).i32_const(2).op(0x74).op(0x6A).v128_load(0, 0).local_set(13)
    vloop.local_get(13).local_get(12).v128_and().local_get(13).i32x4_eq().local_set(14)
    for lane, loc in [(0, 6), (1, 7), (2, 8), (3, 9)]:
        vloop.local_get(14).i32x4_extract_lane(lane).i32_const(1).op(0x71).local_set(loc)
    for lane, loc in [(0, 6), (1, 7), (2, 8), (3, 9)]:
        if lane == 0:
            vloop.local_get(1).local_get(4).op(0x6A).local_get(loc).memop(0x3A, 0, 0)
        else:
            vloop.local_get(1).local_get(4).i32_const(lane).op(0x6A).op(0x6A).local_get(loc).memop(0x3A, 0, 0)
    vloop.local_get(5).local_get(6).op(0x6A).local_get(7).op(0x6A).local_get(8).op(0x6A).local_get(9).op(0x6A).local_set(5)
    vloop.local_get(4).i32_const(4).op(0x6A).local_set(4)
    vloop.br(0)
    f0.block(BT_VOID, SimdCodeBuilder(cov).loop(BT_VOID, vloop.finish()).finish())

    # Scalar remainder tail (0..3 elements)
    tloop = SimdCodeBuilder(cov)
    tloop.local_get(4).local_get(2).op(0x4F).br_if(1)
    tloop.local_get(0).local_get(4).i32_const(2).op(0x74).op(0x6A).memop(0x28, 0, 0).local_set(10)
    tloop.local_get(10).local_get(3).op(0x71).local_get(10).op(0x46).local_set(6)
    tloop.local_get(1).local_get(4).op(0x6A).local_get(6).memop(0x3A, 0, 0)
    tloop.local_get(5).local_get(6).op(0x6A).local_set(5)
    tloop.local_get(4).i32_const(1).op(0x6A).local_set(4)
    tloop.br(0)
    f0.block(BT_VOID, SimdCodeBuilder(cov).loop(BT_VOID, tloop.finish()).finish())
    f0.local_get(5)

    # func 1 (exported `run`): store reqs, call mask_batch, return (count << 32) | fnv32(out[0..n))
    # locals: 0=cnt(i32), 1=h(i32), 2=k(i32)
    f1 = SimdCodeBuilder(cov)
    for idx, rv in enumerate(reqs):
        signed_rv = rv if rv < (1 << 31) else rv - (1 << 32)
        f1.i32_const(req_ptr + 4 * idx).i32_const(signed_rv).memop(0x36, 0, 0)  # i32.store
    signed_av = avail if avail < (1 << 31) else avail - (1 << 32)
    f1.i32_const(req_ptr).i32_const(out_ptr).i32_const(n).i32_const(signed_av).call(0).local_set(0)
    # FNV-1a 32-bit over out[0..n)
    f1.i32_const(0x811C9DC5 - (1 << 32)).local_set(1)
    f1.i32_const(0).local_set(2)
    hloop = SimdCodeBuilder(cov)
    hloop.local_get(2).i32_const(n).op(0x4F).br_if(1)
    hloop.local_get(1).local_get(2).i32_const(out_ptr).op(0x6A).memop(0x2D, 0, 0).op(0x73)  # xor byte
    hloop.i32_const(0x01000193).op(0x6C).local_set(1)  # * prime
    hloop.local_get(2).i32_const(1).op(0x6A).local_set(2)
    hloop.br(0)
    f1.block(BT_VOID, SimdCodeBuilder(cov).loop(BT_VOID, hloop.finish()).finish())
    # Return (u64(cnt) << 32) | u64(h)
    f1.local_get(0).op(0xAD).i64_const(32).op(0x86).local_get(1).op(0xAD).op(0x84)

    return build_module(
        types=[([TY_I32, TY_I32, TY_I32, TY_I32], [TY_I32]), ([], [TY_I64])],
        funcs=[0, 1],
        codes=[([(7, TY_I32), (1, TY_I64), (3, TY_V128)], f0.finish()),
               ([(3, TY_I32)], f1.finish())],
        exports=[("run", 0, 1), ("memory", 2, 0)],
        memory=(1, 1),
    )


def fnv32_bytes(bs: bytes) -> int:
    h = 0x811C9DC5
    for b in bs:
        h = ((h ^ b) * 0x01000193) & 0xFFFFFFFF
    return h


# ---------------------------------------------------------------------------
# Suite B: Directed Edge Cases + SIMD Workloads + Scalar Parity
# ---------------------------------------------------------------------------
def build_edge_and_workload_cases(cov: set[str]) -> list[SimdDiffCase]:
    cases: list[SimdDiffCase] = []

    # 1. Little-endian lane/byte ordering (`v128.const` -> `v128.store` -> `i32x4`/`i64x2` & scalar byte loads)
    le_bytes = bytes(range(16))  # 00 01 02 ... 0f
    for lane in range(4):
        cb = SimdCodeBuilder(cov).v128_const_bytes(le_bytes).i32x4_extract_lane(lane)
        mod = build_module([([], [TY_I32])], [0], [([], cb.finish())], [("run", 0, 0)])
        cases.append(SimdDiffCase(f"edge_le_i32x4_lane_{lane}", "edge", mod, "run", [], "i32",
                                  require_simd_cost_pos=True))
    for lane in range(2):
        cb = SimdCodeBuilder(cov).v128_const_bytes(le_bytes).i64x2_extract_lane(lane)
        mod = build_module([([], [TY_I64])], [0], [([], cb.finish())], [("run", 0, 0)])
        cases.append(SimdDiffCase(f"edge_le_i64x2_lane_{lane}", "edge", mod, "run", [], "i64",
                                  require_simd_cost_pos=True))

    # Byte 0 and byte 15 check after v128.store at address 0
    cb = SimdCodeBuilder(cov)
    cb.i32_const(0).v128_const_bytes(le_bytes).v128_store(4, 0)
    cb.i32_const(0).memop(0x2D, 0, 0).i32_const(8).op(0x74)
    cb.i32_const(15).memop(0x2D, 0, 0).op(0x72)
    mod = build_module([([], [TY_I32])], [0], [([], cb.finish())], [("run", 0, 0), ("memory", 2, 0)], memory=(1, 1))
    cases.append(SimdDiffCase("edge_le_store_byte0_byte15", "edge", mod, "run", [], "i32",
                              mem_slice=(0, 16), expected_oracle=15, expected_mem_hex=le_bytes.hex(),
                              require_simd_cost_pos=True, require_mem16_obs_pos=True))

    # 2. Unaligned 16-byte loads/stores at offsets 1, 3, 7, 15 and alignments 0..4
    for off, al in [(1, 0), (3, 1), (7, 2), (15, 3), (16, 4)]:
        cb = SimdCodeBuilder(cov)
        cb.i32_const(off).v128_const_bytes(le_bytes).v128_store(al, 0)
        cb.i32_const(off).v128_load(al, 0).local_set(0)
        cb.local_get(0).i64x2_extract_lane(0).local_get(0).i64x2_extract_lane(1).op(0x85)
        mod = build_module([([], [TY_I64])], [0], [([(1, TY_V128)], cb.finish())],
                           [("run", 0, 0), ("memory", 2, 0)], memory=(1, 1))
        cases.append(SimdDiffCase(f"edge_unaligned_off{off}_al{al}", "edge", mod, "run", [], "i64",
                                  mem_slice=(0, 32), require_simd_cost_pos=True, require_mem16_obs_pos=True))

    # 3. Exact 16-byte memory boundary: 65520 succeeds, 65521 traps, addr=-1 offset=1 traps (load & store!)
    for tag, addr, off, is_store in [
        ("v128_load_inbounds_65520", 65520, 0, False),
        ("v128_load_oob_65521", 65521, 0, False),
        ("v128_load_wrap_oob", -1, 1, False),
        ("v128_load_offset_inbounds", 65504, 16, False),
        ("v128_load_offset_oob", 65504, 17, False),
        ("v128_store_inbounds_65520", 65520, 0, True),
        ("v128_store_oob_65521", 65521, 0, True),
        ("v128_store_wrap_oob", -1, 1, True),
        ("v128_store_offset_oob", 65504, 17, True),
    ]:
        cb = SimdCodeBuilder(cov)
        # Seed sentinel bytes at 65520
        cb.i32_const(65520).v128_const_bytes(le_bytes).v128_store(0, 0)
        if is_store:
            cb.local_get(0).v128_const_i64x2(0x1122334455667788, 0x99AABBCCDDEEFF00).v128_store(0, off)
            cb.i32_const(65520).v128_load(0, 0).i64x2_extract_lane(1)
        else:
            cb.local_get(0).v128_load(0, off).i64x2_extract_lane(1)
        mod = build_module([([TY_I32], [TY_I64])], [0], [([], cb.finish())],
                           [("run", 0, 0), ("memory", 2, 0)], memory=(1, 1))
        cases.append(SimdDiffCase(f"edge_mem_{tag}", "edge", mod, "run", [("i32", addr)], "i64",
                                  require_mem16_obs_pos=True))

    # 4. Shift mask boundaries (0, 1, 31, 32, 63, 64, 65, -1, INT32_MIN, INT32_MAX)
    for sh in [0, 1, 31, 32, 63, 64, 65, -1, INT32_MIN, INT32_MAX]:
        for op_tag, is_shl in [("shl", True), ("shr_u", False)]:
            cb = SimdCodeBuilder(cov)
            cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1)
            cb.local_get(2)
            if is_shl:
                cb.i64x2_shl()
            else:
                cb.i64x2_shr_u()
            cb.local_set(3)
            cb.local_get(3).i64x2_extract_lane(0).local_get(3).i64x2_extract_lane(1).op(0x85)
            mod = build_module([([TY_I64, TY_I64, TY_I32], [TY_I64])], [0],
                               [([(1, TY_V128)], cb.finish())], [("run", 0, 0)])
            cases.append(SimdDiffCase(f"edge_i64x2_{op_tag}_s{sh}", "edge", mod, "run",
                                      [("i64", INT64_MIN + 0x123456789ABCDEF), ("i64", -1), ("i32", sh)],
                                      "i64", require_simd_cost_pos=True))

    # 5. Maximal u64/i64 arithmetic boundaries on i64x2.{add,sub,mul} + replace_lane 0/1
    for tag, a0, a1, b0, b1 in [
        ("max_wrap", INT64_MAX, -1, 1, -1),
        ("min_sub", INT64_MIN, 0, 1, 1),
        ("max_mul", -1, INT64_MAX, -1, INT64_MIN),
        ("u32_sq", 0xFFFFFFFF, 0xFFFF, 0xFFFFFFFF, 0xFFFF),
    ]:
        cb = SimdCodeBuilder(cov)
        # params: 0=a0, 1=a1, 2=b0, 3=b1; locals: 4=va, 5=vb, 6=vr
        cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(4)
        cb.local_get(3).i64x2_splat().local_get(2).i64x2_replace_lane(0).local_set(5)
        cb.local_get(4).local_get(5).i64x2_mul()
        cb.local_get(4).local_get(5).i64x2_add().i64x2_sub().local_set(6)
        cb.local_get(6).i64x2_extract_lane(0).local_get(6).i64x2_extract_lane(1).op(0x85)
        mod = build_module([([TY_I64, TY_I64, TY_I64, TY_I64], [TY_I64])], [0],
                           [([(3, TY_V128)], cb.finish())], [("run", 0, 0)])
        cases.append(SimdDiffCase(f"edge_i64x2_arith_{tag}", "edge", mod, "run",
                                  [("i64", a0), ("i64", a1), ("i64", b0), ("i64", b1)], "i64",
                                  require_simd_cost_pos=True))

    # 6. All 5 bitwise ops (`not`, `and`, `andnot`, `or`, `xor`) + `i32x4.eq` exact lane check
    cb = SimdCodeBuilder(cov)
    cb.local_get(0).i64x2_splat().local_get(1).i64x2_replace_lane(1).local_set(2)
    cb.v128_const_i32x4(0x00000000, 0xFFFFFFFF, 0x55555555, 0xAAAAAAAA).local_set(3)
    cb.local_get(2).local_get(3).v128_and()
    cb.local_get(2).local_get(3).v128_andnot().v128_or()
    cb.local_get(2).i32x4_eq()  # should be all 0xFFFFFFFF since (a&b)|(a&~b) == a!
    cb.v128_not().local_get(3).v128_xor().local_set(4)
    cb.local_get(4).i64x2_extract_lane(0).local_get(4).i64x2_extract_lane(1).op(0x85)
    mod = build_module([([TY_I64, TY_I64], [TY_I64])], [0], [([(3, TY_V128)], cb.finish())], [("run", 0, 0)])
    cases.append(SimdDiffCase("edge_bitwise_andnot_identity", "edge", mod, "run",
                              [("i64", 0x0123456789ABCDEF), ("i64", -0x1122334455667788)], "i64",
                              require_simd_cost_pos=True))

    # 7. Workload 1: `dot_u16` (zero, odd, vector-multiple, remainder tails, max 65535^2)
    wrng = random.Random(20260034)
    for n in [0, 1, 2, 7, 8, 9, 15, 16, 17, 37, 64]:
        if n == 17:
            xs = [0xFFFF] * n
            ys = [0xFFFF] * n
        else:
            xs = [wrng.randint(0, 0xFFFF) for _ in range(n)]
            ys = [wrng.randint(0, 0xFFFF) for _ in range(n)]
        expected_sum = sum(x * y for x, y in zip(xs, ys))
        mod = build_dot_u16_simd_module(xs, ys, cov)
        cases.append(SimdDiffCase(
            f"workload_dot_u16_n{n}", "workload", mod, "run", [], "i64",
            expected_oracle=expected_sum,
            require_simd_cost_pos=True,
            require_mem16_obs_pos=(n >= 8),
        ))

    # 8. Workload 2: ordered `U32` `mask_batch` (zero, odd, vector-multiple, tails)
    for n, avail in [
        (0, 0xFFFFFFFF), (1, 0x00000000), (3, 0x0F0F0F0F), (4, 0xA5A55A5A),
        (5, 0xFFFFFFFF), (7, 0x00FF00FF), (8, 0xF0F0F0F0), (9, 0x12345678),
        (31, 0xDEADBEAF), (37, 0x55AA55AA),
    ]:
        reqs = [
            0 if i == 0 else (avail if i == 1 else (0xFFFFFFFF if i == 2 else wrng.getrandbits(32)))
            for i in range(n)
        ]
        out_bytes = bytes(1 if (r & avail) == r else 0 for r in reqs)
        cnt = sum(out_bytes)
        expected_u64 = (cnt << 32) | fnv32_bytes(out_bytes)
        expected_i64 = expected_u64 if expected_u64 < (1 << 63) else expected_u64 - (1 << 64)
        mod = build_mask_batch_simd_module(reqs, avail, cov)
        cases.append(SimdDiffCase(
            f"workload_mask_batch_n{n}", "workload", mod, "run", [], "i64",
            mem_slice=(4096, n) if n > 0 else None,
            expected_oracle=expected_i64,
            expected_mem_hex=out_bytes.hex() if n > 0 else None,
            require_simd_cost_pos=True,
            require_mem16_obs_pos=(n >= 4),
        ))

    # 9. Conservative scalar parity check: pure `wasm_int` module executed in BOTH
    #    `wasm_diff_runner` and `wasm_simd_diff_runner`
    scb = SimdCodeBuilder()
    scb.local_get(0).local_get(1).op(0x6C).local_get(0).op(0x73)  # (a * b) ^ a
    smod = build_module([([TY_I32, TY_I32], [TY_I32])], [0], [([], scb.finish())], [("run", 0, 0)])
    cases.append(SimdDiffCase("scalar_parity_mul_xor", "scalar_parity", smod, "run",
                              [("i32", 123456), ("i32", -789)], "i32"))

    scb_trap = SimdCodeBuilder()
    scb_trap.local_get(0).local_get(1).op(0x6D)  # i32.div_s
    smod_trap = build_module([([TY_I32, TY_I32], [TY_I32])], [0], [([], scb_trap.finish())], [("run", 0, 0)])
    cases.append(SimdDiffCase("scalar_parity_div_trap", "scalar_parity", smod_trap, "run",
                              [("i32", INT32_MIN), ("i32", -1)], "i32"))

    return cases


# ---------------------------------------------------------------------------
# Suites C & D: Negative Rejection Corpora
# ---------------------------------------------------------------------------
def build_negative_cases() -> list[NegCase]:
    negs: list[NegCase] = []

    # --- Suite C: Malformed / Invalid SIMD (rejected by Lean AND W3C + Wasmtime + Node) ---
    # 1. Bad lane index for i32x4.extract_lane (lane = 4)
    bad_lane_i32x4 = build_module(
        [([], [TY_I32])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x1B\x04")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("malformed_bad_lane_i32x4_4", "malformed", bad_lane_i32x4,
                        "decode_err", "invalidLaneIndex"))

    # 2. Bad lane index for i64x2.extract_lane (lane = 2)
    bad_lane_i64x2_ext = build_module(
        [([], [TY_I64])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x1D\x02")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("malformed_bad_lane_i64x2_extract_2", "malformed", bad_lane_i64x2_ext,
                        "decode_err", "invalidLaneIndex"))

    # 3. Bad lane index for i64x2.replace_lane (lane = 2)
    bad_lane_i64x2_rep = build_module(
        [([], [TY_I64])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\x42\x01\xFD\x1E\x02\xFD\x1D\x00")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("malformed_bad_lane_i64x2_replace_2", "malformed", bad_lane_i64x2_rep,
                        "decode_err", "invalidLaneIndex"))

    # 4. Bad alignment on v128.load (`align = 5`, 2^5 = 32 > 16)
    bad_align_load = build_module(
        [([TY_I32], [TY_I64])], [0],
        [([], b"\x20\x00\xFD\x00\x05\x00\xFD\x1D\x00")],
        [("f", 0, 0)], memory=(1, 1),
    )
    negs.append(NegCase("malformed_v128_load_align_5", "malformed", bad_align_load,
                        "validate_err", "badAlignment"))

    # 5. Bad alignment on v128.store (`align = 5`, 2^5 = 32 > 16)
    bad_align_store = build_module(
        [([TY_I32], [TY_I32])], [0],
        [([], b"\x20\x00\xFD\x0C" + b"\x00" * 16 + b"\xFD\x0B\x05\x00\x41\x00")],
        [("f", 0, 0)], memory=(1, 1),
    )
    negs.append(NegCase("malformed_v128_store_align_5", "malformed", bad_align_store,
                        "validate_err", "badAlignment"))

    # 6. Type mismatch: passing i64 instead of v128 to v128.not
    bad_ty_v128 = build_module(
        [([TY_I64], [TY_I64])], [0],
        [([], b"\x20\x00\xFD\x4D\xFD\x1D\x00")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("malformed_v128_type_mismatch", "malformed", bad_ty_v128,
                        "validate_err", "typeMismatch"))

    # --- Suite D: Valid general Wasm OUT OF `wasm_simd128` profile (STRICTLY REJECTED by Lean) ---
    # 1. Relaxed SIMD: i8x16.relaxed_swizzle (`0xFD 0x80 0x02` = subOp 256)
    relaxed_mod = build_module(
        [([], [TY_I64])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x80\x02\xFD\x1D\x00")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("out_of_profile_relaxed_simd_swizzle", "out_of_profile", relaxed_mod,
                        "decode_err", "relaxedSimdForbidden"))

    # 2. Float SIMD: f32x4.add (`0xFD 0xE4 0x01`)
    f32x4_add_mod = build_module(
        [([], [TY_I64])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\xE4\x01\xFD\x1D\x00")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("out_of_profile_float_simd_f32x4_add", "out_of_profile", f32x4_add_mod,
                        "decode_err", "floatSimdForbidden"))

    # 3. Float SIMD: f64x2.add (`0xFD 0xF0 0x01`)
    f64x2_add_mod = build_module(
        [([], [TY_I64])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\xF0\x01\xFD\x1D\x00")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("out_of_profile_float_simd_f64x2_add", "out_of_profile", f64x2_add_mod,
                        "decode_err", "floatSimdForbidden"))

    # 4. Unsupported integer SIMD sub-opcode: i8x16.add (`0xFD 0x6E`)
    i8x16_add_mod = build_module(
        [([], [TY_I64])], [0],
        [([], b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x0C" + b"\x00" * 16 + b"\xFD\x6E\xFD\x1D\x00")],
        [("f", 0, 0)],
    )
    negs.append(NegCase("out_of_profile_unsupported_simd_i8x16_add", "out_of_profile", i8x16_add_mod,
                        "decode_err", "unsupportedSimdOpcode"))

    # 5. `v128` in exported function parameter (FORBIDDEN by scalar host ABI!)
    v128_exp_param = build_module(
        [([TY_V128], [TY_I64])], [0],
        [([], b"\x20\x00\xFD\x1D\x00")],
        [("bad_param", 0, 0)],
    )
    negs.append(NegCase("out_of_profile_v128_export_param", "out_of_profile", v128_exp_param,
                        "validate_err", "exportUsesV128"))

    # 6. `v128` in exported function result (FORBIDDEN by scalar host ABI!)
    v128_exp_res = build_module(
        [([TY_I64], [TY_V128])], [0],
        [([], b"\x20\x00\xFD\x12")],
        [("bad_res", 0, 0)],
    )
    negs.append(NegCase("out_of_profile_v128_export_result", "out_of_profile", v128_exp_res,
                        "validate_err", "exportUsesV128"))

    # 7. Shared memory in wasm_simd128 private ABI (FORBIDDEN!)
    shared_mem_mod = b"\x00asm\x01\x00\x00\x00" + enc_section(5, vec([b"\x03\x01\x01"]))
    negs.append(NegCase("out_of_profile_shared_memory", "out_of_profile", shared_mem_mod,
                        "decode_err", "sharedMemoryForbidden"))

    # 8. Atomics prefix `0xFE` (FORBIDDEN!)
    atomic_mod = build_module([([TY_I32], [TY_I32])], [0],
                              [([], b"\x20\x00\xFE\x10\x02\x00")], [("f", 0, 0)], memory=(1, 1))
    negs.append(NegCase("out_of_profile_atomics", "out_of_profile", atomic_mod,
                        "decode_err", "atomicsForbidden"))

    # 9. `memory.grow` (FORBIDDEN!)
    mem_grow_mod = build_module([([], [TY_I32])], [0],
                                [([], b"\x41\x01\x40\x00")], [("f", 0, 0)], memory=(1, 2))
    negs.append(NegCase("out_of_profile_memory_grow", "out_of_profile", mem_grow_mod,
                        "decode_err", "memoryGrowForbidden"))

    # 10. Scalar float opcode (`f64.const`) (FORBIDDEN!)
    f64_mod = build_module([([], [TY_I32])], [0],
                           [([], b"\x44" + b"\x00" * 8 + b"\x1A\x41\x00")], [("f", 0, 0)])
    negs.append(NegCase("out_of_profile_scalar_float", "out_of_profile", f64_mod,
                        "decode_err", "floatForbidden"))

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
        timeout=180.0,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"{runner_bin.name} failed (rc={proc.returncode}):\n{proc.stderr.decode(errors='replace')}")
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


def run_wasmtime_one(path: Path, func: str, args: list[tuple[str, int]], ret_type: str, enable_simd: bool = True) -> dict[str, Any]:
    cmd = [
        "wasmtime", "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", f"simd={'y' if enable_simd else 'n'}",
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
    low = err.lower()
    if any(tok in low for tok in ("trap", "unreachable", "out of bounds", "division by zero", "integer overflow")):
        return {"status": "trap", "results": [], "error": err.splitlines()[-1] if err else ""}
    return {"status": "err", "results": [], "error": err.splitlines()[-1] if err else f"rc={proc.returncode}"}


def run_wasmtime_validate_only(path: Path, enable_simd: bool = True) -> tuple[bool, str]:
    cmd = [
        "wasmtime", "compile",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", f"simd={'y' if enable_simd else 'n'}",
        "-W", "relaxed-simd=n",
        "-o", "/dev/null",
        str(path),
    ]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20.0, check=False)
    return (proc.returncode == 0, proc.stderr.decode("utf-8", errors="replace").strip())


def bytes_to_wast_hex(bs: bytes) -> str:
    return "".join(f"\\{b:02x}" for b in bs)


def run_w3c_positive_batch(cases: list[SimdDiffCase], lean_results: list[dict[str, Any]], workdir: Path) -> None:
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
    wast_path = workdir / "positive_simd_w3c.wast"
    wast_path.write_text("\n".join(wast_lines) + "\n", encoding="utf-8")
    proc = subprocess.run(["wasm", str(wast_path)], stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180.0, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"W3C wasm 3.0.0 positive SIMD assertion failure:\n"
            f"stdout: {proc.stdout.decode(errors='replace')}\n"
            f"stderr: {proc.stderr.decode(errors='replace')}"
        )


def run_w3c_malformed_check(neg: NegCase, workdir: Path) -> bool:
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
    """Run dynamic `Lean.collectAxioms` across ALL constants in `WrelaTargets.Isa.WasmSimd`
    plus static forbidden-keyword scan of `WasmSimd.lean`."""
    audit_script = workdir / "wasm_simd_dynamic_axioms.lean"
    audit_script.write_text(
        """import Lean
import WrelaTargets.Isa.WasmSimd

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let modName := `WrelaTargets.Isa.WasmSimd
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
        timeout=240.0,
        check=False,
    )
    combined = proc.stdout.decode("utf-8", errors="replace") + "\n" + proc.stderr.decode("utf-8", errors="replace")
    if proc.returncode != 0:
        raise RuntimeError(f"Dynamic Lean.collectAxioms audit failed (rc={proc.returncode}):\n{combined}")
    if re.search(r"(?m)^warning:", combined):
        raise RuntimeError(f"Lean emitted warning during dynamic axiom audit:\n{combined}")
    m = re.search(
        r"DYNAMIC_AXIOM_AUDIT_OK module=WrelaTargets\.Isa\.WasmSimd constants=(\d+) theorems=(\d+) axioms=\[([^\]]*)\] forbidden=0",
        combined,
    )
    if not m:
        raise RuntimeError(f"Could not parse DYNAMIC_AXIOM_AUDIT_OK output:\n{combined}")

    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import audit_tcb_defs  # noqa: E402

    bad_re = re.compile(r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b")
    code = audit_tcb_defs.strip_lean_comments(WASM_SIMD_LEAN_PATH.read_text(encoding="utf-8"), strip_strings=True)
    hits = [
        hm.group(0)
        for hm in bad_re.finditer(code)
        if not ((hm.start() > 0 and code[hm.start() - 1] == "'") or (hm.end() < len(code) and code[hm.end()] == "'"))
    ]
    if hits:
        raise RuntimeError(f"Forbidden Lean tokens in {WASM_SIMD_LEAN_PATH}: {sorted(set(hits))}")

    axioms_list = [a.strip() for a in m.group(3).split(",") if a.strip()]
    return {
        "module": "WrelaTargets.Isa.WasmSimd",
        "constants": int(m.group(1)),
        "theorems": int(m.group(2)),
        "axioms": sorted(axioms_list),
        "forbidden_tokens": 0,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="4-Engine Differential Oracle for wasm_simd128")
    ap.add_argument("--count", type=int, default=220, help="Number of seeded generated SIMD programs (>= 220)")
    ap.add_argument("--seed", type=int, default=20261228, help="Deterministic PRNG seed")
    ap.add_argument("--runner", type=Path, default=DEFAULT_SIMD_RUNNER, help="Path to Lean wasm_simd_diff_runner")
    ap.add_argument("--scalar-runner", type=Path, default=DEFAULT_SCALAR_RUNNER, help="Path to Lean wasm_diff_runner")
    ap.add_argument("--jobs", type=int, default=min(16, max(4, (os.cpu_count() or 4))), help="Wasmtime worker threads")
    ap.add_argument("--skip-axiom-audit", action="store_true", help="Skip dynamic Lean.collectAxioms audit")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON report")
    args = ap.parse_args()

    t_start = time.perf_counter()

    if not args.runner.is_file():
        print(f"ERROR: Lean SIMD runner not found at {args.runner}. Run `lake build wasm_simd_diff_runner` first.", file=sys.stderr)
        return 2
    if not args.scalar_runner.is_file():
        print(f"ERROR: Lean scalar runner not found at {args.scalar_runner}. Run `lake build wasm_diff_runner` first.", file=sys.stderr)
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
    gen_cases = generate_random_simd_cases(args.count, args.seed, cov)
    edge_cases = build_edge_and_workload_cases(cov)
    all_pos = gen_cases + edge_cases
    neg_cases = build_negative_cases()

    missing_ops = sorted(ALL_18_SIMD_OPS - cov)
    assert not missing_ops, f"Missing wasm_simd128 opcode coverage: {missing_ops}"

    discrepancies: list[dict[str, Any]] = []
    axiom_audit: dict[str, Any] | None = None
    axiom_s = 0.0

    with tempfile.TemporaryDirectory(prefix="wrela_wasm_simd_diff_") as tmp:
        workdir = Path(tmp)
        if not args.skip_axiom_audit:
            t0 = time.perf_counter()
            axiom_audit = run_dynamic_axiom_audit(workdir)
            axiom_s = time.perf_counter() - t0
        pos_paths: list[Path] = []
        for i, tc in enumerate(all_pos):
            p = workdir / f"pos_{i:04d}_{tc.name}.wasm"
            p.write_bytes(tc.wasm_bytes)
            pos_paths.append(p)

        # 1. Lean wasm_simd_diff_runner (batch)
        t0 = time.perf_counter()
        lean_pos = run_lean_batch(
            args.runner,
            [(p, tc.func, tc.args, tc.mem_slice, tc.fuel) for p, tc in zip(pos_paths, all_pos)],
        )
        lean_pos_s = time.perf_counter() - t0

        for tc, lr in zip(all_pos, lean_pos):
            if lr["status"] not in ("ok", "trap") or not lr.get("roundtrip_ok", False):
                discrepancies.append({
                    "case": tc.name, "suite": tc.suite, "seed": args.seed,
                    "reason": "lean_unexpected_status_or_roundtrip",
                    "wasm_hex": tc.wasm_bytes.hex(), "lean": lr,
                })
            if tc.require_simd_cost_pos and lr["cost"]["simd"] <= 0:
                discrepancies.append({
                    "case": tc.name, "suite": tc.suite,
                    "reason": "expected_nonzero_simd_cost", "lean": lr,
                })
            if tc.require_mem16_obs_pos and lr.get("mem16_obs_count", 0) <= 0:
                discrepancies.append({
                    "case": tc.name, "suite": tc.suite,
                    "reason": "expected_nonzero_mem16_obs", "lean": lr,
                })

        # 2. Node/V8 (batch)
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

        # 3. Wasmtime (parallel pool, SIMD enabled, relaxed-SIMD disabled)
        t0 = time.perf_counter()
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            wt_pos = list(pool.map(
                lambda item: run_wasmtime_one(item[0], item[1].func, item[1].args, item[1].ret_type, True),
                zip(pos_paths, all_pos),
            ))
        wt_pos_s = time.perf_counter() - t0

        # Compare Lean vs Node vs Wasmtime + Python workload oracle
        for tc, lr, nr, wr in zip(all_pos, lean_pos, node_pos, wt_pos):
            ok = (lr["status"] == nr["status"] == wr["status"])
            if ok and lr["status"] == "ok":
                l_val = lr["results"][0]["signed"]
                n_val = nr["results"][0]["signed"]
                w_val = wr["results"][0]["signed"]
                if not (l_val == n_val == w_val):
                    ok = False
                if tc.expected_oracle is not None and l_val != str(tc.expected_oracle):
                    ok = False
                if tc.mem_slice and lr["mem_slice_hex"] != nr["mem_slice_hex"]:
                    ok = False
                if tc.expected_mem_hex is not None and lr["mem_slice_hex"] != tc.expected_mem_hex:
                    ok = False
            if not ok:
                discrepancies.append({
                    "case": tc.name, "suite": tc.suite, "seed": args.seed,
                    "args": tc.args, "expected_oracle": tc.expected_oracle,
                    "wasm_sha256": hashlib.sha256(tc.wasm_bytes).hexdigest(),
                    "wasm_hex": tc.wasm_bytes.hex(),
                    "lean": lr, "node": nr, "wasmtime": wr,
                })

        # 4. W3C reference interpreter (`wasm 3.0.0`) on EXACT SAME .wasm bytes
        t0 = time.perf_counter()
        if not discrepancies:
            run_w3c_positive_batch(all_pos, lean_pos, workdir)
        w3c_pos_s = time.perf_counter() - t0

        # 5. Scalar parity & cross-profile rejection gates:
        #    (a) Scalar modules give identical outcomes in `wasm_diff_runner` and `wasm_simd_diff_runner`
        #    (b) Scalar `wasm_diff_runner` strictly REJECTS SIMD modules (`simdForbidden`)
        #    (c) Live `wasmtime -W simd=n -W relaxed-simd=n` REJECTS SIMD modules and ACCEPTS scalar modules
        t0 = time.perf_counter()
        scalar_cases = [(p, tc, lr) for p, tc, lr in zip(pos_paths, all_pos, lean_pos) if tc.suite == "scalar_parity"]
        scalar_lean_res = run_lean_batch(
            args.scalar_runner,
            [(p, tc.func, tc.args, tc.mem_slice, tc.fuel) for p, tc, _ in scalar_cases],
        )
        scalar_parity_checked = 0
        for (p, tc, simd_r), scal_r in zip(scalar_cases, scalar_lean_res):
            scalar_parity_checked += 1
            if simd_r["status"] != scal_r["status"] or simd_r["results"] != scal_r["results"] or simd_r["trap_kind"] != scal_r["trap_kind"]:
                discrepancies.append({
                    "case": tc.name, "reason": "scalar_vs_simd_runner_parity_mismatch",
                    "simd": simd_r, "scalar": scal_r,
                })
            wt_ok_nosimd, wt_err = run_wasmtime_validate_only(p, enable_simd=False)
            if not wt_ok_nosimd:
                discrepancies.append({
                    "case": tc.name, "reason": "wasmtime_nosimd_rejected_scalar_module", "error": wt_err,
                })

        # Sample SIMD modules (including both workloads) checked against scalar decoder + wasmtime -W simd=n
        simd_probe_indices = [0, 1, 2] + [
            i for i, tc in enumerate(all_pos) if tc.name in ("workload_dot_u16_n16", "workload_mask_batch_n8")
        ]
        scalar_rej_res = run_lean_batch(
            args.scalar_runner,
            [(pos_paths[i], "", [], None, 1000) for i in simd_probe_indices],
        )
        scalar_rejected_simd = 0
        wasmtime_nosimd_rejected_simd = 0
        for idx, sr in zip(simd_probe_indices, scalar_rej_res):
            tc = all_pos[idx]
            if sr["status"] != "decode_err" or "simdForbidden" not in (sr.get("error") or ""):
                discrepancies.append({
                    "case": tc.name, "reason": "scalar_decoder_failed_to_reject_simd", "scalar": sr,
                })
            else:
                scalar_rejected_simd += 1
            wt_ok, wt_err = run_wasmtime_validate_only(pos_paths[idx], enable_simd=False)
            if wt_ok or "simd" not in wt_err.lower():
                discrepancies.append({
                    "case": tc.name, "reason": "wasmtime_nosimd_did_not_reject_simd_with_simd_error",
                    "accepted": wt_ok, "stderr": wt_err,
                })
            else:
                wasmtime_nosimd_rejected_simd += 1

        # 6. Negative Suites C (malformed) & D (out-of-profile)
        neg_paths: list[Path] = []
        for i, nc in enumerate(neg_cases):
            p = workdir / f"neg_{i:03d}_{nc.name}.wasm"
            p.write_bytes(nc.wasm_bytes)
            neg_paths.append(p)

        lean_neg = run_lean_batch(args.runner, [(p, "", [], None, 1000) for p in neg_paths])
        node_neg = run_node_batch([{"path": str(p), "func": "", "args": [], "ret_type": "i32", "mem_slice": None} for p in neg_paths])

        malformed_count = 0
        out_of_profile_count = 0
        out_of_profile_accepted_by_v8 = 0

        for nc, p, lr, nr in zip(neg_cases, neg_paths, lean_neg, node_neg):
            err_txt = lr.get("error") or ""
            if lr["status"] != nc.expected_lean_status or nc.expected_err_substr not in err_txt:
                discrepancies.append({
                    "case": nc.name, "category": nc.category,
                    "reason": "lean_negative_mismatch",
                    "expected_status": nc.expected_lean_status,
                    "expected_substr": nc.expected_err_substr,
                    "lean": lr, "wasm_hex": nc.wasm_bytes.hex(),
                })
                continue

            if nc.category == "malformed":
                malformed_count += 1
                w3c_rej = run_w3c_malformed_check(nc, workdir)
                wt_ok, _ = run_wasmtime_validate_only(p, enable_simd=True)
                node_rej = (nr["status"] == "compile_err")
                if not (w3c_rej and (not wt_ok) and node_rej):
                    discrepancies.append({
                        "case": nc.name, "category": "malformed",
                        "reason": "general_engine_failed_to_reject_malformed_simd",
                        "w3c_rejected": w3c_rej, "wasmtime_accepted": wt_ok, "node_rejected": node_rej,
                        "lean": lr, "wasm_hex": nc.wasm_bytes.hex(),
                    })
            else:
                out_of_profile_count += 1
                if nr["status"] == "ok":
                    out_of_profile_accepted_by_v8 += 1

        neg_s = time.perf_counter() - t0

    total_s = time.perf_counter() - t_start
    ok_count = sum(1 for r in lean_pos if r["status"] == "ok")
    trap_count = sum(1 for r in lean_pos if r["status"] == "trap")
    workload_count = sum(1 for tc in all_pos if tc.suite == "workload")
    edge_only_count = sum(1 for tc in all_pos if tc.suite == "edge")

    summary = {
        "seed": args.seed,
        "engines": versions,
        "axiom_audit": axiom_audit,
        "simd_opcode_coverage": {"covered": len(cov), "total": len(ALL_18_SIMD_OPS)},
        "counts": {
            "generated_simd": len(gen_cases),
            "directed_edge": edge_only_count,
            "workloads": workload_count,
            "scalar_parity": scalar_parity_checked,
            "total_executed_4engine": len(all_pos),
            "outcomes_ok": ok_count,
            "outcomes_trap": trap_count,
            "negative_malformed": malformed_count,
            "negative_out_of_profile": out_of_profile_count,
            "out_of_profile_accepted_by_v8": out_of_profile_accepted_by_v8,
            "scalar_decoder_rejected_simd": scalar_rejected_simd,
            "wasmtime_nosimd_rejected_simd": wasmtime_nosimd_rejected_simd,
            "discrepancies": len(discrepancies),
        },
        "timings_sec": {
            "axiom_audit": round(axiom_s, 3),
            "lean_positive": round(lean_pos_s, 3),
            "node_positive": round(node_pos_s, 3),
            "wasmtime_positive": round(wt_pos_s, 3),
            "w3c_positive": round(w3c_pos_s, 3),
            "negatives_and_gates": round(neg_s, 3),
            "total": round(total_s, 3),
        },
        "discrepancies": discrepancies,
    }

    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print("=" * 76)
    print("4-Engine Wasm SIMD Differential Oracle (`wasm_simd128`)")
    print("=" * 76)
    print(f"  Seed:                     {args.seed}")
    print(f"  Engines:                  Lean wasm_simd_diff_runner | {versions['w3c_wasm']} | {versions['wasmtime']} | node {versions['node']}")
    if axiom_audit is not None:
        print(
            f"  Dynamic axiom audit:      {axiom_audit['module']} "
            f"constants={axiom_audit['constants']} theorems={axiom_audit['theorems']} "
            f"axioms={axiom_audit['axioms']} forbidden=0"
        )
    print(f"  SIMD opcode coverage:     {len(cov)}/{len(ALL_18_SIMD_OPS)} required SIMD ops")
    print(f"  Generated SIMD programs:  {len(gen_cases)}")
    print(f"  Directed edge cases:      {edge_only_count}")
    print(f"  SIMD workloads:           {workload_count} (dot_u16 + mask_batch vs Python oracle)")
    print(f"  Scalar parity cases:      {scalar_parity_checked} (wasm_diff_runner == wasm_simd_diff_runner)")
    print(f"  Total 4-engine cases:     {len(all_pos)} ({ok_count} ok, {trap_count} trap)")
    print(f"  Negative (malformed):     {malformed_count} (rejected by Lean + W3C + Wasmtime + Node)")
    print(f"  Negative (out-profile):   {out_of_profile_count} (strictly rejected by Lean; {out_of_profile_accepted_by_v8} accepted by general Node/V8)")
    print(f"  Cross-profile gates:      scalar_decoder_rej={scalar_rejected_simd}/{len(simd_probe_indices)} | wasmtime_-W_simd=n_rej={wasmtime_nosimd_rejected_simd}/{len(simd_probe_indices)}")
    print(f"  Timings (s):              axiom={axiom_s:.2f}s lean={lean_pos_s:.2f}s node={node_pos_s:.2f}s wasmtime={wt_pos_s:.2f}s w3c={w3c_pos_s:.2f}s neg={neg_s:.2f}s total={total_s:.2f}s")
    print(f"  Discrepancies:            {len(discrepancies)}")
    print("=" * 76)

    if discrepancies:
        print("DISCREPANCIES DETECTED:", file=sys.stderr)
        print(json.dumps(discrepancies[:5], indent=2), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
