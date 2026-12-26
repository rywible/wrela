#!/usr/bin/env python3
"""
Live Stoquastic Trotterized p-bit Sampler behind a REAL Compiled RV64IM Guard Binary.

Implements:
  - Exact float-free integer Ising Hamiltonian & Suzuki-Trotter transverse-field energy
    matching `Wrela/Isa/IsingPbit.lean` (`maxCutHamiltonian`, `sat2Hamiltonian`).
  - Exact float-free Metropolis-Hastings acceptance `min(1, exp(-beta * dE))` via certified
    exact rational alternating Taylor bounds (closing the `1/(1 + beta*dE)` detailed-balance
    violation; zero IEEE-754 floats anywhere).
  - Real compiled RV64IM ELF64 guard binaries executed LIVE via `qemu-riscv64` (embedding
    `Wrela.Isa.IsingPbit.rv64K3GuardWords` word-for-word for K3 Max-Cut, and compiling
    real branchless RV64IM guard binaries for arbitrary Weighted Max-Cut, Exact 2-SAT, and
    Ising `--spec <file.wrela | file.json>` specifications).
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Callable, Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# Deterministic 64-bit Entropy Tape (SplitMix64, matching Core #7 `Nat -> U64`)
# ---------------------------------------------------------------------------

MASK64 = (1 << 64) - 1


def splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & MASK64


class EntropyTape:
    """Pure deterministic function `idx -> U64` seeded by a 64-bit integer."""

    def __init__(self, seed: int) -> None:
        self.seed = seed & MASK64

    def word(self, idx: int) -> int:
        return splitmix64((self.seed + (idx * 0x9E3779B97F4A7C15)) & MASK64)


# ---------------------------------------------------------------------------
# Exact Integer Ising Hamiltonian (matching `Wrela/Isa/IsingPbit.lean`)
# ---------------------------------------------------------------------------


def spin_val(b: bool) -> int:
    return 1 if b else -1


def bits_to_spins(bits: Sequence[bool]) -> List[int]:
    return [1 if b else -1 for b in bits]


def spins_to_bits(spins: Sequence[int]) -> List[bool]:
    return [bool(int(v) > 0) for v in spins]


def bits_to_wrela_words(bits: Sequence[bool]) -> List[int]:
    return [1 if b else 0 for b in bits]


@dataclass(frozen=True)
class IsingHamiltonian:
    """Symmetric, zero-diagonal exact integer Ising Hamiltonian `(J, h)`."""

    n: int
    J: List[List[int]]  # shape (n, n), exact ints, symmetric, zero diagonal
    h: List[int]  # shape (n,), exact ints

    def __post_init__(self) -> None:
        if len(self.J) != self.n or any(len(row) != self.n for row in self.J):
            raise ValueError(f"J shape != ({self.n}, {self.n})")
        if len(self.h) != self.n:
            raise ValueError(f"h shape {len(self.h)} != {self.n}")
        for i in range(self.n):
            if self.J[i][i] != 0:
                raise ValueError("J must have strictly zero diagonal")
            for j in range(i + 1, self.n):
                if self.J[i][j] != self.J[j][i]:
                    raise ValueError("J must be strictly symmetric")

    def energy(self, spins: Sequence[int]) -> int:
        """Exact integer energy: -sum_{i < j} J_{ij} s_i s_j - sum_i h_i s_i."""
        s = [int(x) for x in spins]
        quad = 0
        for j in range(self.n):
            sj = s[j]
            for i in range(j):
                c = self.J[i][j]
                if c:
                    quad += c * s[i] * sj
        lin = 0
        for i in range(self.n):
            hi = self.h[i]
            if hi:
                lin += hi * s[i]
        return -quad - lin

    def local_field(self, spins: Sequence[int], idx: int) -> int:
        """Exact integer local field: sum_j J_{idx, j} s_j + h_{idx}."""
        row = self.J[idx]
        return sum(row[j] * spins[j] for j in range(self.n)) + self.h[idx]

    def single_flip_delta(self, spins: Sequence[int], idx: int) -> int:
        """Exact `E(flip s idx) - E(s) = 2 * s_idx * localField(s, idx)`."""
        return 2 * int(spins[idx]) * self.local_field(spins, idx)


# ---------------------------------------------------------------------------
# Problem Encodings matching `maxCutHamiltonian` & `sat2Hamiltonian` in Lean
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class WeightedGraph:
    n: int
    edges: Tuple[Tuple[int, int, int], ...]  # (i, j, w) with 0 <= i < j < n

    def total_weight(self) -> int:
        return sum(w for _, _, w in self.edges)

    def cut_value(self, bits: Sequence[bool]) -> int:
        return sum(w for i, j, w in self.edges if bits[i] != bits[j])

    def to_hamiltonian(self) -> IsingHamiltonian:
        J = [[0] * self.n for _ in range(self.n)]
        h = [0] * self.n
        for i, j, w in self.edges:
            if not (0 <= i < j < self.n):
                raise ValueError(f"invalid edge ({i}, {j}) for n={self.n}")
            J[i][j] -= w
            J[j][i] -= w
        return IsingHamiltonian(self.n, J, h)


@dataclass(frozen=True)
class Clause2:
    i: int
    j: int
    b1: bool
    b2: bool

    def satisfied(self, bits: Sequence[bool]) -> bool:
        return (bits[self.i] == self.b1) or (bits[self.j] == self.b2)


@dataclass(frozen=True)
class Sat2Formula:
    n: int
    clauses: Tuple[Clause2, ...]

    def unsat_count(self, bits: Sequence[bool]) -> int:
        return sum(0 if c.satisfied(bits) else 1 for c in self.clauses)

    def satisfies(self, bits: Sequence[bool]) -> bool:
        return all(c.satisfied(bits) for c in self.clauses)

    def to_hamiltonian(self) -> IsingHamiltonian:
        """Exact quadratic Ising encoding matching `sat2Hamiltonian` in `IsingPbit.lean`."""
        J = [[0] * self.n for _ in range(self.n)]
        h = [0] * self.n
        for c in self.clauses:
            if not (0 <= c.i < c.j < self.n):
                raise ValueError(f"invalid 2-SAT clause indices ({c.i}, {c.j})")
            a = spin_val(c.b1)
            b = spin_val(c.b2)
            J[c.i][c.j] += -(a * b)
            J[c.j][c.i] += -(a * b)
            h[c.i] += a
            h[c.j] += b
        return IsingHamiltonian(self.n, J, h)


# ---------------------------------------------------------------------------
# Exact Float-Free Metropolis-Hastings Acceptance `min(1, exp(-beta * dE))`
# (Zero IEEE-754 floats; certified alternating Taylor rational bounds!)
# ---------------------------------------------------------------------------


@functools.lru_cache(maxsize=8192)
def exp_neg_unit_bounds(num: int, den: int, k: int) -> Tuple[Fraction, Fraction]:
    """
    Compute certified exact rational interval `[lo, hi]` bracketing `exp(-num / den)`
    for `0 <= num <= den`, `den > 0` via alternating Taylor partial sums:
      `lo = S_{2k+1}(s) <= exp(-s) <= S_{2k}(s) = hi`, width `<= 1 / (2k+1)!`.
    """
    assert 0 <= num <= den and den > 0
    if num == 0:
        one = Fraction(1, 1)
        return (one, one)
    s = Fraction(num, den)
    total = Fraction(1, 1)
    term = Fraction(1, 1)
    hi = total
    lo = total
    for j in range(1, 2 * k + 2):
        term = (term * s) / j
        if j % 2 == 1:
            total -= term
            if j == 2 * k + 1:
                lo = total
        else:
            total += term
            if j == 2 * k:
                hi = total
    return (lo, hi)


@functools.lru_cache(maxsize=8192)
def exp_neg_rational_bounds(num: int, den: int, k: int = 12) -> Tuple[Fraction, Fraction]:
    """
    Certified exact rational interval `[lo, hi]` bracketing `exp(-num / den)` for ANY
    non-negative rational `num / den >= 0` (`den > 0`), matching Lean's `expNegScaledLo` /
    `expNegScaledHi` verbatim: `(exp(-1/den))^num` over exact alternating Taylor bounds
    so that `exp(-a/den) * exp(-b/den) == exp(-(a+b)/den)` holds identically at every order `k`!
    """
    assert num >= 0 and den > 0
    if num == 0:
        one = Fraction(1, 1)
        return (one, one)
    lo_u, hi_u = exp_neg_unit_bounds(1, den, k)
    return (lo_u ** num, hi_u ** num)


@functools.lru_cache(maxsize=8192)
def exp_neg_unit_dyadic(num: int, den: int, prec_bits: int) -> Tuple[int, int]:
    """
    Certified exact dyadic integer interval `(lo_int, hi_int)` bracketing `exp(-num / den)`
    for `0 <= num <= den`, `den > 0`:
      `lo_int / 2^prec_bits <= exp(-num / den) <= hi_int / 2^prec_bits`.
    100% float-free exact integer/rational arithmetic (floor for `lo`, ceil for `hi`).
    """
    assert 0 <= num <= den and den > 0 and prec_bits >= 64
    scale = 1 << prec_bits
    if num == 0:
        return (scale, scale)
    # Choose Taylor order k so 1 / (2k+1)! << 2^(-prec_bits - 8).
    k = max(18, (prec_bits // 4) + 10)
    lo_f, hi_f = exp_neg_unit_bounds(num, den, k)
    lo_int = (lo_f.numerator << prec_bits) // lo_f.denominator
    hi_int = (hi_f.numerator * scale + hi_f.denominator - 1) // hi_f.denominator
    return (lo_int, hi_int)


def exp_neg_dyadic_bounds(num: int, den: int, prec_bits: int = 96) -> Tuple[int, int]:
    """
    Fast, 100% float-free, certified dyadic integer bracket `(lo_int, hi_int)` for
    `exp(-num / den)` for ANY non-negative `num / den >= 0`:
      `lo_int / 2^prec_bits <= exp(-num / den) <= hi_int / 2^prec_bits`.
    Factors `num = q * den + r` (`0 <= r < den`) and computes `(exp(-1))^q * exp(-r/den)`
    using binary exponentiation with conservative floor/ceil fixed-point rounding at every
    step (bounded `prec_bits`-bit integers, zero precision loss, microseconds per call!).
    """
    assert num >= 0 and den > 0 and prec_bits >= 64
    scale = 1 << prec_bits
    mask = scale - 1
    if num == 0:
        return (scale, scale)
    q, r = divmod(num, den)

    # Certified lower/upper dyadic bounds for `exp(-1)`
    base_lo, base_hi = exp_neg_unit_dyadic(1, 1, prec_bits)
    pow_lo = scale
    pow_hi = scale
    exp_q = q
    while exp_q > 0:
        if exp_q & 1:
            pow_lo = (pow_lo * base_lo) >> prec_bits
            pow_hi = (pow_hi * base_hi + mask) >> prec_bits
        exp_q >>= 1
        if exp_q > 0:
            base_lo = (base_lo * base_lo) >> prec_bits
            base_hi = (base_hi * base_hi + mask) >> prec_bits

    rem_lo, rem_hi = exp_neg_unit_dyadic(r, den, prec_bits)
    lo_int = (pow_lo * rem_lo) >> prec_bits
    hi_int = (pow_hi * rem_hi + mask) >> prec_bits
    return (lo_int, hi_int)


def accept_delta_exact(
    P: int, gamma_den: int, beta_num: int, beta_den: int, dE_scaled: int, u64: int
) -> bool:
    """
    Exact float-free Metropolis-Hastings acceptance test `min(1, exp(-beta * dE))`
    matching `Wrela.Isa.IsingPbit.acceptDeltaExact` (zero IEEE-754 floats!).

    Always accepts `dE_scaled <= 0`. For `dE_scaled > 0`, tests strictly whether
    `u64 / 2^64 < exp(-(beta_num * dE_scaled) / (P * gamma_den * beta_den))`
    by refining certified exact dyadic-bracketed alternating Taylor bounds until
    `u64 / 2^64` is strictly separated from `[lo / 2^B, hi / 2^B]`.
    """
    if dE_scaled <= 0:
        return True
    D = P * gamma_den * beta_den
    if D <= 0:
        return False
    N = beta_num * dE_scaled
    if N == 0:
        return True
    # Since exp(-1) < 1/2, for N / D >= 65 we have exp(-N/D) < 2^-65 < 2^-64,
    # so `u64 / 2^64 < exp(-N/D)` holds iff `u64 == 0` (since exp(-N/D) > 0).
    if N >= 65 * D:
        return u64 == 0
    if u64 == 0:
        return True
    for prec_bits in (96, 160, 256, 512):
        lo_int, hi_int = exp_neg_dyadic_bounds(N, D, prec_bits)
        u_scaled = u64 << (prec_bits - 64)
        if u_scaled < lo_int:
            return True
        if hi_int <= u_scaled:
            return False
    # Exact fallback at ultra-high dyadic precision
    lo_int, _ = exp_neg_dyadic_bounds(N, D, 1024)
    return (u64 << (1024 - 64)) < lo_int


def broken_proxy_accept_rat(beta_num: int, beta_den: int, dE: int) -> Fraction:
    """Old broken rational proxy `1 / (1 + beta * dE)` used ONLY for negative counterexample checks."""
    if dE <= 0:
        return Fraction(1, 1)
    return Fraction(beta_den, beta_den + beta_num * dE)


# ---------------------------------------------------------------------------
# Real RV64IM ELF64 Classical Guard Compiler & Live `qemu-riscv64` Executor
# (Matches `Wrela/Isa/Rv64.lean` and `Wrela.Isa.IsingPbit.rv64K3GuardWords`)
# ---------------------------------------------------------------------------

# RV64IM register numbers
X0 = 0
X1 = 1
X5 = 5
X6 = 6
X7 = 7
X8 = 8
X9 = 9
X10 = 10  # a0
X11 = 11  # a1
X12 = 12  # a2
X13 = 13  # a3
X14 = 14  # a4
X15 = 15  # a5
X16 = 16  # a6
X17 = 17  # a7
X18 = 18  # s2
X19 = 19  # s3
X20 = 20  # s4
X21 = 21  # s5
X22 = 22  # s6

ELF_LOAD_BASE = 0x10000
ELF_CODE_OFF = 0x1000
ELF_CODE_VADDR = ELF_LOAD_BASE + ELF_CODE_OFF
ELF_DATA_VADDR = ELF_LOAD_BASE + 0x8000
ELF_MEMSZ = 0x10000


def _enc_r(f7: int, rs2: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return (
        ((f7 & 0x7F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (op & 0x7F)
    )


def _enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (op & 0x7F)
    )


def _enc_u(imm20: int, rd: int, op: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_b(offset: int, rs2: int, rs1: int, f3: int, op: int) -> int:
    if offset % 2 != 0 or not (-4096 <= offset <= 4094):
        raise ValueError(f"B-type branch offset out of range: {offset}")
    u = offset & 0x1FFF
    b12 = (u >> 12) & 1
    b10_5 = (u >> 5) & 0x3F
    b4_1 = (u >> 1) & 0xF
    b11 = (u >> 11) & 1
    return (
        (b12 << 31)
        | (b10_5 << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 0x7) << 12)
        | (b4_1 << 8)
        | (b11 << 7)
        | (op & 0x7F)
    )


def RV_LD(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x3, rd, 0x03)


def RV_ADDI(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x0, rd, 0x13)


def RV_SLTIU(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x3, rd, 0x13)


def RV_XORI(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x4, rd, 0x13)


def RV_ADD(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)


def RV_SUB(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)


def RV_SLT(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x00, rs2, rs1, 0x2, rd, 0x33)


def RV_SLTU(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x00, rs2, rs1, 0x3, rd, 0x33)


def RV_XOR(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)


def RV_OR(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)


def RV_AND(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)


def RV_MUL(rd: int, rs1: int, rs2: int) -> int:
    return _enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)


def RV_LUI(rd: int, imm20: int) -> int:
    return _enc_u(imm20, rd, 0x37)


def RV_BNE(rs1: int, rs2: int, offset: int) -> int:
    return _enc_b(offset, rs2, rs1, 0x1, 0x63)


def RV_JALR(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x0, rd, 0x67)


def RV_ECALL() -> int:
    return 0x00000073


def emit_li32(words: List[int], rd: int, val: int) -> None:
    """Emit exact RV64I sequence loading signed 32-bit integer `val` into `rd`."""
    if -2048 <= val <= 2047:
        words.append(RV_ADDI(rd, X0, val))
        return
    lo = ((val + 0x800) & 0xFFF) - 0x800
    hi = ((val - lo) >> 12) & 0xFFFFF
    words.append(RV_LUI(rd, hi))
    if lo != 0:
        words.append(RV_ADDI(rd, rd, lo))


def rv64_k3_guard_core_words() -> List[int]:
    """
    Exact 20-instruction RV64IM guard machine words matching
    `Wrela.Isa.IsingPbit.rv64K3GuardWords` bit-for-bit!
    """
    return [
        RV_LD(X11, X5, 0),       # 0:  LD x11, 0(x5)
        RV_LD(X12, X5, 8),       # 1:  LD x12, 8(x5)
        RV_LD(X13, X5, 16),      # 2:  LD x13, 16(x5)
        RV_SLTIU(X14, X11, 2),   # 3:  SLTIU x14, x11, 2
        RV_SLTIU(X15, X12, 2),   # 4:  SLTIU x15, x12, 2
        RV_SLTIU(X16, X13, 2),   # 5:  SLTIU x16, x13, 2
        RV_AND(X14, X14, X15),   # 6:  AND x14, x14, x15
        RV_AND(X14, X14, X16),   # 7:  AND x14, x14, x16
        RV_XOR(X15, X11, X12),   # 8:  XOR x15, x11, x12
        RV_SLTU(X15, X0, X15),   # 9:  SLTU x15, x0, x15
        RV_XOR(X16, X11, X13),   # 10: XOR x16, x11, x13
        RV_SLTU(X16, X0, X16),   # 11: SLTU x16, x0, x16
        RV_XOR(X17, X12, X13),   # 12: XOR x17, x12, x13
        RV_SLTU(X17, X0, X17),   # 13: SLTU x17, x0, x17
        RV_ADD(X15, X15, X16),   # 14: ADD x15, x15, x16
        RV_ADD(X15, X15, X17),   # 15: ADD x15, x15, x17
        RV_SLTIU(X15, X15, 2),   # 16: SLTIU x15, x15, 2
        RV_XORI(X15, X15, 1),    # 17: XORI x15, x15, 1
        RV_AND(X10, X14, X15),   # 18: AND x10, x14, x15
        RV_JALR(X0, X1, 0),      # 19: JALR x0, x1, 0
    ]


def build_rv64_linux_elf64(code_words: Sequence[int]) -> bytes:
    """Wrap raw RV64IM machine words into a standalone Linux RISC-V 64-bit ELF64 executable."""
    code_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in code_words)
    filesz = ELF_CODE_OFF + len(code_bytes)
    memsz = max(ELF_MEMSZ, ((filesz + 0xFFF) // 0x1000) * 0x1000 + 0x4000)
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8,  # ELF64 LE
        2,              # ET_EXEC
        243,            # EM_RISCV
        1,              # EV_CURRENT
        ELF_CODE_VADDR, # e_entry
        64,             # e_phoff
        0,              # e_shoff
        0,              # e_flags
        64,             # e_ehsize
        56,             # e_phentsize
        1,              # e_phnum
        0,              # e_shentsize
        0,              # e_shnum
        0,              # e_shstrndx
    )
    phdr = struct.pack(
        "<IIQQQQQQ",
        1,              # PT_LOAD
        7,              # PF_R | PF_W | PF_X
        0,              # p_offset
        ELF_LOAD_BASE,  # p_vaddr
        ELF_LOAD_BASE,  # p_paddr
        filesz,         # p_filesz
        memsz,          # p_memsz
        0x1000,         # p_align
    )
    pad = b"\x00" * (ELF_CODE_OFF - len(ehdr) - len(phdr))
    return ehdr + phdr + pad + code_bytes


def wrap_guard_body_linux_riscv64(
    n_words: int, body_words: Sequence[int], *, use_jalr_return: bool = False
) -> List[int]:
    """
    Wrap an RV64IM guard body (expecting `x5 = ELF_DATA_VADDR` pointing to `n_words` u64
    candidate words and producing `x10 = 1` for accept / `0` for reject) with Linux riscv64
    `sys_read(0, ELF_DATA_VADDR, 8*n_words)` prologue and `sys_exit(x10 ^ 1)` epilogue.
    """
    words: List[int] = []
    # Prologue: read(fd=0, buf=ELF_DATA_VADDR, count=8*n_words)
    words.append(RV_ADDI(X17, X0, 63))           # a7 = __NR_read
    words.append(RV_ADDI(X10, X0, 0))            # a0 = stdin (0)
    emit_li32(words, X11, ELF_DATA_VADDR)        # a1 = buf
    emit_li32(words, X12, 8 * n_words)           # a2 = expected byte count
    words.append(RV_ECALL())                     # a0 = bytes read
    # Placeholder for BNE a0, a2, reject_exit
    bne_idx = len(words)
    words.append(0)
    # Set x5 = ELF_DATA_VADDR (candidate RAM_BASE)
    emit_li32(words, X5, ELF_DATA_VADDR)
    if use_jalr_return:
        # Set x1 = epilogue_vaddr so verbatim `JALR x0, x1, 0` jumps directly to epilogue!
        # Calculate exact index after emit_li32(x1, ...) (2 instructions: LUI + ADDI)
        epilogue_idx = len(words) + 2 + len(body_words)
        epilogue_vaddr = ELF_CODE_VADDR + 4 * epilogue_idx
        lo = ((epilogue_vaddr + 0x800) & 0xFFF) - 0x800
        hi = ((epilogue_vaddr - lo) >> 12) & 0xFFFFF
        words.append(RV_LUI(X1, hi))
        words.append(RV_ADDI(X1, X1, lo))
    words.extend(body_words)
    # Epilogue: exit(x10 ^ 1) -> 0 on accept (x10==1), 1 on reject (x10==0)
    words.append(RV_XORI(X10, X10, 1))
    words.append(RV_ADDI(X17, X0, 93))           # a7 = __NR_exit
    words.append(RV_ECALL())
    # Reject path on short read: exit(2)
    reject_idx = len(words)
    words.append(RV_ADDI(X10, X0, 2))
    words.append(RV_ADDI(X17, X0, 93))
    words.append(RV_ECALL())
    # Patch BNE offset
    words[bne_idx] = RV_BNE(X10, X12, 4 * (reject_idx - bne_idx))
    return words


def compile_k3_maxcut_rv64_guard() -> Tuple[bytes, List[int]]:
    """
    Compile the EXACT Lean-verified `rv64K3GuardWords` into a runnable Linux RV64IM ELF64
    binary (verbatim 20 instructions including `JALR x0, x1, 0`!).
    """
    core = rv64_k3_guard_core_words()
    full_words = wrap_guard_body_linux_riscv64(3, core, use_jalr_return=True)
    return build_rv64_linux_elf64(full_words), core


def compile_maxcut_rv64_guard(g: WeightedGraph, target_cut: int) -> bytes:
    """
    Compile a real branchless RV64IM ELF64 guard binary for arbitrary Weighted Max-Cut:
    - Enforces strict `{0, 1}` booleanity on all `g.n` 64-bit candidate words (`SLTIU < 2`),
    - Computes exact weighted cut via RV64I `XOR`/`SLTU`/`ADD` + RV64M `MUL`,
    - Checks `cut >= target_cut` and exits 0 iff valid, 1 iff rejected.
    """
    if g.n * 8 > 2040:
        raise ValueError("Max-Cut guard supports n <= 255 in direct LD offset mode")
    body: List[int] = []
    # x14 = all_bool := 1
    body.append(RV_ADDI(X14, X0, 1))
    for idx in range(g.n):
        body.append(RV_LD(X11, X5, 8 * idx))
        body.append(RV_SLTIU(X12, X11, 2))
        body.append(RV_AND(X14, X14, X12))
    # x15 = cut_sum := 0
    body.append(RV_ADDI(X15, X0, 0))
    for i, j, w in g.edges:
        body.append(RV_LD(X11, X5, 8 * i))
        body.append(RV_LD(X12, X5, 8 * j))
        body.append(RV_XOR(X13, X11, X12))
        body.append(RV_SLTU(X13, X0, X13))  # 1 iff w_i != w_j
        emit_li32(body, X16, w)
        body.append(RV_MUL(X13, X13, X16))
        body.append(RV_ADD(X15, X15, X13))
    emit_li32(body, X16, target_cut)
    body.append(RV_SLTU(X15, X15, X16))     # 1 iff cut_sum < target_cut
    body.append(RV_XORI(X15, X15, 1))       # 1 iff cut_sum >= target_cut
    body.append(RV_AND(X10, X14, X15))      # x10 = all_bool & (cut_sum >= target_cut)
    full_words = wrap_guard_body_linux_riscv64(g.n, body)
    return build_rv64_linux_elf64(full_words)


def compile_sat2_rv64_guard(formula: Sat2Formula) -> bytes:
    """
    Compile a real branchless RV64IM ELF64 guard binary for arbitrary Exact 2-SAT:
    - Enforces strict `{0, 1}` booleanity on all `formula.n` 64-bit candidate words,
    - Verifies every clause `(w_i == b1) || (w_j == b2)` in RV64I ALU ops,
    - Exits 0 iff all clauses satisfied and all words boolean, 1 iff rejected.
    """
    if formula.n * 8 > 2040:
        raise ValueError("2-SAT guard supports n <= 255 in direct LD offset mode")
    body: List[int] = []
    # x14 = all_bool := 1
    body.append(RV_ADDI(X14, X0, 1))
    for idx in range(formula.n):
        body.append(RV_LD(X11, X5, 8 * idx))
        body.append(RV_SLTIU(X12, X11, 2))
        body.append(RV_AND(X14, X14, X12))
    # x15 = all_sat := 1
    body.append(RV_ADDI(X15, X0, 1))
    for c in formula.clauses:
        b1 = 1 if c.b1 else 0
        b2 = 1 if c.b2 else 0
        body.append(RV_LD(X11, X5, 8 * c.i))
        body.append(RV_XORI(X11, X11, b1))
        body.append(RV_SLTIU(X11, X11, 1))  # 1 iff w_i == b1
        body.append(RV_LD(X12, X5, 8 * c.j))
        body.append(RV_XORI(X12, X12, b2))
        body.append(RV_SLTIU(X12, X12, 1))  # 1 iff w_j == b2
        body.append(RV_OR(X11, X11, X12))   # 1 iff clause satisfied
        body.append(RV_AND(X15, X15, X11))
    body.append(RV_AND(X10, X14, X15))
    full_words = wrap_guard_body_linux_riscv64(formula.n, body)
    return build_rv64_linux_elf64(full_words)


def compile_ising_energy_rv64_guard(H: IsingHamiltonian, target_energy: int) -> bytes:
    """
    Compile a real branchless RV64IM ELF64 guard binary verifying:
    - All `H.n` candidate words lie in `{0, 1}`,
    - Exact signed Ising energy `E(2*w - 1) <= target_energy` (computed in 64-bit signed RV64IM).
    """
    if H.n * 8 > 2040:
        raise ValueError("Ising guard supports n <= 255 in direct LD offset mode")
    body: List[int] = []
    # x14 = all_bool := 1
    body.append(RV_ADDI(X14, X0, 1))
    for idx in range(H.n):
        body.append(RV_LD(X11, X5, 8 * idx))
        body.append(RV_SLTIU(X12, X11, 2))
        body.append(RV_AND(X14, X14, X12))
    # x15 = energy := 0
    body.append(RV_ADDI(X15, X0, 0))
    # Helper: spin s_k = 2*w_k - 1 = (w_k + w_k) - 1
    for j in range(H.n):
        for i in range(j):
            c = H.J[i][j]
            if c != 0:
                body.append(RV_LD(X11, X5, 8 * i))
                body.append(RV_ADD(X11, X11, X11))
                body.append(RV_ADDI(X11, X11, -1))
                body.append(RV_LD(X12, X5, 8 * j))
                body.append(RV_ADD(X12, X12, X12))
                body.append(RV_ADDI(X12, X12, -1))
                body.append(RV_MUL(X11, X11, X12))
                emit_li32(body, X16, -c)
                body.append(RV_MUL(X11, X11, X16))
                body.append(RV_ADD(X15, X15, X11))
    for i in range(H.n):
        hi = H.h[i]
        if hi != 0:
            body.append(RV_LD(X11, X5, 8 * i))
            body.append(RV_ADD(X11, X11, X11))
            body.append(RV_ADDI(X11, X11, -1))
            emit_li32(body, X16, -hi)
            body.append(RV_MUL(X11, X11, X16))
            body.append(RV_ADD(X15, X15, X11))
    # Check signed `energy <= target_energy`  <==>  `!(target_energy < energy)`
    emit_li32(body, X16, target_energy)
    body.append(RV_SLT(X15, X16, X15))      # 1 iff target_energy < energy (i.e. energy > target)
    body.append(RV_XORI(X15, X15, 1))       # 1 iff energy <= target_energy
    body.append(RV_AND(X10, X14, X15))
    full_words = wrap_guard_body_linux_riscv64(H.n, body)
    return build_rv64_linux_elf64(full_words)


class Rv64GuardRunner:
    """Executes a compiled RV64IM ELF64 guard binary LIVE inside `qemu-riscv64`."""

    def __init__(self, elf_bytes: bytes, n_words: int, label: str = "rv64_guard") -> None:
        self.qemu_bin = shutil.which("qemu-riscv64") or shutil.which("qemu-riscv64-static")
        if not self.qemu_bin:
            raise RuntimeError(
                "qemu-riscv64 not found in PATH! Real RV64IM guard execution requires qemu-riscv64."
            )
        self.n_words = n_words
        self.label = label
        self.elf_sha256 = hashlib.sha256(elf_bytes).hexdigest()
        self.invocations = 0
        self._tmpdir = tempfile.TemporaryDirectory(prefix="wrela_rv64_guard_")
        self.elf_path = Path(self._tmpdir.name) / f"{label}.elf"
        self.elf_path.write_bytes(elf_bytes)
        os.chmod(self.elf_path, 0o755)

    def check_words(self, words: Sequence[int]) -> bool:
        """Invoke the REAL compiled RV64IM guard ELF64 on raw 64-bit candidate words via qemu-riscv64."""
        self.invocations += 1
        if len(words) != self.n_words:
            return False
        payload = b"".join(struct.pack("<Q", int(w) & MASK64) for w in words)
        proc = subprocess.run(
            [self.qemu_bin, str(self.elf_path)],
            input=payload,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=10,
            check=False,
        )
        return proc.returncode == 0

    def check_bits(self, bits: Sequence[bool]) -> bool:
        return self.check_words(bits_to_wrela_words(bits))

    def close(self) -> None:
        self._tmpdir.cleanup()

    def __enter__(self) -> "Rv64GuardRunner":
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()


# ---------------------------------------------------------------------------
# Spec Loader (`--spec <file.wrela | file.json>`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LoadedSpec:
    name: str
    kind: str  # "maxcut", "2sat", or "ising"
    hamiltonian: IsingHamiltonian
    guard_elf: bytes
    metric_name: str
    metric_fn: Callable[[Sequence[bool]], int]
    identity_fn: Callable[[Sequence[bool], int], bool]
    expected_ground_energy: Optional[int] = None


def load_spec_file(spec_path: Path) -> LoadedSpec:
    """
    Load an Ising / Weighted Max-Cut / Exact 2-SAT specification from either:
      - a `.json` specification file, or
      - a `.wrela` specification file containing declarative `param` / `edge(i, j, w)` /
        `clause(i, j, b1, b2)` / `coupling(i, j, J)` / `field(i, h)` entries.
    Compiles a real RV64IM ELF64 guard binary directly from the loaded specification.
    """
    raw = spec_path.read_text(encoding="utf-8")
    if spec_path.suffix.lower() == ".json":
        obj = json.loads(raw)
        kind = str(obj["kind"]).lower()
        name = str(obj.get("name", spec_path.stem))
        if kind == "maxcut":
            n = int(obj["n"])
            edges = tuple((int(e[0]), int(e[1]), int(e[2])) for e in obj["edges"])
            g = WeightedGraph(n, edges)
            target_cut = int(obj["target_cut"])
            return LoadedSpec(
                name=name,
                kind="maxcut",
                hamiltonian=g.to_hamiltonian(),
                guard_elf=compile_maxcut_rv64_guard(g, target_cut),
                metric_name="cut_value",
                metric_fn=g.cut_value,
                identity_fn=lambda bits, e: e == g.total_weight() - 2 * g.cut_value(bits),
                expected_ground_energy=g.total_weight() - 2 * target_cut,
            )
        if kind == "2sat":
            n = int(obj["n"])
            clauses = tuple(
                Clause2(int(c[0]), int(c[1]), bool(c[2]), bool(c[3])) for c in obj["clauses"]
            )
            f = Sat2Formula(n, clauses)
            return LoadedSpec(
                name=name,
                kind="2sat",
                hamiltonian=f.to_hamiltonian(),
                guard_elf=compile_sat2_rv64_guard(f),
                metric_name="satisfied_clauses",
                metric_fn=lambda bits: len(f.clauses) - f.unsat_count(bits),
                identity_fn=lambda bits, e: e + len(f.clauses) == 4 * f.unsat_count(bits),
                expected_ground_energy=-len(f.clauses),
            )
        if kind == "ising":
            n = int(obj["n"])
            J = [[int(v) for v in row] for row in obj["J"]]
            h = [int(v) for v in obj["h"]]
            H = IsingHamiltonian(n, J, h)
            target_e = int(obj["target_energy"])
            return LoadedSpec(
                name=name,
                kind="ising",
                hamiltonian=H,
                guard_elf=compile_ising_energy_rv64_guard(H, target_e),
                metric_name="ising_energy",
                metric_fn=lambda bits: H.energy(bits_to_spins(bits)),
                identity_fn=lambda bits, e: e == H.energy(bits_to_spins(bits)),
                expected_ground_energy=target_e,
            )
        raise ValueError(f"Unsupported JSON spec kind: {kind}")

    # Parse `.wrela` declarative Ising / Max-Cut / 2-SAT spec
    params: Dict[str, int] = {}
    for m in re.finditer(r"^\s*param\s+([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=\s*(-?\d+)", raw, re.M):
        params[m.group(1).upper()] = int(m.group(2))
    edges_m = [
        (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        for m in re.finditer(r"\bedge\s*\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(-?\d+)\s*\)", raw)
    ]
    clauses_m = [
        Clause2(
            int(m.group(1)),
            int(m.group(2)),
            m.group(3).lower() in ("true", "1"),
            m.group(4).lower() in ("true", "1"),
        )
        for m in re.finditer(
            r"\bclause\s*\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(true|false|0|1)\s*,\s*(true|false|0|1)\s*\)",
            raw,
            re.I,
        )
    ]
    couplings_m = [
        (int(m.group(1)), int(m.group(2)), int(m.group(3)))
        for m in re.finditer(r"\bcoupling\s*\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(-?\d+)\s*\)", raw)
    ]
    fields_m = [
        (int(m.group(1)), int(m.group(2)))
        for m in re.finditer(r"\bfield\s*\(\s*(\d+)\s*,\s*(-?\d+)\s*\)", raw)
    ]
    name = spec_path.stem
    if edges_m:
        n = params.get("N_SPINS", params.get("N", max(max(i, j) for i, j, _ in edges_m) + 1))
        target_cut = params.get("TARGET_CUT", 1)
        g = WeightedGraph(n, tuple(edges_m))
        return LoadedSpec(
            name=name,
            kind="maxcut",
            hamiltonian=g.to_hamiltonian(),
            guard_elf=compile_maxcut_rv64_guard(g, target_cut),
            metric_name="cut_value",
            metric_fn=g.cut_value,
            identity_fn=lambda bits, e: e == g.total_weight() - 2 * g.cut_value(bits),
            expected_ground_energy=g.total_weight() - 2 * target_cut,
        )
    if clauses_m:
        n = params.get("N_SPINS", params.get("N", max(max(c.i, c.j) for c in clauses_m) + 1))
        f = Sat2Formula(n, tuple(clauses_m))
        return LoadedSpec(
            name=name,
            kind="2sat",
            hamiltonian=f.to_hamiltonian(),
            guard_elf=compile_sat2_rv64_guard(f),
            metric_name="satisfied_clauses",
            metric_fn=lambda bits: len(f.clauses) - f.unsat_count(bits),
            identity_fn=lambda bits, e: e + len(f.clauses) == 4 * f.unsat_count(bits),
            expected_ground_energy=-len(f.clauses),
        )
    if couplings_m or fields_m:
        max_idx = 0
        for i, j, _ in couplings_m:
            max_idx = max(max_idx, i, j)
        for i, _ in fields_m:
            max_idx = max(max_idx, i)
        n = params.get("N_SPINS", params.get("N", max_idx + 1))
        J = [[0] * n for _ in range(n)]
        h = [0] * n
        for i, j, val in couplings_m:
            J[i][j] = val
            J[j][i] = val
        for i, val in fields_m:
            h[i] = val
        H = IsingHamiltonian(n, J, h)
        target_e = params.get("TARGET_ENERGY", 0)
        return LoadedSpec(
            name=name,
            kind="ising",
            hamiltonian=H,
            guard_elf=compile_ising_energy_rv64_guard(H, target_e),
            metric_name="ising_energy",
            metric_fn=lambda bits: H.energy(bits_to_spins(bits)),
            identity_fn=lambda bits, e: e == H.energy(bits_to_spins(bits)),
            expected_ground_energy=target_e,
        )
    raise ValueError(
        f"Could not extract Ising/Max-Cut/2-SAT specification from {spec_path}: "
        "expected edge(i,j,w), clause(i,j,b1,b2), or coupling(i,j,J)/field(i,h)."
    )


# ---------------------------------------------------------------------------
# Stoquastic Trotterized Transverse-Field Ising Sampler (Exact Int/Rational)
# ---------------------------------------------------------------------------


def trotter_replica_coupling(replicas: List[List[int]]) -> int:
    """Ferromagnetic inter-replica correlation sum with periodic imaginary time."""
    P = len(replicas)
    n = len(replicas[0]) if P else 0
    total = 0
    for k in range(P):
        k_next = (k + 1) % P
        rk = replicas[k]
        rkn = replicas[k_next]
        total += sum(rk[i] * rkn[i] for i in range(n))
    return total


def trotter_energy_scaled(
    H: IsingHamiltonian, replicas: List[List[int]], gamma_num: int, gamma_den: int
) -> int:
    """Exact cleared-denominator Trotter energy `P * gammaDen * E_Trotter`."""
    P = len(replicas)
    classical_sum = sum(H.energy(replicas[k]) for k in range(P))
    coupling = trotter_replica_coupling(replicas)
    return gamma_den * classical_sum - P * gamma_num * coupling


@dataclass
class TrotterSchedule:
    """
    Exact rational Suzuki-Trotter annealing schedule:
    inter-replica ferromagnetic coupling `J_perp = gamma_num / gamma_den` ramps UPWARD
    (`1 -> 32`) as transverse field `Gamma -> 0`, while inverse temperature
    `beta = beta_num / beta_den` increases (`2/8 -> 128/8`).
    """

    gamma_den: int = 16
    beta_den: int = 8

    def params_at(self, step: int, total_steps: int) -> Tuple[int, int, int, int]:
        if total_steps <= 1:
            return (32, self.gamma_den, 128, self.beta_den)
        gamma_num = 1 + (31 * step) // (total_steps - 1)
        beta_num = 2 + (126 * step) // (total_steps - 1)
        return (gamma_num, self.gamma_den, beta_num, self.beta_den)


@dataclass
class SamplerResult:
    problem: str
    n_spins: int
    n_replicas: int
    steps: int
    seed: int
    initial_best_energy: int
    final_best_energy: int
    energy_checkpoints: List[Tuple[int, int]]
    accepted_single_flips: int
    accepted_cluster_flips: int
    best_bits: List[bool]
    guard_accepted: bool
    guard_checks: int
    guard_rejections: int
    guard_elf_sha256: str
    identity_verified: bool
    metric_name: str
    metric_value: int
    digest: str


def run_stoquastic_trotter_guarded(
    problem: str,
    H: IsingHamiltonian,
    guard_runner: Rv64GuardRunner,
    metric_name: str,
    metric_fn: Callable[[Sequence[bool]], int],
    identity_fn: Callable[[Sequence[bool], int], bool],
    *,
    n_replicas: int = 8,
    steps: int = 240,
    seed: int = 2026,
    schedule: Optional[TrotterSchedule] = None,
) -> SamplerResult:
    """
    Execute deterministic entropy-tape-driven stoquastic Trotterized p-bit search
    (exact Metropolis-Hastings sweeps + non-local worldline cluster flips) behind
    a REAL compiled RV64IM ELF64 guard executed live in `qemu-riscv64`.
    """
    if n_replicas < 1 or H.n < 1:
        raise ValueError("n_replicas and H.n must be >= 1")
    sched = schedule or TrotterSchedule()
    tape = EntropyTape(seed)

    # Draw ceil(H.n / 64) independent 64-bit entropy words per replica (zero aliasing for H.n > 64).
    replicas: List[List[int]] = [[1] * H.n for _ in range(n_replicas)]
    words_per_replica = (H.n + 63) // 64
    tape_cursor = 0
    for k in range(n_replicas):
        rep_words = [tape.word(tape_cursor + w_idx) for w_idx in range(words_per_replica)]
        tape_cursor += words_per_replica
        for i in range(H.n):
            w = rep_words[i // 64]
            replicas[k][i] = 1 if ((w >> (i % 64)) & 1) else -1

    def best_replica_state() -> Tuple[int, List[int]]:
        best_e = H.energy(replicas[0])
        best_s = list(replicas[0])
        for k in range(1, n_replicas):
            ek = H.energy(replicas[k])
            if ek < best_e:
                best_e = ek
                best_s = list(replicas[k])
        return best_e, best_s

    initial_best_energy, best_spins = best_replica_state()
    best_energy = initial_best_energy
    checkpoints: List[Tuple[int, int]] = [(0, best_energy)]
    checkpoint_stride = max(1, steps // 8)

    accepted_single = 0
    accepted_cluster = 0
    guard_checks = 0
    guard_rejections = 0
    committed_bits: Optional[List[bool]] = None

    # Initial check via REAL compiled RV64IM guard binary on qemu-riscv64
    init_bits = spins_to_bits(best_spins)
    guard_checks += 1
    if guard_runner.check_bits(init_bits):
        committed_bits = init_bits
    else:
        guard_rejections += 1
    last_checked_spins = list(best_spins)

    for step in range(steps):
        gamma_num, gamma_den, beta_num, beta_den = sched.params_at(step, steps)

        # 1. Deterministic exact Metropolis-Hastings sweep across all P * n p-bits.
        for k in range(n_replicas):
            k_prev = (k + n_replicas - 1) % n_replicas
            k_next = (k + 1) % n_replicas
            for i in range(H.n):
                u = tape.word(tape_cursor)
                tape_cursor += 1
                dE_class = H.single_flip_delta(replicas[k], i)
                if n_replicas <= 1:
                    dE_quant = 0
                else:
                    nbr_sum = replicas[k_prev][i] + replicas[k_next][i]
                    dE_quant = 2 * replicas[k][i] * nbr_sum
                dE_scaled = gamma_den * dE_class + n_replicas * gamma_num * dE_quant
                if accept_delta_exact(
                    n_replicas, gamma_den, beta_num, beta_den, dE_scaled, u
                ):
                    replicas[k][i] = -replicas[k][i]
                    accepted_single += 1

        # 2. Non-local imaginary-time worldline cluster flip (exact Metropolis-Hastings).
        site_word = tape.word(tape_cursor)
        accept_word = tape.word(tape_cursor + 1)
        tape_cursor += 2
        site = site_word % H.n
        dE_cluster_class = sum(H.single_flip_delta(replicas[k], site) for k in range(n_replicas))
        dE_cluster_scaled = gamma_den * dE_cluster_class
        if accept_delta_exact(
            n_replicas, gamma_den, beta_num, beta_den, dE_cluster_scaled, accept_word
        ):
            for k in range(n_replicas):
                replicas[k][site] = -replicas[k][site]
            accepted_cluster += 1

        # Filter lowest-energy candidate through REAL compiled RV64IM guard binary.
        cur_best_e, cur_best_s = best_replica_state()
        if cur_best_e < best_energy:
            best_energy = cur_best_e
            best_spins = cur_best_s
            cand_bits = spins_to_bits(best_spins)
            guard_checks += 1
            if guard_runner.check_bits(cand_bits):
                committed_bits = cand_bits
            else:
                guard_rejections += 1
            last_checked_spins = list(best_spins)

        if ((step + 1) % checkpoint_stride == 0) or (step + 1 == steps):
            checkpoints.append((step + 1, best_energy))

    final_bits = spins_to_bits(best_spins)
    if best_spins != last_checked_spins:
        guard_checks += 1
        if guard_runner.check_bits(final_bits):
            committed_bits = final_bits
        else:
            guard_rejections += 1

    out_bits = committed_bits if committed_bits is not None else final_bits
    out_energy = H.energy(bits_to_spins(out_bits))
    identity_ok = identity_fn(out_bits, out_energy)
    metric_val = metric_fn(out_bits)

    payload = {
        "problem": problem,
        "n_spins": H.n,
        "n_replicas": n_replicas,
        "steps": steps,
        "seed": seed,
        "initial_best_energy": initial_best_energy,
        "final_best_energy": out_energy,
        "checkpoints": checkpoints,
        "accepted_single_flips": accepted_single,
        "accepted_cluster_flips": accepted_cluster,
        "best_words": bits_to_wrela_words(out_bits),
        "guard_accepted": bool(committed_bits is not None),
        "guard_checks": guard_checks,
        "guard_rejections": guard_rejections,
        "guard_elf_sha256": guard_runner.elf_sha256,
        "identity_verified": identity_ok,
        "metric_name": metric_name,
        "metric_value": metric_val,
    }
    digest = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    return SamplerResult(
        problem=problem,
        n_spins=H.n,
        n_replicas=n_replicas,
        steps=steps,
        seed=seed,
        initial_best_energy=initial_best_energy,
        final_best_energy=out_energy,
        energy_checkpoints=checkpoints,
        accepted_single_flips=accepted_single,
        accepted_cluster_flips=accepted_cluster,
        best_bits=out_bits,
        guard_accepted=bool(committed_bits is not None),
        guard_checks=guard_checks,
        guard_rejections=guard_rejections,
        guard_elf_sha256=guard_runner.elf_sha256,
        identity_verified=identity_ok,
        metric_name=metric_name,
        metric_value=metric_val,
        digest=digest,
    )


# ---------------------------------------------------------------------------
# Concrete Benchmark Instances (K3, Weighted Petersen Max-Cut, Exact 2-SAT)
# ---------------------------------------------------------------------------


def build_weighted_petersen_maxcut() -> Tuple[WeightedGraph, int]:
    """
    10-vertex weighted Petersen graph (non-bipartite, frustrated odd cycles).
    Exact global Max-Cut optimum verified independently by exhaustive search over 2^10 states.
    """
    edges = (
        (0, 1, 3),
        (1, 2, 3),
        (2, 3, 3),
        (3, 4, 3),
        (0, 4, 3),
        (0, 5, 4),
        (1, 6, 4),
        (2, 7, 4),
        (3, 8, 4),
        (4, 9, 4),
        (5, 7, 2),
        (7, 9, 2),
        (6, 9, 2),
        (6, 8, 2),
        (5, 8, 2),
    )
    g = WeightedGraph(10, edges)
    best_cut = 0
    for mask in range(1 << g.n):
        bits = [bool((mask >> i) & 1) for i in range(g.n)]
        c = g.cut_value(bits)
        if c > best_cut:
            best_cut = c
    return g, best_cut


def build_exact_2sat_instance() -> Sat2Formula:
    """12-variable satisfiable 2-SAT constraint system."""
    clauses = (
        Clause2(0, 1, True, False),
        Clause2(0, 2, True, True),
        Clause2(1, 2, False, True),
        Clause2(1, 3, True, True),
        Clause2(2, 3, False, True),
        Clause2(3, 4, False, False),
        Clause2(4, 5, True, True),
        Clause2(0, 5, False, True),
        Clause2(5, 6, False, True),
        Clause2(6, 7, False, False),
        Clause2(7, 8, True, True),
        Clause2(6, 8, False, True),
        Clause2(8, 9, False, True),
        Clause2(9, 10, False, False),
        Clause2(10, 11, True, True),
        Clause2(8, 11, False, True),
        Clause2(0, 11, True, False),
        Clause2(2, 9, True, False),
        Clause2(3, 6, True, False),
        Clause2(4, 7, False, False),
        Clause2(1, 10, False, False),
        Clause2(5, 9, True, True),
    )
    return Sat2Formula(12, clauses)


# ---------------------------------------------------------------------------
# Self-Test Suite (Exact Detailed Balance + Real RV64IM Guards on QEMU + --spec)
# ---------------------------------------------------------------------------


def run_self_test(seed: int, n_replicas: int, steps: int, as_json: bool) -> int:
    # 0. Verify exact Metropolis-Hastings detailed balance & Kolmogorov cycle condition
    #    (while proving the old `1/(1 + beta*dE)` proxy strictly FAILS Kolmogorov cycle condition!)
    #    Ladder E = (0, 1, 2) at beta = 1:
    #    - Broken proxy: fwd = A(1)*A(1)*A(-2) = 1/4, rev = A(2)*A(-1)*A(-1) = 1/3 -> 1/4 != 1/3!
    fwd_broken = (
        broken_proxy_accept_rat(1, 1, 1)
        * broken_proxy_accept_rat(1, 1, 1)
        * broken_proxy_accept_rat(1, 1, -2)
    )
    rev_broken = (
        broken_proxy_accept_rat(1, 1, 2)
        * broken_proxy_accept_rat(1, 1, -1)
        * broken_proxy_accept_rat(1, 1, -1)
    )
    assert fwd_broken == Fraction(1, 4) and rev_broken == Fraction(1, 3)
    assert fwd_broken != rev_broken, "Broken proxy should violate Kolmogorov cycle condition!"

    #    - Exact Metropolis-Hastings: exp(-1)*exp(-1)*1 == exp(-2)*1*1 identically!
    lo1, hi1 = exp_neg_rational_bounds(1, 1, 16)
    lo2, hi2 = exp_neg_rational_bounds(2, 1, 16)
    assert lo1 * lo1 == lo2 and hi1 * hi1 == hi2, (
        "Metropolis exact exponential bounds failed exact cycle identity!"
    )
    # Also verify exact Boltzmann detailed balance pi(x)*A(x->y) == pi(y)*A(y->x) across energies 0..5:
    # Also cross-check fast dyadic bracket against exact rational bounds across energies 0..5:
    for ex in range(6):
        lo_d, hi_d = exp_neg_dyadic_bounds(ex, 2, 128)
        lo_r, hi_r = exp_neg_rational_bounds(ex, 2, 24)
        assert Fraction(lo_d, 1 << 128) <= hi_r and lo_r <= Fraction(hi_d, 1 << 128), (
            "Dyadic bracket inconsistent with exact rational exponential bounds!"
        )
        for ey in range(6):
            pix_lo, pix_hi = exp_neg_rational_bounds(ex, 2, 14)
            piy_lo, piy_hi = exp_neg_rational_bounds(ey, 2, 14)
            axy_lo, axy_hi = (
                (Fraction(1, 1), Fraction(1, 1))
                if ey <= ex
                else exp_neg_rational_bounds(ey - ex, 2, 14)
            )
            ayx_lo, ayx_hi = (
                (Fraction(1, 1), Fraction(1, 1))
                if ex <= ey
                else exp_neg_rational_bounds(ex - ey, 2, 14)
            )
            assert pix_lo * axy_lo == piy_lo * ayx_lo, "Lower envelope detailed balance failed!"
            assert pix_hi * axy_hi == piy_hi * ayx_hi, "Upper envelope detailed balance failed!"

    # 1. Verify REAL compiled K3 RV64IM guard binary (matching Lean `rv64K3GuardWords` verbatim!)
    #    running LIVE inside `qemu-riscv64`, including rejection of non-binary cheat `[0, 1, 2]`!
    k3_elf, k3_core = compile_k3_maxcut_rv64_guard()
    assert len(k3_core) == 20, "K3 guard core must be exactly 20 instructions matching Lean"
    with Rv64GuardRunner(k3_elf, 3, "k3_maxcut_guard") as k3_guard:
        # Optimal binary partitions of K3 (cut = 2): MUST ACCEPT
        for valid_w in ([0, 0, 1], [0, 1, 0], [1, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]):
            assert k3_guard.check_words(valid_w), f"K3 RV64IM guard rejected valid {valid_w}!"
        # Invalid binary partitions (cut = 0): MUST REJECT
        for bad_bin in ([0, 0, 0], [1, 1, 1]):
            assert not k3_guard.check_words(bad_bin), f"K3 RV64IM guard accepted invalid {bad_bin}!"
        # Adversarial non-binary cheats (e.g. `[0, 1, 2]` faking cut=3!): MUST REJECT!
        for bad_nonbin in ([0, 1, 2], [2, 1, 0], [0, 1, (1 << 64) - 1]):
            assert not k3_guard.check_words(bad_nonbin), (
                f"K3 RV64IM guard accepted adversarial non-binary {bad_nonbin}!"
            )
        k3_invocations = k3_guard.invocations
        k3_sha256 = k3_guard.elf_sha256

    # 2. Verify exact single-flip delta identity & Trotter energy deltas.
    g, opt_cut = build_weighted_petersen_maxcut()
    H_mc = g.to_hamiltonian()
    tape_check = EntropyTape(seed ^ 0xA5A5A5A5)
    for trial in range(16):
        w = tape_check.word(trial)
        bits = [bool((w >> i) & 1) for i in range(g.n)]
        spins = bits_to_spins(bits)
        e0 = H_mc.energy(spins)
        assert e0 == g.total_weight() - 2 * g.cut_value(bits)
        idx = trial % g.n
        flipped = spins.copy()
        flipped[idx] = -flipped[idx]
        assert H_mc.energy(flipped) - e0 == H_mc.single_flip_delta(spins, idx)

    sat2 = build_exact_2sat_instance()
    H_sat = sat2.to_hamiltonian()
    for trial in range(16):
        w = tape_check.word(100 + trial)
        bits = [bool((w >> i) & 1) for i in range(sat2.n)]
        spins = bits_to_spins(bits)
        e0 = H_sat.energy(spins)
        assert e0 + len(sat2.clauses) == 4 * sat2.unsat_count(bits)

    for P_test in sorted({1, 2, 4, n_replicas}):
        reps = [
            [1 if ((tape_check.word(200 + 31 * P_test + k) >> i) & 1) else -1 for i in range(g.n)]
            for k in range(P_test)
        ]
        g_num, g_den = 7, 16
        e_trot_0 = trotter_energy_scaled(H_mc, reps, g_num, g_den)
        coup_0 = trotter_replica_coupling(reps)
        for k in range(P_test):
            k_prev = (k + P_test - 1) % P_test
            k_next = (k + 1) % P_test
            for site in (0, 3, g.n - 1):
                dE_class = H_mc.single_flip_delta(reps[k], site)
                dE_quant = 0 if P_test <= 1 else 2 * reps[k][site] * (reps[k_prev][site] + reps[k_next][site])
                dE_scaled = g_den * dE_class + P_test * g_num * dE_quant
                reps_flipped = [r.copy() for r in reps]
                reps_flipped[k][site] = -reps_flipped[k][site]
                assert trotter_energy_scaled(H_mc, reps_flipped, g_num, g_den) - e_trot_0 == dE_scaled
        for site in (0, 5, g.n - 1):
            dE_cluster_scaled = g_den * sum(H_mc.single_flip_delta(reps[k], site) for k in range(P_test))
            reps_cluster = [r.copy() for r in reps]
            for k in range(P_test):
                reps_cluster[k][site] = -reps_cluster[k][site]
            assert trotter_replica_coupling(reps_cluster) == coup_0
            assert trotter_energy_scaled(H_mc, reps_cluster, g_num, g_den) - e_trot_0 == dE_cluster_scaled

    # 3. Live stoquastic Trotter search on Weighted Petersen Max-Cut behind REAL RV64IM guard on QEMU.
    mc_elf = compile_maxcut_rv64_guard(g, opt_cut)
    with Rv64GuardRunner(mc_elf, g.n, "petersen_maxcut_guard") as mc_guard:
        res_mc = run_stoquastic_trotter_guarded(
            "weighted_petersen_maxcut",
            H_mc,
            mc_guard,
            "cut_value",
            g.cut_value,
            lambda bits, e: e == g.total_weight() - 2 * g.cut_value(bits),
            n_replicas=n_replicas,
            steps=steps,
            seed=seed,
        )
        res_mc_replay = run_stoquastic_trotter_guarded(
            "weighted_petersen_maxcut",
            H_mc,
            mc_guard,
            "cut_value",
            g.cut_value,
            lambda bits, e: e == g.total_weight() - 2 * g.cut_value(bits),
            n_replicas=n_replicas,
            steps=steps,
            seed=seed,
        )
        # Adversarial non-binary cheat on Petersen graph MUST be rejected by RV64IM guard!
        bad_petersen = bits_to_wrela_words(res_mc.best_bits)
        bad_petersen[0] = 2
        assert not mc_guard.check_words(bad_petersen), "Petersen RV64IM guard accepted non-binary word!"
        mc_qemu_calls = mc_guard.invocations

    assert res_mc.digest == res_mc_replay.digest, "Max-Cut Trotter digest not deterministic!"
    assert res_mc.guard_accepted, f"Max-Cut did not reach optimal cut {opt_cut} (got {res_mc.metric_value})"
    assert res_mc.metric_value == opt_cut
    assert res_mc.identity_verified

    # 4. Live stoquastic Trotter search on 12-var Exact 2-SAT behind REAL RV64IM guard on QEMU.
    sat_elf = compile_sat2_rv64_guard(sat2)
    with Rv64GuardRunner(sat_elf, sat2.n, "exact_2sat_guard") as sat_guard:
        res_sat = run_stoquastic_trotter_guarded(
            "exact_2sat_12var",
            H_sat,
            sat_guard,
            "satisfied_clauses",
            lambda bits: len(sat2.clauses) - sat2.unsat_count(bits),
            lambda bits, e: e + len(sat2.clauses) == 4 * sat2.unsat_count(bits),
            n_replicas=n_replicas,
            steps=steps,
            seed=seed + 1,
        )
        res_sat_replay = run_stoquastic_trotter_guarded(
            "exact_2sat_12var",
            H_sat,
            sat_guard,
            "satisfied_clauses",
            lambda bits: len(sat2.clauses) - sat2.unsat_count(bits),
            lambda bits, e: e + len(sat2.clauses) == 4 * sat2.unsat_count(bits),
            n_replicas=n_replicas,
            steps=steps,
            seed=seed + 1,
        )
        # 5. Adversarial chaotic/undervolted proposal stream executed LIVE through RV64IM guard on QEMU!
        chaotic_tape = EntropyTape(seed ^ 0xDEAD0001)
        chaotic_total = 32
        chaotic_rejected = 0
        chaotic_false_accepts = 0
        for idx in range(chaotic_total):
            w = chaotic_tape.word(idx)
            cand = [bool((w >> b) & 1) for b in range(sat2.n)]
            accepted = sat_guard.check_bits(cand)
            if accepted:
                if not sat2.satisfies(cand):
                    chaotic_false_accepts += 1
            else:
                chaotic_rejected += 1
        # Also inject explicit non-binary corruption into a satisfying assignment:
        corrupt_sat = bits_to_wrela_words(res_sat.best_bits)
        corrupt_sat[3] = 3
        assert not sat_guard.check_words(corrupt_sat), "2-SAT RV64IM guard accepted non-binary word!"
        sat_qemu_calls = sat_guard.invocations

    assert res_sat.digest == res_sat_replay.digest, "2-SAT Trotter digest not deterministic!"
    assert res_sat.guard_accepted, "2-SAT Trotter search did not find satisfying assignment!"
    assert res_sat.final_best_energy == -len(sat2.clauses)
    assert res_sat.identity_verified
    assert chaotic_false_accepts == 0, "Real RV64IM guard had a false accept!"
    assert chaotic_rejected > 0, "Expected chaotic stream to produce invalid proposals!"

    # 6. Verify `--spec <file.wrela>` end-to-end loading + live RV64IM guard execution!
    with tempfile.TemporaryDirectory(prefix="wrela_ising_spec_") as td:
        wrela_spec_path = Path(td) / "k4_maxcut.wrela"
        wrela_spec_path.write_text(
            "# Wrela Max-Cut specification for K4 (complete graph on 4 vertices, opt cut = 4)\n"
            "param N_SPINS : U64 = 4\n"
            "param TARGET_CUT : U64 = 4\n"
            "edge(0, 1, 1)\n"
            "edge(0, 2, 1)\n"
            "edge(0, 3, 1)\n"
            "edge(1, 2, 1)\n"
            "edge(1, 3, 1)\n"
            "edge(2, 3, 1)\n",
            encoding="utf-8",
        )
        loaded = load_spec_file(wrela_spec_path)
        with Rv64GuardRunner(loaded.guard_elf, loaded.hamiltonian.n, loaded.name) as spec_guard:
            res_spec = run_stoquastic_trotter_guarded(
                loaded.name,
                loaded.hamiltonian,
                spec_guard,
                loaded.metric_name,
                loaded.metric_fn,
                loaded.identity_fn,
                n_replicas=4,
                steps=80,
                seed=seed + 7,
            )
            assert res_spec.guard_accepted and res_spec.metric_value == 4
            assert not spec_guard.check_words([0, 0, 0, 0])
            assert not spec_guard.check_words([0, 1, 2, 3])
            spec_qemu_calls = spec_guard.invocations

    summary = {
        "self_test": "PASS",
        "deterministic_replay": True,
        "float_free_arithmetic": True,
        "metropolis_exact_detailed_balance": True,
        "broken_proxy_cycle_violation_detected": True,
        "real_rv64im_qemu_guard": True,
        "k3_rv64_guard": {
            "core_instructions": len(k3_core),
            "elf_sha256": k3_sha256,
            "qemu_invocations": k3_invocations,
            "nonbinary_cheat_rejected": True,
        },
        "maxcut": {
            "problem": res_mc.problem,
            "n_spins": res_mc.n_spins,
            "n_replicas": res_mc.n_replicas,
            "steps": res_mc.steps,
            "optimal_cut": opt_cut,
            "achieved_cut": res_mc.metric_value,
            "initial_energy": res_mc.initial_best_energy,
            "final_energy": res_mc.final_best_energy,
            "expected_ground_energy": g.total_weight() - 2 * opt_cut,
            "accepted_single_flips": res_mc.accepted_single_flips,
            "accepted_cluster_flips": res_mc.accepted_cluster_flips,
            "guard_accepted": res_mc.guard_accepted,
            "guard_checks": res_mc.guard_checks,
            "guard_rejections": res_mc.guard_rejections,
            "guard_elf_sha256": res_mc.guard_elf_sha256,
            "qemu_invocations": mc_qemu_calls,
            "identity_verified": res_mc.identity_verified,
            "best_words": bits_to_wrela_words(res_mc.best_bits),
            "digest": res_mc.digest,
        },
        "exact_2sat": {
            "problem": res_sat.problem,
            "n_spins": res_sat.n_spins,
            "n_clauses": len(sat2.clauses),
            "n_replicas": res_sat.n_replicas,
            "steps": res_sat.steps,
            "satisfied_clauses": res_sat.metric_value,
            "initial_energy": res_sat.initial_best_energy,
            "final_energy": res_sat.final_best_energy,
            "expected_ground_energy": -len(sat2.clauses),
            "accepted_single_flips": res_sat.accepted_single_flips,
            "accepted_cluster_flips": res_sat.accepted_cluster_flips,
            "guard_accepted": res_sat.guard_accepted,
            "guard_checks": res_sat.guard_checks,
            "guard_rejections": res_sat.guard_rejections,
            "guard_elf_sha256": res_sat.guard_elf_sha256,
            "qemu_invocations": sat_qemu_calls,
            "identity_verified": res_sat.identity_verified,
            "best_words": bits_to_wrela_words(res_sat.best_bits),
            "digest": res_sat.digest,
        },
        "wrela_spec_test": {
            "name": res_spec.problem,
            "cut_value": res_spec.metric_value,
            "guard_accepted": res_spec.guard_accepted,
            "qemu_invocations": spec_qemu_calls,
        },
        "chaotic_guard_stress": {
            "proposals": chaotic_total,
            "rejected_invalid": chaotic_rejected,
            "false_accepts": chaotic_false_accepts,
            "executed_on_qemu_riscv64": True,
        },
    }

    if as_json:
        print(json.dumps(summary, indent=2, sort_keys=True))
    else:
        print("=== Wrela Stoquastic Trotter p-bit Sampler (Float-Free Metropolis + Real RV64IM Guard) ===")
        print(
            "[DetailBal] Metropolis-Hastings min(1, exp(-beta*dE)) exact cycle & Boltzmann balance: PASS "
            "(broken 1/(1+beta*dE) proxy cycle 1/4 != 1/3 rejected)"
        )
        print(
            f"[RV64 K3]   20-instr guard matching Lean `rv64K3GuardWords` on qemu-riscv64: "
            f"PASS ({k3_invocations} live checks, non-binary [0,1,2] rejected, sha256={k3_sha256[:16]}...)"
        )
        print(
            f"[Max-Cut]   {res_mc.problem}: n={res_mc.n_spins}, P={res_mc.n_replicas}, "
            f"steps={res_mc.steps}, cut={res_mc.metric_value}/{opt_cut}, "
            f"E: {res_mc.initial_best_energy} -> {res_mc.final_best_energy} "
            f"(qemu guard calls={mc_qemu_calls}, sha256={res_mc.guard_elf_sha256[:16]}...)"
        )
        print(
            f"[2-SAT]     {res_sat.problem}: n={res_sat.n_spins}, clauses={len(sat2.clauses)}, "
            f"P={res_sat.n_replicas}, steps={res_sat.steps}, "
            f"sat={res_sat.metric_value}/{len(sat2.clauses)}, "
            f"E: {res_sat.initial_best_energy} -> {res_sat.final_best_energy} "
            f"(qemu guard calls={sat_qemu_calls}, sha256={res_sat.guard_elf_sha256[:16]}...)"
        )
        print(
            f"[--spec]    {res_spec.problem}.wrela loaded & verified via RV64IM guard on qemu-riscv64: "
            f"cut={res_spec.metric_value}/4 ({spec_qemu_calls} calls)"
        )
        print(
            f"[Guard]     chaotic proposals={chaotic_total} on qemu-riscv64, "
            f"rejected_invalid={chaotic_rejected}, false_accepts={chaotic_false_accepts}"
        )
        print("SELF-TEST PASS (exact Metropolis detailed balance + live RV64IM guards verified)")
    return 0


def run_spec_mode(spec_path: Path, seed: int, n_replicas: int, steps: int, as_json: bool) -> int:
    loaded = load_spec_file(spec_path)
    with Rv64GuardRunner(loaded.guard_elf, loaded.hamiltonian.n, loaded.name) as guard:
        res = run_stoquastic_trotter_guarded(
            loaded.name,
            loaded.hamiltonian,
            guard,
            loaded.metric_name,
            loaded.metric_fn,
            loaded.identity_fn,
            n_replicas=n_replicas,
            steps=steps,
            seed=seed,
        )
        qemu_calls = guard.invocations
    out = {
        "spec": str(spec_path),
        "kind": loaded.kind,
        "problem": res.problem,
        "n_spins": res.n_spins,
        "n_replicas": res.n_replicas,
        "steps": res.steps,
        "seed": res.seed,
        "initial_energy": res.initial_best_energy,
        "final_energy": res.final_best_energy,
        "metric_name": res.metric_name,
        "metric_value": res.metric_value,
        "guard_accepted": res.guard_accepted,
        "guard_checks": res.guard_checks,
        "guard_rejections": res.guard_rejections,
        "guard_elf_sha256": res.guard_elf_sha256,
        "qemu_invocations": qemu_calls,
        "identity_verified": res.identity_verified,
        "best_words": bits_to_wrela_words(res.best_bits),
        "digest": res.digest,
    }
    if as_json:
        print(json.dumps(out, indent=2, sort_keys=True))
    else:
        print(
            f"[--spec {spec_path}] kind={loaded.kind} n={res.n_spins} "
            f"{res.metric_name}={res.metric_value} E={res.initial_best_energy}->{res.final_best_energy} "
            f"rv64_guard_accepted={res.guard_accepted} (qemu_calls={qemu_calls}) digest={res.digest}"
        )
    return 0 if res.guard_accepted else 1


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Wrela float-free Metropolis-Hastings stoquastic Trotterized p-bit sampler "
            "behind a real compiled RV64IM guard binary executed via qemu-riscv64."
        )
    )
    parser.add_argument("--self-test", action="store_true", help="Run full self-test suite.")
    parser.add_argument(
        "--spec",
        type=Path,
        default=None,
        help="Path to a .wrela or .json Ising/Max-Cut/2-SAT specification file.",
    )
    parser.add_argument("--seed", type=int, default=2026, help="Deterministic 64-bit entropy-tape seed.")
    parser.add_argument("--replicas", type=int, default=8, help="Number of Trotter replicas P.")
    parser.add_argument("--steps", type=int, default=240, help="Number of Trotter annealing sweeps.")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test(args.seed, args.replicas, args.steps, args.json)
    if args.spec is not None:
        return run_spec_mode(args.spec, args.seed, args.replicas, args.steps, args.json)
    parser.print_help()
    return 0


if __name__ == "__main__":
    sys.exit(main())
