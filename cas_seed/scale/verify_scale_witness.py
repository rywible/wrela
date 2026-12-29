#!/usr/bin/env python3
"""Scale Profile, 1 MiB Framing & 65K O(1) Delta Scaling Verification Harness.

Five-stage live verification suite:
  Stage 1: Dynamic `Lean.collectAxioms` across ALL theorems in
           `cas_seed/scale/ScaleProfileProof.lean` (strictly subset of
           `{propext, Quot.sound, Classical.choice}`, 0 `sorryAx`, 0 warnings,
           0 forbidden tokens) + bit-exact RV64 binary parity against Lean
           `large1280ProgWords` + `wat2wasm` byte-exact parity for all `.wat` modules.
  Stage 2: Tier 2A (`wrela check-spec --json`, `wrela expand --json` idempotence,
           and `wrela emit-challenge --json`) + Tier 0A
           (`wrela-admit verify-canonical --json`, `source_authority = canonical_only`)
           on `specs/scale/bulk_frame.wrela` and `specs/scale/resident_kv_scale.wrela`,
           PLUS real live 6-kernel `wrela admit` for `rv64im_standard_16m` and
           `rv64im_bulk_64m` into an isolated `.cas/` store with `wrela select`.
  Stage 3: Live 1,280-word (5,120-byte) RV64IM execution under
           `bwrap + seccomp + qemu-riscv64` (including 256 KiB input frame) +
           live 1 MiB (`1,048,576`-byte) payload parity across
           `bwrap + seccomp + qemu-riscv64`, `bwrap + seccomp + wasmtime`, and
           `bwrap + seccomp + node` (empty, odd-length, 192 KiB+1, exact 1 MiB,
           1 MiB+1 reject, truncated reject, plus hostile RV64 trampoline OOB exploit rejection).
  Stage 4: Cross-engine Scaling Gate across N in {256, 4096, 65536} occupied keys on
           BOTH warm persistent `wasm_int` (`bwrap + seccomp + wasmtime`) and
           warm persistent `rv64im` (`bwrap + seccomp + qemu-riscv64`), plus `node`
           1 MiB resident table byte-diff and static O(1) CFG verification.
  Stage 5: Live Tier 1 `wrela-serve-core` (`ResidentDeltaStore` + `WarmResidentRunner` +
           `ResidentServiceSession` opened via fail-closed `.cas/` verification)
           256 / 4,096 / 65,536 scaling gate, compaction & WAL replay separation,
           cross-target canonical checkpoint migration, secret isolation, and negative
           full-copy rejection (`scale_benchmark_tests`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import random
import re
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
import time
import zlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

sys.dont_write_bytecode = True

SCALE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCALE_DIR.parent.parent

# ---------------------------------------------------------------------------
# Unified Scale Constants (exact match to ScaleProfileProof.lean)
# ---------------------------------------------------------------------------
WSC1_MAGIC = 0x57534331  # "WSC1"
MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1

# rv64im_standard_16m
STD_RAM_BASE = 0x40000000
STD_RAM_SIZE = 0x01000000  # 16 MiB
STD_CODE_BASE = 0x80000000
STD_HALT_ADDR = 0x80040000
STD_INIT_SP = 0x40FFFFF0

# rv64im_bulk_64m
RV_RAM_BASE = 0x40000000
RV_RAM_SIZE = 0x04000000  # 64 MiB
RV_PUBLIC_IN = 0x40000000
RV_PUBLIC_OUT = 0x40200000
RV_EFFECT_DELTA = 0x40400000
RV_RESIDENT_BASE = 0x40440000
RV_CHECKPOINT_BUF = 0x41440000
RV_SECRET_BASE = 0x42480000
RV_INIT_SP = 0x43FFFFF0
RV_HARNESS_BASE = 0x50000000
RV_CODE_BASE = 0x80000000
RV_TRAMP_BASE = 0x80100000

# wasm_int_bulk_64m
WM_PUBLIC_IN = 0x00010000
WM_PUBLIC_OUT = 0x00210000
WM_EFFECT_DELTA = 0x00410000
WM_RESIDENT_BASE = 0x00450000
WM_CHECKPOINT_BUF = 0x01450000
WM_SECRET_BASE = 0x02490000

MAX_PAYLOAD_BYTES = 1_048_576
MAX_KV_KEYS = 65_536
UNROLLED_ROUNDS = 316

# ---------------------------------------------------------------------------
# Linux x86_64 seccomp-bpf allowlists (mirrors tcb/wrela-admit/src/elf.rs
# — zero network, zero write openat, zero io_uring)
# ---------------------------------------------------------------------------
BPF_LD_W_ABS = 0x20
BPF_JMP_JEQ_K = 0x15
BPF_JMP_JSET_K = 0x45
BPF_RET_K = 0x06
SECCOMP_RET_KILL_PROCESS = 0x8000_0000
SECCOMP_RET_ALLOW = 0x7FFF_0000
SECCOMP_RET_ERRNO_ENOSYS = 0x0005_0026  # E=38 (ENOSYS)
AUDIT_ARCH_X86_64 = 0xC000_003E
OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643

# Mirrors tcb/wrela-admit/src/elf.rs::build_qemu_seccomp_bpf (Linux x86_64)
QEMU_X86_64_ALLOW = [
    0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 21, 24, 28, 35, 39,
    59, 60, 61, 63, 89, 99, 102, 104, 107, 108, 131, 158, 186, 202, 218, 228,
    230, 231, 234, 262, 267, 273, 302, 318, 334, 435,
]

WASMTIME_X86_64_ALLOW = [
    0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21,
    24, 28, 35, 39, 53, 56, 59, 60, 61, 63, 72, 79, 89, 99, 102, 104, 107,
    108, 131, 157, 158, 186, 202, 204, 218, 228, 230, 231, 232, 233, 234,
    262, 267, 270, 271, 273, 281, 290, 291, 292, 293, 302, 318, 332, 334, 435,
]

# Strict Linux x86_64 seccomp-bpf allowlist for Node/V8 (+ IO_URING_X86_64_ENOSYS)
NODE_X86_64_ALLOW = sorted(set(WASMTIME_X86_64_ALLOW + [
    22,   # pipe
    25,   # mremap
    32,   # dup
    33,   # dup2
    125,  # capget
    137,  # statfs
    138,  # fstatfs
    217,  # getdents64
    229,  # clock_getres
    254,  # inotify_init
    294,  # inotify_init1
    324,  # membarrier
    330,  # pkey_mprotect
    331,  # pkey_alloc
]))

IO_URING_X86_64_ENOSYS = [
    425,  # io_uring_setup
    426,  # io_uring_enter
    427,  # io_uring_register
]


def _bpf(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k)


def build_seccomp_bpf_x86_64(
    allow_nrs: List[int],
    deny_openat_write: bool = True,
    enosys_nrs: Optional[List[int]] = None,
) -> bytes:
    assert platform.machine() == "x86_64", f"expected x86_64, got {platform.machine()}"
    allow = sorted(set(allow_nrs))
    enosys = sorted(set(enosys_nrs or []))
    assert not (set(allow) & set(enosys)), "overlap between allow and enosys syscalls"
    assert len(allow) + len(enosys) < 235, "jump table exceeds u8"
    prog = bytearray()
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 4)
    prog += _bpf(BPF_JMP_JEQ_K, 1, 0, AUDIT_ARCH_X86_64)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_LD_W_ABS, 0, 0, 0)
    if deny_openat_write:
        # openat = 257: forbid write flags
        prog += _bpf(BPF_JMP_JEQ_K, 0, 6, 257)
        prog += _bpf(BPF_LD_W_ABS, 0, 0, 36)
        prog += _bpf(BPF_JMP_JEQ_K, 0, 3, 0)
        prog += _bpf(BPF_LD_W_ABS, 0, 0, 32)
        prog += _bpf(BPF_JMP_JSET_K, 1, 0, OPENAT_FORBIDDEN_WRITE_FLAGS)
        prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
        prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    m = len(enosys)
    n = len(allow)
    for i, nr in enumerate(enosys):
        prog += _bpf(BPF_JMP_JEQ_K, m + n + 1 - i, 0, nr)
    for j, nr in enumerate(allow):
        prog += _bpf(BPF_JMP_JEQ_K, n - j, 0, nr)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ALLOW)
    if enosys:
        prog += _bpf(BPF_RET_K, 0, 0, SECCOMP_RET_ERRNO_ENOSYS)
    return bytes(prog)


def build_qemu_seccomp_bpf() -> bytes:
    """Strict Linux x86_64 seccomp-bpf allowlist for qemu-riscv64 (mirrors elf.rs)."""
    return build_seccomp_bpf_x86_64(QEMU_X86_64_ALLOW, deny_openat_write=True)


def build_wasmtime_seccomp_bpf() -> bytes:
    """Strict Linux x86_64 seccomp-bpf allowlist for wasmtime."""
    return build_seccomp_bpf_x86_64(WASMTIME_X86_64_ALLOW, deny_openat_write=True)


def build_node_seccomp_bpf() -> bytes:
    """Strict Linux x86_64 seccomp-bpf allowlist for Node/V8 (io_uring_* -> ENOSYS)."""
    return build_seccomp_bpf_x86_64(
        NODE_X86_64_ALLOW,
        deny_openat_write=True,
        enosys_nrs=IO_URING_X86_64_ENOSYS,
    )


def make_bwrap_cmd(
    inner_cmd: List[str],
    ro_binds: List[Tuple[str, str]],
    seccomp_fd: int,
) -> List[str]:
    assert isinstance(seccomp_fd, int) and seccomp_fd >= 3, (
        f"seccomp_fd must be an open fd >= 3 (got {seccomp_fd!r}); unsandboxed execution is forbidden"
    )
    bwrap = shutil.which("bwrap")
    if not bwrap:
        raise RuntimeError("bwrap not found on PATH")
    cmd = [bwrap]
    for d in ("/usr", "/lib", "/lib64", "/bin"):
        if os.path.exists(d):
            cmd += ["--ro-bind", d, d]
    cmd += [
        "--size", "67108864",
        "--tmpfs", "/tmp",
        "--dev", "/dev",
        "--proc", "/proc",
    ]
    for src, dst in ro_binds:
        cmd += ["--ro-bind", src, dst]
    cmd += [
        "--clearenv",
        "--setenv", "PATH", "/usr/bin:/bin",
        "--unshare-all",
        "--cap-drop", "ALL",
        "--hostname", "wrela-scale-sandbox",
        "--new-session",
        "--die-with-parent",
        "--seccomp", str(seccomp_fd),
    ]
    cmd += ["--"] + inner_cmd
    return cmd


def run_bwrap_seccomp(
    inner_cmd: List[str],
    ro_binds: List[Tuple[str, str]],
    bpf_bytes: bytes,
    input_bytes: Optional[bytes] = None,
    timeout: int = 30,
) -> subprocess.CompletedProcess[bytes]:
    """Run a one-shot guest process strictly inside `bwrap + seccomp-bpf`."""
    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(bpf_bytes)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()
        cmd = make_bwrap_cmd(inner_cmd, ro_binds, seccomp_fd=fd)
        return subprocess.run(
            cmd,
            input=input_bytes,
            capture_output=True,
            pass_fds=(fd,),
            timeout=timeout,
        )


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# ---------------------------------------------------------------------------
# Minimal, clean, label-resolving RV64IM Assembler
# ---------------------------------------------------------------------------
def _enc_r(f7: int, rs2: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((f7 & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_i(imm: int, rs1: int, f3: int, rd: int, op: int) -> int:
    return ((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 7) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_s(imm: int, rs2: int, rs1: int, f3: int) -> int:
    u = imm & 0xFFF
    return (((u >> 5) & 0x7F) << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15) | ((f3 & 7) << 12) | ((u & 0x1F) << 7) | 0x23


def _enc_b(imm: int, rs2: int, rs1: int, f3: int) -> int:
    assert imm % 2 == 0 and -4096 <= imm <= 4094, f"B-imm out of range: {imm}"
    u = imm & 0x1FFF
    return (
        (((u >> 12) & 1) << 31)
        | (((u >> 5) & 0x3F) << 25)
        | ((rs2 & 0x1F) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((f3 & 7) << 12)
        | (((u >> 1) & 0xF) << 8)
        | (((u >> 11) & 1) << 7)
        | 0x63
    )


def _enc_u(imm20: int, rd: int, op: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (op & 0x7F)


def _enc_j(imm: int, rd: int) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2, f"J-imm out of range: {imm}"
    u = imm & 0x1FFFFF
    return (
        (((u >> 20) & 1) << 31)
        | (((u >> 1) & 0x3FF) << 21)
        | (((u >> 11) & 1) << 20)
        | (((u >> 12) & 0xFF) << 12)
        | ((rd & 0x1F) << 7)
        | 0x6F
    )


class Rv64Asm:
    """Two-pass label-resolving RV64IM assembler."""

    def __init__(self) -> None:
        self.items: List[Any] = []
        self.labels: Dict[str, int] = {}

    def pc_words(self) -> int:
        return len(self.items)

    def label(self, name: str) -> None:
        assert name not in self.labels, f"duplicate label {name}"
        self.labels[name] = len(self.items) * 4

    def emit(self, w: int) -> None:
        self.items.append(w & MASK32)

    def emit_fixup(self, fn) -> None:
        self.items.append(fn)

    # ALU R-type
    def add(self, rd: int, rs1: int, rs2: int) -> None: self.emit(_enc_r(0x00, rs2, rs1, 0, rd, 0x33))
    def sub(self, rd: int, rs1: int, rs2: int) -> None: self.emit(_enc_r(0x20, rs2, rs1, 0, rd, 0x33))
    def xor(self, rd: int, rs1: int, rs2: int) -> None: self.emit(_enc_r(0x00, rs2, rs1, 4, rd, 0x33))
    def or_(self, rd: int, rs1: int, rs2: int) -> None: self.emit(_enc_r(0x00, rs2, rs1, 6, rd, 0x33))
    def and_(self, rd: int, rs1: int, rs2: int) -> None: self.emit(_enc_r(0x00, rs2, rs1, 7, rd, 0x33))
    def mul(self, rd: int, rs1: int, rs2: int) -> None: self.emit(_enc_r(0x01, rs2, rs1, 0, rd, 0x33))

    # ALU I-type
    def addi(self, rd: int, rs1: int, imm: int) -> None: self.emit(_enc_i(imm, rs1, 0, rd, 0x13))
    def xori(self, rd: int, rs1: int, imm: int) -> None: self.emit(_enc_i(imm, rs1, 4, rd, 0x13))
    def ori(self, rd: int, rs1: int, imm: int) -> None: self.emit(_enc_i(imm, rs1, 6, rd, 0x13))
    def andi(self, rd: int, rs1: int, imm: int) -> None: self.emit(_enc_i(imm, rs1, 7, rd, 0x13))
    def slli(self, rd: int, rs1: int, sh: int) -> None: self.emit(_enc_i(sh & 0x3F, rs1, 1, rd, 0x13))
    def srli(self, rd: int, rs1: int, sh: int) -> None: self.emit(_enc_i(sh & 0x3F, rs1, 5, rd, 0x13))
    def lui(self, rd: int, imm20: int) -> None: self.emit(_enc_u(imm20, rd, 0x37))

    # Loads & Stores
    def lbu(self, rd: int, rs1: int, imm: int = 0) -> None: self.emit(_enc_i(imm, rs1, 4, rd, 0x03))
    def lwu(self, rd: int, rs1: int, imm: int = 0) -> None: self.emit(_enc_i(imm, rs1, 6, rd, 0x03))
    def lw(self, rd: int, rs1: int, imm: int = 0) -> None: self.emit(_enc_i(imm, rs1, 2, rd, 0x03))
    def ld(self, rd: int, rs1: int, imm: int = 0) -> None: self.emit(_enc_i(imm, rs1, 3, rd, 0x03))
    def sb(self, rs1: int, rs2: int, imm: int = 0) -> None: self.emit(_enc_s(imm, rs2, rs1, 0))
    def sw(self, rs1: int, rs2: int, imm: int = 0) -> None: self.emit(_enc_s(imm, rs2, rs1, 2))
    def sd(self, rs1: int, rs2: int, imm: int = 0) -> None: self.emit(_enc_s(imm, rs2, rs1, 3))

    # Branches & Jumps
    def _branch(self, f3: int, rs1: int, rs2: int, target: str) -> None:
        self.emit_fixup(lambda pc, lbs: _enc_b(lbs[target] - pc, rs2, rs1, f3))

    def beq(self, rs1: int, rs2: int, target: str) -> None: self._branch(0, rs1, rs2, target)
    def bne(self, rs1: int, rs2: int, target: str) -> None: self._branch(1, rs1, rs2, target)
    def blt(self, rs1: int, rs2: int, target: str) -> None: self._branch(4, rs1, rs2, target)
    def bge(self, rs1: int, rs2: int, target: str) -> None: self._branch(5, rs1, rs2, target)
    def bltu(self, rs1: int, rs2: int, target: str) -> None: self._branch(6, rs1, rs2, target)
    def bgeu(self, rs1: int, rs2: int, target: str) -> None: self._branch(7, rs1, rs2, target)

    def jal(self, rd: int, target: str) -> None:
        self.emit_fixup(lambda pc, lbs: _enc_j(lbs[target] - pc, rd))

    def j(self, target: str) -> None:
        self.jal(0, target)

    def jalr(self, rd: int, rs1: int, imm: int = 0) -> None:
        self.emit(_enc_i(imm, rs1, 0, rd, 0x67))

    def ret(self) -> None:
        self.jalr(0, 1, 0)

    def ecall(self) -> None:
        self.emit(0x00000073)

    # Pseudo-instructions for loading 32-bit unsigned and 64-bit constants cleanly
    def li_u32(self, rd: int, val: int) -> None:
        assert 0 <= val < (1 << 32)
        hi = (val + 0x800) >> 12
        lo = val - (hi << 12)
        if val < 0x800:
            self.addi(rd, 0, val)
            return
        self.lui(rd, hi & 0xFFFFF)
        if lo != 0:
            self.addi(rd, rd, lo)
        if val >= 0x80000000:
            # Clear upper 32 sign-extended bits
            self.slli(rd, rd, 32)
            self.srli(rd, rd, 32)

    def li_u64(self, rd: int, val: int) -> None:
        val &= MASK64
        if val < 0x800:
            self.addi(rd, 0, val)
            return
        # Load 64-bit value 11 bits at a time from MSB to LSB (clean, zero sign bugs)
        chunks = []
        tmp = val
        while tmp > 0:
            chunks.append(tmp & 0x7FF)
            tmp >>= 11
        chunks.reverse()
        self.addi(rd, 0, chunks[0])
        for c in chunks[1:]:
            self.slli(rd, rd, 11)
            if c != 0:
                self.ori(rd, rd, c)

    def assemble(self) -> List[int]:
        out: List[int] = []
        for idx, item in enumerate(self.items):
            if callable(item):
                out.append(item(idx * 4, self.labels) & MASK32)
            else:
                out.append(item & MASK32)
        return out

    def to_bytes(self) -> bytes:
        words = self.assemble()
        return b"".join(struct.pack("<I", w) for w in words)


# ---------------------------------------------------------------------------
# Generators for the 3 pure RV64IM guest binaries
# ---------------------------------------------------------------------------
def build_rv64_large_1280w_words() -> List[int]:
    """Exact bit-for-bit mirror of WrelaScale.large1280ProgWords (1,280 words)."""
    a = Rv64Asm()
    a.addi(10, 0, 0)       # [0]
    a.addi(5, 11, 0)       # [1]
    a.addi(6, 12, 0)       # [2]
    a.addi(7, 0, 0)        # [3]
    a.label("loop")
    a.bgeu(7, 6, "after")  # [4] +32 B
    a.slli(8, 7, 3)        # [5]
    a.add(9, 13, 8)        # [6]
    a.ld(14, 9, 0)         # [7]
    a.xor(10, 10, 14)      # [8]
    a.addi(10, 10, 1)      # [9]
    a.addi(7, 7, 1)        # [10]
    a.jal(0, "loop")       # [11] -28 B
    a.label("after")
    a.add(10, 10, 5)       # [12]
    a.addi(15, 0, 1)       # [13]
    for _ in range(UNROLLED_ROUNDS):
        a.add(10, 10, 5)
        a.xor(10, 10, 15)
        a.addi(5, 5, 7)
        a.addi(15, 15, 3)
    a.addi(11, 0, 0)       # [1278]
    a.ret()                # [1279]
    words = a.assemble()
    assert len(words) == 1280, f"expected 1280 words, got {len(words)}"
    return words


def large1280_python_spec(seed: int, xs: List[int]) -> int:
    acc = 0
    for w in xs:
        acc = ((acc ^ (w & MASK64)) + 1) & MASK64
    acc = (acc + (seed & MASK64)) & MASK64
    k = seed & MASK64
    c = 1
    for _ in range(UNROLLED_ROUNDS):
        acc = ((acc + k) & MASK64) ^ c
        k = (k + 7) & MASK64
        c = (c + 3) & MASK64
    return acc


def build_bulk_1mib_rv64_bytes() -> bytes:
    """Pure, syscall-free RV64IM binary implementing bulk 0..=1 MiB transform + FNV-1a."""
    a = Rv64Asm()
    # a0 (x10) = op, a1 (x11) = in_len
    # Check op == 6 (set_secret_canary)
    a.addi(5, 0, 6)
    a.bne(10, 5, "check_op0")
    a.addi(5, 0, 8)
    a.bne(11, 5, "err_malformed")
    a.li_u32(6, RV_PUBLIC_IN)
    a.ld(7, 6, 0)
    a.li_u32(8, RV_SECRET_BASE)
    a.sd(8, 7, 0)
    a.addi(10, 0, 0)
    a.ret()

    a.label("check_op0")
    a.bne(10, 0, "err_unknown_op")
    # Bounds check: in_len <= 1,048,576 (0x100000)
    a.li_u32(5, MAX_PAYLOAD_BYTES)
    a.bltu(5, 11, "err_over_cap")  # if 1048576 < in_len -> -1

    # FNV-1a 64-bit: h = 0xcbf29ce484222325, prime = 0x00000100000001b3
    a.li_u64(5, 0xCBF29CE484222325)  # x5 = h
    a.li_u64(6, 0x00000100000001B3)  # x6 = prime
    a.li_u32(7, RV_PUBLIC_IN)        # x7 = in_ptr
    a.li_u32(8, RV_PUBLIC_OUT)       # x8 = out_ptr
    a.addi(9, 0, 0)                  # x9 = i

    a.label("loop")
    a.bgeu(9, 11, "done")
    a.lbu(12, 7, 0)                  # x12 = b
    a.xor(5, 5, 12)
    a.mul(5, 5, 6)
    a.andi(13, 9, 0xFF)
    a.xori(13, 13, 0xA5)
    a.xor(12, 12, 13)
    a.sb(8, 12, 0)
    a.addi(7, 7, 1)
    a.addi(8, 8, 1)
    a.addi(9, 9, 1)
    a.j("loop")

    a.label("done")
    a.li_u32(14, RV_EFFECT_DELTA)
    a.sd(14, 5, 0)
    a.addi(15, 0, 8)
    a.slli(15, 15, 24)
    a.or_(10, 15, 11)
    a.ret()

    a.label("err_over_cap")
    a.addi(10, 0, -1)
    a.ret()

    a.label("err_malformed")
    a.addi(10, 0, -2)
    a.ret()

    a.label("err_unknown_op")
    a.addi(10, 0, -3)
    a.ret()

    words = a.assemble()
    assert all((w & 0x7F) != 0x73 for w in words), "guest binary must have ZERO ecall/system words"
    return b"".join(struct.pack("<I", w) for w in words)


def build_resident_kv_65k_rv64_bytes() -> bytes:
    """Pure, syscall-free RV64IM binary implementing O(1) 65,536-key resident KV + checkpoints."""
    a = Rv64Asm()
    # a0 (x10) = op, a1 (x11) = in_len
    # Dispatch op == 1, 2, 3, 4, 6
    a.addi(5, 0, 1)
    a.beq(10, 5, "op_replace")
    a.addi(5, 0, 2)
    a.beq(10, 5, "op_get")
    a.addi(5, 0, 3)
    a.beq(10, 5, "op_export")
    a.addi(5, 0, 4)
    a.beq(10, 5, "op_import")
    a.addi(5, 0, 6)
    a.beq(10, 5, "op_secret")
    a.addi(10, 0, -3)
    a.ret()

    # ------------------------------------------------------------------
    # op == 1: replace_key (O(1) direct-indexed slot update, touches 1 slot!)
    # ------------------------------------------------------------------
    a.label("op_replace")
    a.addi(5, 0, 16)
    a.bne(11, 5, "err_malformed")
    a.li_u32(6, RV_PUBLIC_IN)
    a.ld(12, 6, 0)        # x12 = key
    a.ld(13, 6, 8)        # x13 = val
    a.li_u32(5, MAX_KV_KEYS)
    a.bgeu(12, 5, "err_over_cap")

    a.li_u32(7, RV_RESIDENT_BASE)
    # Default epoch = 1 if zero
    a.ld(14, 7, 16)       # x14 = epoch
    a.bne(14, 0, "rep_epoch_ok")
    a.addi(14, 0, 1)
    a.sd(7, 14, 16)
    a.label("rep_epoch_ok")
    # Default schema = 1 if zero
    a.ld(15, 7, 24)       # x15 = schema
    a.bne(15, 0, "rep_schema_ok")
    a.addi(15, 0, 1)
    a.sd(7, 15, 24)
    a.label("rep_schema_ok")

    # slot_addr = RV_RESIDENT_BASE + 64 + (key << 4)
    a.slli(16, 12, 4)
    a.addi(16, 16, 64)
    a.add(16, 7, 16)      # x16 = slot_addr
    a.ld(17, 16, 0)       # x17 = present
    a.bne(17, 0, "rep_present")
    a.ld(18, 7, 0)        # x18 = occupied
    a.bgeu(18, 5, "err_over_cap")
    a.addi(18, 18, 1)
    a.sd(7, 18, 0)
    a.addi(17, 0, 1)
    a.sd(16, 17, 0)
    a.label("rep_present")
    a.sd(16, 13, 8)       # slot.val = val

    # seq += 1
    a.ld(19, 7, 8)        # x19 = seq
    a.addi(19, 19, 1)
    a.sd(7, 19, 8)

    # Public reply (16 B at RV_PUBLIC_OUT): [seq', touched_slots=1]
    a.li_u32(20, RV_PUBLIC_OUT)
    a.sd(20, 19, 0)
    a.addi(21, 0, 1)
    a.sd(20, 21, 8)

    # Canonical 29-byte delta at RV_EFFECT_DELTA:
    # +0..4: schema(u32), +4..8: epoch(u32), +8..12: seq'(u32), +12: tag=1(u8),
    # +13..21: key(u64 LE byte-by-byte), +21..29: val(u64 LE byte-by-byte)
    a.li_u32(22, RV_EFFECT_DELTA)
    a.sw(22, 15, 0)
    a.sw(22, 14, 4)
    a.sw(22, 19, 8)
    a.addi(21, 0, 1)
    a.sb(22, 21, 12)
    # Write key bytes at +13..+20 (strictly byte-aligned SB!)
    for bidx in range(8):
        if bidx == 0:
            a.sb(22, 12, 13)
        else:
            a.srli(23, 12, 8 * bidx)
            a.sb(22, 23, 13 + bidx)
    # Write val bytes at +21..+28 (strictly byte-aligned SB!)
    for bidx in range(8):
        if bidx == 0:
            a.sb(22, 13, 21)
        else:
            a.srli(23, 13, 8 * bidx)
            a.sb(22, 23, 21 + bidx)

    # Return (29 << 24) | 16
    a.addi(10, 0, 29)
    a.slli(10, 10, 24)
    a.ori(10, 10, 16)
    a.ret()

    # ------------------------------------------------------------------
    # op == 2: get_key
    # ------------------------------------------------------------------
    a.label("op_get")
    a.addi(5, 0, 8)
    a.bne(11, 5, "err_malformed")
    a.li_u32(6, RV_PUBLIC_IN)
    a.ld(12, 6, 0)
    a.li_u32(5, MAX_KV_KEYS)
    a.bgeu(12, 5, "err_over_cap")
    a.li_u32(7, RV_RESIDENT_BASE)
    a.slli(16, 12, 4)
    a.addi(16, 16, 64)
    a.add(16, 7, 16)
    a.ld(17, 16, 0)
    a.ld(18, 16, 8)
    a.li_u32(20, RV_PUBLIC_OUT)
    a.sd(20, 17, 0)
    a.sd(20, 18, 8)
    a.addi(10, 0, 16)
    a.ret()

    # ------------------------------------------------------------------
    # op == 3: export_checkpoint -> RV_CHECKPOINT_BUF
    # ------------------------------------------------------------------
    a.label("op_export")
    a.bne(11, 0, "err_malformed")
    a.li_u32(7, RV_RESIDENT_BASE)
    a.addi(7, 7, 64)       # x7 = slot_ptr
    a.li_u32(8, RV_CHECKPOINT_BUF)
    a.addi(9, 8, 4)        # x9 = out_ptr (4-byte aligned!)
    a.addi(12, 0, 0)       # x12 = k
    a.addi(13, 0, 0)       # x13 = count
    a.li_u32(5, MAX_KV_KEYS)

    a.label("exp_loop")
    a.bgeu(12, 5, "exp_done")
    a.ld(14, 7, 0)         # present
    a.beq(14, 0, "exp_next")
    a.ld(15, 7, 8)         # val
    # Store k (u64 LE as two 4-byte SWs)
    a.sw(9, 12, 0)
    a.srli(16, 12, 32)
    a.sw(9, 16, 4)
    # Store val (u64 LE as two 4-byte SWs)
    a.sw(9, 15, 8)
    a.srli(16, 15, 32)
    a.sw(9, 16, 12)
    a.addi(9, 9, 16)
    a.addi(13, 13, 1)
    a.label("exp_next")
    a.addi(7, 7, 16)
    a.addi(12, 12, 1)
    a.j("exp_loop")

    a.label("exp_done")
    a.sw(8, 13, 0)         # checkpoint[0..4] = count
    a.slli(10, 13, 4)
    a.addi(10, 10, 4)      # return 4 + 16 * count
    a.ret()

    # ------------------------------------------------------------------
    # op == 4: import_checkpoint <- RV_CHECKPOINT_BUF
    # ------------------------------------------------------------------
    a.label("op_import")
    a.addi(5, 0, 4)
    a.bltu(11, 5, "err_malformed")
    a.li_u32(8, RV_CHECKPOINT_BUF)
    a.lwu(13, 8, 0)        # x13 = count
    a.li_u32(5, MAX_KV_KEYS)
    a.bltu(5, 13, "err_over_cap")  # count > 65536 -> -1
    a.slli(14, 13, 4)
    a.addi(14, 14, 4)
    a.bne(11, 14, "err_malformed")

    # Validate strictly ascending keys < 65536 before mutating state
    a.addi(9, 8, 4)        # ptr
    a.addi(12, 0, 0)       # i
    a.addi(15, 0, 0)       # has_prev
    a.addi(16, 0, 0)       # prev_key
    a.label("val_loop")
    a.bgeu(12, 13, "val_ok")
    a.lwu(17, 9, 0)        # key_lo
    a.lwu(18, 9, 4)        # key_hi
    a.slli(18, 18, 32)
    a.or_(17, 17, 18)      # x17 = key
    a.bgeu(17, 5, "err_over_cap")
    a.beq(15, 0, "val_first")
    a.bgeu(16, 17, "err_malformed")  # prev_key >= key -> unsorted or duplicate!
    a.label("val_first")
    a.addi(16, 17, 0)
    a.addi(15, 0, 1)
    a.addi(9, 9, 16)
    a.addi(12, 12, 1)
    a.j("val_loop")

    # Clear all 65,536 slots cleanly (never touches SECRET_BASE)
    a.label("val_ok")
    a.li_u32(7, RV_RESIDENT_BASE)
    a.addi(20, 7, 64)
    a.addi(12, 0, 0)
    a.label("clr_loop")
    a.bgeu(12, 5, "clr_done")
    a.sd(20, 0, 0)
    a.sd(20, 0, 8)
    a.addi(20, 20, 16)
    a.addi(12, 12, 1)
    a.j("clr_loop")

    # Populate validated entries
    a.label("clr_done")
    a.addi(9, 8, 4)
    a.addi(12, 0, 0)
    a.addi(21, 0, 1)       # present = 1
    a.label("pop_loop")
    a.bgeu(12, 13, "pop_done")
    a.lwu(17, 9, 0)        # key_lo (key < 65536 so hi == 0)
    a.lwu(18, 9, 8)        # val_lo
    a.lwu(19, 9, 12)       # val_hi
    a.slli(19, 19, 32)
    a.or_(18, 18, 19)      # x18 = val
    a.slli(20, 17, 4)
    a.addi(20, 20, 64)
    a.add(20, 7, 20)       # slot_addr
    a.sd(20, 21, 0)        # present = 1
    a.sd(20, 18, 8)        # val
    a.addi(9, 9, 16)
    a.addi(12, 12, 1)
    a.j("pop_loop")

    a.label("pop_done")
    a.sd(7, 13, 0)         # occupied = count
    a.sd(7, 0, 8)          # seq = 0
    a.sd(7, 21, 16)        # epoch = 1
    a.sd(7, 21, 24)        # schema = 1
    a.addi(10, 0, 0)
    a.ret()

    # ------------------------------------------------------------------
    # op == 6: set_secret_canary -> RV_SECRET_BASE
    # ------------------------------------------------------------------
    a.label("op_secret")
    a.addi(5, 0, 8)
    a.bne(11, 5, "err_malformed")
    a.li_u32(6, RV_PUBLIC_IN)
    a.ld(12, 6, 0)
    a.li_u32(8, RV_SECRET_BASE)
    a.sd(8, 12, 0)
    a.addi(10, 0, 0)
    a.ret()

    a.label("err_over_cap")
    a.addi(10, 0, -1)
    a.ret()

    a.label("err_malformed")
    a.addi(10, 0, -2)
    a.ret()

    words = a.assemble()
    assert all((w & 0x7F) != 0x73 for w in words), "guest binary must have ZERO ecall/system words"
    return b"".join(struct.pack("<I", w) for w in words)


# ---------------------------------------------------------------------------
# Static ELF64 Builders for qemu-riscv64 (one-shot 1,280w & warm framed WSC1)
# ---------------------------------------------------------------------------
def _make_elf64(entry: int, segments: List[Tuple[int, int, bytes, int]]) -> bytes:
    """Build a minimal static RISC-V ELF64 executable.
    segments: list of (vaddr, flags, file_bytes, memsz) where flags: PF_X=1, PF_W=2, PF_R=4.
    """
    ehdr_size = 64
    phdr_size = 56
    phnum = len(segments)
    file_off = 0x1000
    phdrs = bytearray()
    body = bytearray()
    for vaddr, flags, data, memsz in segments:
        assert len(data) <= memsz
        # QEMU forbids non-writable BSS (p_filesz < p_memsz on non-PF_W segments).
        if (flags & 2) == 0 and len(data) < memsz:
            data = data + b"\x00" * (memsz - len(data))
        filesz = len(data)
        if filesz > 0:
            aligned_off = (file_off + 0xFFF) & ~0xFFF
            pad = aligned_off - file_off
            body += b"\x00" * pad
            file_off = aligned_off
            seg_off = file_off
            body += data
            file_off += filesz
        else:
            seg_off = 0
        phdrs += struct.pack(
            "<IIQQQQQQ",
            1,        # PT_LOAD
            flags,
            seg_off,
            vaddr,
            vaddr,
            filesz,
            memsz,
            0x1000,   # p_align
        )
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        b"\x7fELF\x02\x01\x01" + b"\x00" * 9,  # 64-bit LE ELF
        2,          # ET_EXEC
        243,        # EM_RISCV
        1,          # EV_CURRENT
        entry,
        ehdr_size,  # e_phoff
        0,          # e_shoff
        0,          # e_flags (no RVC, no FP)
        ehdr_size,
        phdr_size,
        phnum,
        0, 0, 0,
    )
    hdr_block = ehdr + phdrs
    assert len(hdr_block) <= 0x1000
    return bytes(hdr_block) + b"\x00" * (0x1000 - len(hdr_block)) + bytes(body)


def build_large1280_elf(guest_bytes: bytes, seed: int, xs: List[int]) -> bytes:
    """Build static RV64IM ELF64 under rv64im_standard_16m (16 MiB RAM, 256 KiB code)."""
    # Build input page bytes
    in_data = b"".join(struct.pack("<Q", w & MASK64) for w in xs)
    # Build trampoline at STD_HALT_ADDR (0x80040000):
    #   +0x000: halt handler (saves x10, x11 into harness[0..16], writes 16 B to stdout, exit_group(0))
    #   +0x100: entry point (sets x1=STD_HALT_ADDR, x2=STD_INIT_SP, x11=seed, x12=len(xs), x13=STD_RAM_BASE, jumps to STD_CODE_BASE)
    h = Rv64Asm()
    # Halt handler at +0x000
    h.li_u32(5, RV_HARNESS_BASE)
    h.sd(5, 10, 0)         # harness[0] = x10 (result)
    h.sd(5, 11, 8)         # harness[8] = x11 (status)
    h.addi(10, 0, 1)       # fd = stdout
    h.addi(11, 5, 0)       # buf = harness
    h.addi(12, 0, 16)      # len = 16
    h.addi(17, 0, 64)      # SYS_write
    h.ecall()
    h.addi(10, 0, 0)       # exit code = 0
    h.addi(17, 0, 94)      # SYS_exit_group
    h.ecall()
    halt_bytes = h.to_bytes()
    assert len(halt_bytes) <= 0x100

    e = Rv64Asm()
    e.li_u32(1, STD_HALT_ADDR)
    e.li_u32(2, STD_INIT_SP)
    e.li_u64(11, seed)
    e.li_u32(12, len(xs))
    e.li_u32(13, STD_RAM_BASE)
    e.li_u32(5, STD_CODE_BASE)
    e.jalr(0, 5, 0)
    entry_bytes = e.to_bytes()

    tramp_page = halt_bytes + b"\x00" * (0x100 - len(halt_bytes)) + entry_bytes
    return _make_elf64(
        entry=STD_HALT_ADDR + 0x100,
        segments=[
            (STD_RAM_BASE, 6, in_data, STD_RAM_SIZE),
            (RV_HARNESS_BASE, 6, b"", 0x1000),
            (STD_CODE_BASE, 5, guest_bytes, max(0x2000, len(guest_bytes))),
            (STD_HALT_ADDR, 5, tramp_page, 0x1000),
        ],
    )


def build_warm_wsc1_rv64_elf(guest_bytes: bytes) -> bytes:
    """Build persistent warm WSC1-framed RV64IM ELF64 under rv64im_bulk_64m.
    Runs the EXACT same WSC1 framing protocol as scale_frame_adapter.wasm while keeping
    the 64 MiB resident guest RAM warm across all 1,000+ updates!"""
    t = Rv64Asm()
    # Scratch at RV_HARNESS_BASE:
    #   +0x00: req header (16 B: magic, op, in_len, flags)
    #   +0x20: resp header (16 B: magic, status, out_len, delta_len)
    # Callee-saved regs used by trampoline (guest never uses s0..s11):
    #   s2 (x18) = RV_HARNESS_BASE
    #   s3 (x19) = op
    #   s4 (x20) = in_len
    #   s5 (x21) = packed / out_len
    #   s6 (x22) = delta_len
    #   s7 (x23) = RV_CODE_BASE

    # Entry at RV_TRAMP_BASE
    t.li_u32(2, RV_INIT_SP)
    t.li_u32(18, RV_HARNESS_BASE)
    t.li_u32(23, RV_CODE_BASE)

    t.label("frame_loop")
    # read_exact(s2 + 0, 16) -> a0: 1=ok, 0=clean EOF, -1=err
    t.addi(10, 18, 0)
    t.addi(11, 0, 16)
    t.jal(1, "read_exact")
    t.beq(10, 0, "clean_exit")
    t.blt(10, 0, "err_exit2")

    # Check magic == WSC1_MAGIC
    t.lwu(5, 18, 0)
    t.li_u32(6, WSC1_MAGIC)
    t.bne(5, 6, "err_exit3")

    t.lwu(19, 18, 4)        # s3 = op
    t.lwu(20, 18, 8)        # s4 = in_len

    # Bounds check: in_len <= 2 MiB (2,097,152)
    t.li_u32(6, 2_097_152)
    t.bltu(6, 20, "err_exit4")

    # Destination buffer: op == 4 -> CHECKPOINT_BUF, else -> PUBLIC_IN
    t.addi(5, 0, 4)
    t.beq(19, 5, "dst_cp")
    t.li_u32(10, RV_PUBLIC_IN)
    t.j("do_read_body")
    t.label("dst_cp")
    t.li_u32(10, RV_CHECKPOINT_BUF)

    t.label("do_read_body")
    t.beq(20, 0, "call_guest")
    t.addi(11, 20, 0)
    t.jal(1, "read_exact")
    t.addi(5, 0, 1)
    t.bne(10, 5, "err_exit5")

    # Call pure RV64IM guest at RV_CODE_BASE with a0=op, a1=in_len
    t.label("call_guest")
    # Save s2..s7 across guest call on stack (just in case guest uses x18..x23!)
    t.addi(2, 2, -64)
    t.sd(2, 18, 0)
    t.sd(2, 19, 8)
    t.sd(2, 20, 16)
    t.sd(2, 23, 24)
    t.addi(10, 19, 0)       # a0 = op
    t.addi(11, 20, 0)       # a1 = in_len
    t.jalr(1, 23, 0)        # call guest!
    t.ld(18, 2, 0)
    t.ld(19, 2, 8)
    t.ld(20, 2, 16)
    t.ld(23, 2, 24)
    t.addi(2, 2, 64)

    # Check if a0 < 0 (error status)
    t.bge(10, 0, "guest_ok")
    t.li_u32(6, WSC1_MAGIC)
    t.sw(18, 6, 0x20)
    t.sw(18, 10, 0x24)      # status < 0
    t.sw(18, 0, 0x28)       # out_len = 0
    t.sw(18, 0, 0x2C)       # delta_len = 0
    t.addi(10, 18, 0x20)
    t.addi(11, 0, 16)
    t.jal(1, "write_exact")
    t.addi(5, 0, 1)
    t.bne(10, 5, "err_exit6")
    t.j("frame_loop")

    t.label("guest_ok")
    # Reject ANY non-zero upper 32 bits in 64-bit a0 (blocks RV_SECRET_BASE dump via high delta_len!)
    t.srli(6, 10, 32)
    t.bne(6, 0, "err_exit7")
    # Unpack out_len = a0 & 0x00FFFFFF, delta_len = a0 >> 24
    t.li_u32(6, 0x00FFFFFF)
    t.and_(21, 10, 6)       # s5 = out_len
    t.srli(22, 10, 24)      # s6 = delta_len
    # Enforce strict bounds matching scale_frame_adapter.wat:124-126 BEFORE writing any header/body:
    #   out_len <= 2_097_152 (0x0020_0000) AND delta_len <= 64
    t.li_u32(6, 2_097_152)
    t.bltu(6, 21, "err_exit7")   # if 2_097_152 < out_len -> exit(7)
    t.addi(6, 0, 64)
    t.bltu(6, 22, "err_exit7")   # if 64 < delta_len -> exit(7)

    # Write 16-byte response header
    t.li_u32(6, WSC1_MAGIC)
    t.sw(18, 6, 0x20)
    t.sw(18, 0, 0x24)       # status = 0
    t.sw(18, 21, 0x28)      # out_len
    t.sw(18, 22, 0x2C)      # delta_len
    t.addi(10, 18, 0x20)
    t.addi(11, 0, 16)
    t.jal(1, "write_exact")
    t.addi(5, 0, 1)
    t.bne(10, 5, "err_exit8")

    # Write out_len bytes (from CHECKPOINT_BUF if op == 3, else PUBLIC_OUT)
    t.beq(21, 0, "write_delta")
    t.addi(5, 0, 3)
    t.beq(19, 5, "src_cp")
    t.li_u32(10, RV_PUBLIC_OUT)
    t.j("do_write_out")
    t.label("src_cp")
    t.li_u32(10, RV_CHECKPOINT_BUF)
    t.label("do_write_out")
    t.addi(11, 21, 0)
    t.jal(1, "write_exact")
    t.addi(5, 0, 1)
    t.bne(10, 5, "err_exit9")

    # Write delta_len bytes from RV_EFFECT_DELTA
    t.label("write_delta")
    t.beq(22, 0, "frame_loop")
    t.li_u32(10, RV_EFFECT_DELTA)
    t.addi(11, 22, 0)
    t.jal(1, "write_exact")
    t.addi(5, 0, 1)
    t.bne(10, 5, "err_exit10")
    t.j("frame_loop")

    # ------------------------------------------------------------------
    # Helper: read_exact(a0=dst, a1=len) -> a0 (1=ok, 0=clean EOF, -1=err)
    # ------------------------------------------------------------------
    t.label("read_exact")
    t.addi(24, 10, 0)       # dst
    t.addi(25, 11, 0)       # len
    t.addi(26, 0, 0)        # got
    t.beq(25, 0, "re_ok")
    t.label("re_loop")
    t.bgeu(26, 25, "re_ok")
    t.addi(10, 0, 0)        # fd = stdin
    t.add(11, 24, 26)       # buf = dst + got
    t.sub(12, 25, 26)       # cnt = len - got
    t.addi(17, 0, 63)       # SYS_read
    t.ecall()
    t.blt(10, 0, "re_err")
    t.bne(10, 0, "re_adv")
    t.beq(26, 0, "re_eof")
    t.j("re_err")
    t.label("re_adv")
    t.add(26, 26, 10)
    t.j("re_loop")
    t.label("re_ok")
    t.addi(10, 0, 1)
    t.ret()
    t.label("re_eof")
    t.addi(10, 0, 0)
    t.ret()
    t.label("re_err")
    t.addi(10, 0, -1)
    t.ret()

    # ------------------------------------------------------------------
    # Helper: write_exact(a0=src, a1=len) -> a0 (1=ok, -1=err)
    # ------------------------------------------------------------------
    t.label("write_exact")
    t.addi(24, 10, 0)       # src
    t.addi(25, 11, 0)       # len
    t.addi(26, 0, 0)        # sent
    t.beq(25, 0, "we_ok")
    t.label("we_loop")
    t.bgeu(26, 25, "we_ok")
    t.addi(10, 0, 1)        # fd = stdout
    t.add(11, 24, 26)       # buf = src + sent
    t.sub(12, 25, 26)       # cnt = len - sent
    t.addi(17, 0, 64)       # SYS_write
    t.ecall()
    t.bge(0, 10, "we_err")  # if n <= 0 -> err
    t.add(26, 26, 10)
    t.j("we_loop")
    t.label("we_ok")
    t.addi(10, 0, 1)
    t.ret()
    t.label("we_err")
    t.addi(10, 0, -1)
    t.ret()

    # Exits
    t.label("clean_exit")
    t.addi(10, 0, 0)
    t.addi(17, 0, 94)
    t.ecall()
    for code in (2, 3, 4, 5, 6, 7, 8, 9, 10):
        t.label(f"err_exit{code}")
        t.addi(10, 0, code)
        t.addi(17, 0, 94)
        t.ecall()

    tramp_bytes = t.to_bytes()
    return _make_elf64(
        entry=RV_TRAMP_BASE,
        segments=[
            (RV_RAM_BASE, 6, b"", RV_RAM_SIZE),
            (RV_HARNESS_BASE, 6, b"", 0x1000),
            (RV_CODE_BASE, 5, guest_bytes, max(0x2000, len(guest_bytes))),
            (RV_TRAMP_BASE, 5, tramp_bytes, max(0x1000, len(tramp_bytes))),
        ],
    )


def build_hostile_rv64_guest_bytes() -> bytes:
    """Adversarial pure RV64IM guest stub attempting RV_SECRET_BASE & RV_PUBLIC_OUT OOB dumps:
    - op == 6   : plants 8-byte secret canary in RV_SECRET_BASE and returns 0.
    - op == 100 : returns a0 = (0x0208_0008 << 24) (attempts to dump RV_SECRET_BASE via huge delta_len).
    - op == 101 : returns a0 = 0x00FFFFFF (attempts to overrun RV_PUBLIC_OUT).
    - op == 102 : returns a0 = (65 << 24) (exact delta_len > 64 boundary).
    - op == 103 : returns a0 = 2_097_153 (exact out_len > 2 MiB boundary).
    """
    a = Rv64Asm()
    a.addi(5, 0, 6)
    a.beq(10, 5, "op_secret")
    a.addi(5, 0, 100)
    a.beq(10, 5, "op_dump_secret")
    a.addi(5, 0, 101)
    a.beq(10, 5, "op_overrun_out")
    a.addi(5, 0, 102)
    a.beq(10, 5, "op_delta_65")
    a.addi(5, 0, 103)
    a.beq(10, 5, "op_out_2m_plus_1")
    a.addi(10, 0, -3)
    a.ret()

    a.label("op_secret")
    a.li_u32(6, RV_PUBLIC_IN)
    a.ld(7, 6, 0)
    a.li_u32(8, RV_SECRET_BASE)
    a.sd(8, 7, 0)
    a.addi(10, 0, 0)
    a.ret()

    a.label("op_dump_secret")
    a.li_u64(10, 0x0208_0008 << 24)
    a.ret()

    a.label("op_overrun_out")
    a.li_u32(10, 0x00FFFFFF)
    a.ret()

    a.label("op_delta_65")
    a.li_u64(10, 65 << 24)
    a.ret()

    a.label("op_out_2m_plus_1")
    a.li_u32(10, 2_097_153)
    a.ret()

    words = a.assemble()
    assert all((w & 0x7F) != 0x73 for w in words), "hostile guest must have ZERO ecall words"
    return b"".join(struct.pack("<I", w) for w in words)


# ---------------------------------------------------------------------------
# Persistent Warm WSC1 Client (shared by BOTH Wasmtime AND QEMU-RV64!)
# ---------------------------------------------------------------------------
class WarmWsc1Client:
    """Drives ONE persistent sandboxed guest process over stdin/stdout WSC1 frames."""

    def __init__(self, proc: subprocess.Popen[bytes], keep_alive_file: Any = None) -> None:
        self.proc = proc
        self._keep_alive_file = keep_alive_file

    def _read_exact(self, n: int) -> bytes:
        assert self.proc.stdout is not None
        chunks = bytearray()
        while len(chunks) < n:
            chunk = self.proc.stdout.read(n - len(chunks))
            if not chunk:
                err = self.proc.stderr.read().decode(errors="replace") if self.proc.stderr else ""
                raise RuntimeError(f"unexpected EOF reading {n} bytes (got {len(chunks)}); stderr={err}")
            chunks += chunk
        return bytes(chunks)

    def call(self, op: int, payload: bytes = b"") -> Tuple[int, bytes, bytes, int, int, float]:
        """Send one WSC1 request and return (status, out_bytes, delta_bytes, req_wire_bytes, resp_wire_bytes, elapsed_us)."""
        assert self.proc.stdin is not None
        req_hdr = struct.pack("<IIII", WSC1_MAGIC, op, len(payload), 0)
        req_bytes = len(req_hdr) + len(payload)
        t0 = time.perf_counter_ns()
        self.proc.stdin.write(req_hdr)
        if payload:
            self.proc.stdin.write(payload)
        self.proc.stdin.flush()

        resp_hdr = self._read_exact(16)
        magic, status, out_len, delta_len = struct.unpack("<IiII", resp_hdr)
        if magic != WSC1_MAGIC:
            raise RuntimeError(f"bad WSC1 response magic: {hex(magic)}")
        out_bytes = self._read_exact(out_len) if out_len > 0 else b""
        delta_bytes = self._read_exact(delta_len) if delta_len > 0 else b""
        elapsed_us = (time.perf_counter_ns() - t0) / 1000.0
        resp_bytes = 16 + out_len + delta_len
        return status, out_bytes, delta_bytes, req_bytes, resp_bytes, elapsed_us

    def close(self) -> int:
        if self.proc.stdin:
            try:
                self.proc.stdin.close()
            except Exception:
                pass
        rc = self.proc.wait(timeout=30)
        if self._keep_alive_file is not None:
            self._keep_alive_file.close()
        return rc


def spawn_warm_wasmtime(app_wasm: Path, adapter_wasm: Path) -> WarmWsc1Client:
    """Launch ONE persistent sandboxed `bwrap + seccomp + wasmtime --preload` guest."""
    wasmtime = shutil.which("wasmtime")
    if not wasmtime:
        raise RuntimeError("wasmtime not found on PATH")
    bpf_bytes = build_wasmtime_seccomp_bpf()
    bpf_file = tempfile.TemporaryFile()
    bpf_file.write(bpf_bytes)
    bpf_file.flush()
    bpf_file.seek(0)
    fd = bpf_file.fileno()
    ro_binds = [
        (wasmtime, "/wasmtime_bin"),
        (str(app_wasm.resolve()), "/app.wasm"),
        (str(adapter_wasm.resolve()), "/adapter.wasm"),
    ]
    inner = [
        "/wasmtime_bin", "run",
        "-C", "cache=n",
        "-C", "parallel-compilation=n",
        "-W", "simd=n",
        "-W", "relaxed-simd=n",
        "-W", "threads=n",
        "-W", "shared-memory=n",
        "--preload", "app=/app.wasm",
        "/adapter.wasm",
    ]
    cmd = make_bwrap_cmd(inner, ro_binds, seccomp_fd=fd)
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        pass_fds=(fd,),
    )
    return WarmWsc1Client(proc, keep_alive_file=bpf_file)


def spawn_warm_qemu_rv64(elf_path: Path) -> WarmWsc1Client:
    """Launch ONE persistent sandboxed `bwrap + seccomp-bpf + qemu-riscv64` guest."""
    qemu = shutil.which("qemu-riscv64")
    if not qemu:
        raise RuntimeError("qemu-riscv64 not found on PATH")
    bpf_bytes = build_qemu_seccomp_bpf()
    bpf_file = tempfile.TemporaryFile()
    bpf_file.write(bpf_bytes)
    bpf_file.flush()
    bpf_file.seek(0)
    fd = bpf_file.fileno()
    ro_binds = [
        (qemu, "/qemu_bin"),
        (str(elf_path.resolve()), "/guest.elf"),
    ]
    inner = [
        "/qemu_bin",
        "-cpu", "rv64,c=false,f=false,d=false,zfa=false,zbb=false",
        "/guest.elf",
    ]
    cmd = make_bwrap_cmd(inner, ro_binds, seccomp_fd=fd)
    proc = subprocess.Popen(
        cmd,
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        pass_fds=(fd,),
    )
    return WarmWsc1Client(proc, keep_alive_file=bpf_file)


# ---------------------------------------------------------------------------
# Independent Static O(1) Loop-Freedom & Bounded-Work Verifiers (Wasm & RV64)
# ---------------------------------------------------------------------------
def verify_wasm_op1_loop_free(wasm_path: Path) -> Dict[str, Any]:
    """Independently disassemble `resident_kv_65k.wasm` via `wasm-objdump -d` and
    prove the `op == 1` hot path is strictly loop-free, call-free, bulk-memory-free,
    and executes a constant O(1) number of Wasm instructions regardless of map size N."""
    objdump = shutil.which("wasm-objdump")
    if not objdump:
        raise RuntimeError("wasm-objdump not found on PATH")
    r = subprocess.run([objdump, "-d", str(wasm_path)], capture_output=True, text=True, timeout=30)
    assert r.returncode == 0, f"wasm-objdump failed: {r.stderr}"

    insns: List[str] = []
    in_handle_op = False
    for line in r.stdout.splitlines():
        if "<handle_op>:" in line:
            in_handle_op = True
            continue
        if in_handle_op and "func[" in line:
            break
        if not in_handle_op or "|" not in line:
            continue
        op_part = line.split("|", 1)[1].strip()
        if not op_part or op_part.startswith("local["):
            continue
        insns.append(op_part)

    # Locate the exact `op == 1` top-level dispatch guard: local.get 0 / i32.const 1 / i32.eq / if
    start_idx = None
    for i in range(len(insns) - 3):
        if (
            insns[i] == "local.get 0"
            and insns[i + 1] == "i32.const 1"
            and insns[i + 2] == "i32.eq"
            and insns[i + 3].startswith("if")
        ):
            start_idx = i + 3
            break
    assert start_idx is not None, "could not locate op == 1 dispatch guard in handle_op disassembly"

    depth = 0
    op1_body: List[str] = []
    for ins in insns[start_idx:]:
        op1_body.append(ins)
        mnem = ins.split()[0]
        if mnem in ("block", "loop", "if"):
            depth += 1
        elif mnem == "end":
            depth -= 1
            if depth == 0:
                break
    assert depth == 0 and len(op1_body) >= 10, f"failed to bracket op == 1 block (depth={depth})"
    assert op1_body[-2] == "return", f"op == 1 block must terminate with `return`, got {op1_body[-2]!r}"

    forbidden_ops = {"loop", "call", "call_indirect", "br", "br_if", "br_table", "memory.copy", "memory.fill"}
    found_forbidden = [ins for ins in op1_body if ins.split()[0] in forbidden_ops]
    assert not found_forbidden, f"non-O(1) control/bulk op in Wasm op==1 path: {found_forbidden}"

    store_ops = [ins for ins in op1_body if ".store" in ins.split()[0]]
    total_op1_insns = 3 + len(op1_body)  # 3 dispatch ops + body
    assert total_op1_insns <= 160, f"unexpectedly large Wasm op==1 static instruction count: {total_op1_insns}"
    return {
        "wasm_file": wasm_path.name,
        "op1_static_instr_count": total_op1_insns,
        "op1_store_instr_count": len(store_ops),
        "op1_loop_count": 0,
        "op1_call_count": 0,
        "op1_branch_count": 0,
        "op1_bulk_mem_ops": 0,
        "strictly_O1_loop_free": True,
    }


def _rv64_decode_b_imm(w: int) -> int:
    imm = (
        (((w >> 31) & 1) << 12)
        | (((w >> 7) & 1) << 11)
        | (((w >> 25) & 0x3F) << 5)
        | (((w >> 8) & 0xF) << 1)
    )
    return imm - (1 << 13) if (imm & (1 << 12)) else imm


def _rv64_decode_j_imm(w: int) -> int:
    imm = (
        (((w >> 31) & 1) << 20)
        | (((w >> 12) & 0xFF) << 12)
        | (((w >> 20) & 1) << 11)
        | (((w >> 21) & 0x3FF) << 1)
    )
    return imm - (1 << 21) if (imm & (1 << 20)) else imm


def verify_rv64_op1_loop_free(bin_path: Path) -> Dict[str, Any]:
    """Directly decode raw 32-bit RV64IM words from `resident_kv_65k_rv64.bin` and
    prove the entire reachable CFG of `op == 1` is a strictly forward DAG (zero back-edges,
    zero loops, zero calls/indirect jumps other than `ret`, zero `ecall`) with constant
    bounded dynamic instruction count independent of occupied key count N."""
    raw = bin_path.read_bytes()
    assert len(raw) % 4 == 0 and len(raw) >= 8
    words = [struct.unpack_from("<I", raw, i)[0] for i in range(0, len(raw), 4)]

    # Verify entry dispatch: [0] addi x5, x0, 1; [1] beq x10, x5, op_replace
    w0, w1 = words[0], words[1]
    assert (w0 & 0x7F) == 0x13 and ((w0 >> 7) & 0x1F) == 5 and ((w0 >> 15) & 0x1F) == 0 and ((w0 >> 20) & 0xFFF) == 1, (
        f"unexpected RV64 dispatch word[0]: {hex(w0)}"
    )
    assert (w1 & 0x7F) == 0x63 and ((w1 >> 12) & 7) == 0 and ((w1 >> 15) & 0x1F) == 10 and ((w1 >> 20) & 0x1F) == 5, (
        f"unexpected RV64 dispatch word[1]: {hex(w1)}"
    )
    b_off = _rv64_decode_b_imm(w1)
    assert b_off > 0 and b_off % 4 == 0
    op1_entry = 1 + (b_off // 4)

    # Walk full reachable CFG from op1_entry, asserting strictly forward edges (pc' > pc)
    adj: Dict[int, List[int]] = {}
    stack = [op1_entry]
    ret_pcs: List[int] = []
    store_pcs: List[int] = []
    while stack:
        pc = stack.pop()
        if pc in adj:
            continue
        assert 0 <= pc < len(words), f"RV64 op==1 CFG escaped binary at word {pc}"
        w = words[pc]
        op = w & 0x7F
        assert op != 0x73, f"forbidden ECALL/SYSTEM word in RV64 op==1 at pc={pc}"
        if w == 0x00008067:  # JALR x0, x1, 0 (ret)
            adj[pc] = []
            ret_pcs.append(pc)
            continue
        assert op != 0x67, f"forbidden indirect JALR in RV64 op==1 at pc={pc}: {hex(w)}"
        if op == 0x23:
            store_pcs.append(pc)
        if op == 0x63:  # B-type branch
            off = _rv64_decode_b_imm(w)
            assert off % 4 == 0
            tgt = pc + (off // 4)
            assert tgt > pc, f"back-edge/loop detected in RV64 op==1 B-branch at pc={pc} -> {tgt}"
            succs = [pc + 1, tgt]
        elif op == 0x6F:  # JAL
            rd = (w >> 7) & 0x1F
            assert rd == 0, f"forbidden JAL call (rd={rd}) in RV64 op==1 at pc={pc}"
            off = _rv64_decode_j_imm(w)
            assert off % 4 == 0
            tgt = pc + (off // 4)
            assert tgt > pc, f"back-edge/loop detected in RV64 op==1 JAL at pc={pc} -> {tgt}"
            succs = [tgt]
        else:
            succs = [pc + 1]
        adj[pc] = succs
        for s in succs:
            if s not in adj:
                stack.append(s)

    assert len(ret_pcs) >= 1, "RV64 op==1 CFG has no ret exit"
    # Strictly forward edges guarantee topological order == descending PC for DP longest path!
    longest_from: Dict[int, int] = {}
    for pc in sorted(adj.keys(), reverse=True):
        succs = adj[pc]
        longest_from[pc] = 1 + (max(longest_from[s] for s in succs) if succs else 0)
    max_dynamic_instrs = 2 + longest_from[op1_entry]  # +2 for dispatch words [0..1]
    assert max_dynamic_instrs <= 140, f"RV64 op==1 max dynamic instruction bound too high: {max_dynamic_instrs}"
    return {
        "rv64_file": bin_path.name,
        "op1_entry_word": op1_entry,
        "op1_reachable_words": len(adj),
        "op1_max_dynamic_instrs": max_dynamic_instrs,
        "op1_store_instrs": len(store_pcs),
        "op1_backedges": 0,
        "strictly_O1_dag": True,
    }


# ---------------------------------------------------------------------------
# Golden Reference Models (Bulk 1 MiB & Canonical KV Checkpoint/Delta)
# ---------------------------------------------------------------------------
def golden_bulk_1mib(payload: bytes) -> Tuple[bytes, int]:
    h = 0xCBF29CE484222325
    prime = 0x00000100000001B3
    out = bytearray(len(payload))
    for i, b in enumerate(payload):
        h = ((h ^ b) * prime) & MASK64
        out[i] = b ^ ((i & 0xFF) ^ 0xA5)
    return bytes(out), h


def encode_canonical_checkpoint(kv: Dict[int, int]) -> bytes:
    items = sorted(kv.items())
    buf = bytearray(4 + 16 * len(items))
    struct.pack_into("<I", buf, 0, len(items))
    off = 4
    for k, v in items:
        struct.pack_into("<QQ", buf, off, k, v)
        off += 16
    return bytes(buf)


def decode_canonical_delta(raw: bytes) -> Tuple[int, int, int, int, int, int]:
    assert len(raw) == 29, f"expected 29-byte canonical delta, got {len(raw)}"
    schema, epoch, seq, tag, key, val = struct.unpack("<IIIBQQ", raw)
    return schema, epoch, seq, tag, key, val


def percentile(vals: List[float], p: float) -> float:
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int((p / 100.0) * len(s))))
    return s[idx]


# ---------------------------------------------------------------------------
# Fixture Generator
# ---------------------------------------------------------------------------
def generate_fixtures() -> None:
    """Deterministically generate all RV64IM `.bin` and Wasm `.wasm` fixtures."""
    SCALE_DIR.mkdir(parents=True, exist_ok=True)
    # 1. rv64_large_1280w.bin
    w1280 = build_rv64_large_1280w_words()
    (SCALE_DIR / "rv64_large_1280w.bin").write_bytes(b"".join(struct.pack("<I", w) for w in w1280))
    # 2. bulk_1mib_rv64.bin
    (SCALE_DIR / "bulk_1mib_rv64.bin").write_bytes(build_bulk_1mib_rv64_bytes())
    # 3. resident_kv_65k_rv64.bin
    (SCALE_DIR / "resident_kv_65k_rv64.bin").write_bytes(build_resident_kv_65k_rv64_bytes())
    # 4. Compile .wat -> .wasm
    for stem in ("bulk_1mib", "resident_kv_65k", "scale_frame_adapter"):
        wat_p = SCALE_DIR / f"{stem}.wat"
        wasm_p = SCALE_DIR / f"{stem}.wasm"
        r = subprocess.run(["wat2wasm", str(wat_p), "-o", str(wasm_p)], capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError(f"wat2wasm failed for {wat_p}: {r.stderr}")
    print("Generated all scale RV64IM and Wasm fixtures cleanly.")


# ---------------------------------------------------------------------------
# Stage 1: Lean Dynamic Axiom Audit + Bit-Exact RV64 & Wasm Parity
# ---------------------------------------------------------------------------
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|axiom|native_decide|bv_decide|unsafe|partial|implemented_by|Float)\b"
)


def run_stage1_lean_and_binary_parity() -> Dict[str, Any]:
    print("=== Stage 1: Lean Dynamic Axiom Audit & Binary Parity ===")
    lean_path = SCALE_DIR / "ScaleProfileProof.lean"
    src = lean_path.read_text(encoding="utf-8")
    # Strip Lean comments before scanning for forbidden tokens
    stripped = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    bad = FORBIDDEN_LEAN_RE.findall(stripped)
    assert not bad, f"Forbidden tokens found in ScaleProfileProof.lean: {bad}"

    # Dynamically elaborate ScaleProfileProof.lean and inspect EVERY theorem in WrelaScale
    # using Lean.collectAxioms + dump exact large1280ProgWords!
    with tempfile.TemporaryDirectory(prefix="wrela_scale_lean_audit_") as td:
        td_p = Path(td)
        audit_lean = td_p / "AuditScale.lean"
        audit_lean.write_text(
            "import Lean\n"
            + src
            + """

section DynamicAxiomAudit
open Lean Lean.Elab.Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut theoremCount : Nat := 0
  let mut violations : List String := []
  for (nm, ci) in env.constants.map₂.toList do
    if nm.toString.startsWith "WrelaScale." then
      match ci with
      | .thmInfo _ =>
        theoremCount := theoremCount + 1
        let axs ← collectAxioms nm
        for ax in axs do
          if !(allowed.contains ax) then
            violations := violations ++ [s!"{nm}: forbidden axiom {ax}"]
      | _ => pure ()
  let wordsDec := String.intercalate "," (WrelaScale.large1280ProgWords.map (fun w => toString w.toNat))
  IO.println s!"AUDIT_THEOREMS={theoremCount}"
  IO.println s!"AUDIT_VIOLATIONS={violations.length}"
  for v in violations do
    IO.println s!"VIOLATION: {v}"
  IO.println s!"LARGE1280_WORDS={wordsDec}"
end DynamicAxiomAudit
""",
            encoding="utf-8",
        )
        r = subprocess.run(
            ["lake", "env", "lean", str(audit_lean)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            timeout=180,
        )
        if r.returncode != 0:
            raise RuntimeError(f"Lean dynamic axiom audit failed:\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}")
        combined_lean_out = r.stdout + "\n" + r.stderr
        if re.search(r"(?m)^warning:", combined_lean_out):
            raise RuntimeError(f"Lean emitted warning(s) during ScaleProfileProof.lean audit:\n{combined_lean_out}")

    thm_count = 0
    violations = -1
    lean_words: List[int] = []
    for line in r.stdout.splitlines():
        if line.startswith("AUDIT_THEOREMS="):
            thm_count = int(line.split("=", 1)[1])
        elif line.startswith("AUDIT_VIOLATIONS="):
            violations = int(line.split("=", 1)[1])
        elif line.startswith("LARGE1280_WORDS="):
            lean_words = [int(x) for x in line.split("=", 1)[1].split(",") if x]

    assert thm_count >= 180, f"expected >=180 theorems in WrelaScale, got {thm_count}"
    assert violations == 0, f"axiom audit found violations:\n{r.stdout}"
    assert len(lean_words) == 1280, f"expected 1280 Lean words, got {len(lean_words)}"

    # Verify bit-exact parity of ALL 3 RV64IM binaries
    lean_1280_bytes = b"".join(struct.pack("<I", w) for w in lean_words)
    disk_1280_bytes = (SCALE_DIR / "rv64_large_1280w.bin").read_bytes()
    py_1280_bytes = b"".join(struct.pack("<I", w) for w in build_rv64_large_1280w_words())
    assert disk_1280_bytes == lean_1280_bytes == py_1280_bytes, "rv64_large_1280w.bin mismatch vs Lean!"

    disk_bulk_rv = (SCALE_DIR / "bulk_1mib_rv64.bin").read_bytes()
    assert disk_bulk_rv == build_bulk_1mib_rv64_bytes(), "bulk_1mib_rv64.bin mismatch vs generator!"
    disk_kv_rv = (SCALE_DIR / "resident_kv_65k_rv64.bin").read_bytes()
    assert disk_kv_rv == build_resident_kv_65k_rv64_bytes(), "resident_kv_65k_rv64.bin mismatch vs generator!"

    # Verify wat2wasm byte-exact parity for ALL 3 Wasm binaries
    wasm_digests: Dict[str, str] = {}
    with tempfile.TemporaryDirectory(prefix="wrela_scale_wat_check_") as td:
        for stem in ("bulk_1mib", "resident_kv_65k", "scale_frame_adapter"):
            wat_p = SCALE_DIR / f"{stem}.wat"
            wasm_p = SCALE_DIR / f"{stem}.wasm"
            tmp_wasm = Path(td) / f"{stem}.wasm"
            rc = subprocess.run(["wat2wasm", str(wat_p), "-o", str(tmp_wasm)], capture_output=True, text=True)
            assert rc.returncode == 0, f"wat2wasm failed on {wat_p}: {rc.stderr}"
            assert wasm_p.read_bytes() == tmp_wasm.read_bytes(), f"{stem}.wasm differs from wat2wasm({stem}.wat)!"
            wasm_digests[f"{stem}.wasm"] = sha256_bytes(wasm_p.read_bytes())

    rv_digests = {
        "rv64_large_1280w.bin": sha256_bytes(disk_1280_bytes),
        "bulk_1mib_rv64.bin": sha256_bytes(disk_bulk_rv),
        "resident_kv_65k_rv64.bin": sha256_bytes(disk_kv_rv),
    }
    print(f"  PASS  Dynamic Lean.collectAxioms: {thm_count} theorems, 0 warnings, 0 violations (strictly {{propext, Quot.sound, Classical.choice}})")
    print(f"  PASS  Bit-exact RV64IM parity (rv64_large_1280w.bin == Lean large1280ProgWords: 1,280 words / 5,120 B)")
    print(f"  PASS  Bit-exact wat2wasm parity across all 3 .wat/.wasm modules")
    return {
        "evidence_kind": "lean_checked_witness",
        "theorem_count": thm_count,
        "lean_warnings": 0,
        "axiom_violations": violations,
        "allowed_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "rv64_digests": rv_digests,
        "wasm_digests": wasm_digests,
    }


# ---------------------------------------------------------------------------
# Stage 2: Tier 2A + Tier 0A Canonical Spec Verification
# ---------------------------------------------------------------------------
def run_stage2_canonical_specs() -> Dict[str, Any]:
    print("=== Stage 2: Tier 2A & Tier 0A Canonical Spec Verification ===")
    wrela = REPO_ROOT / "target/release/wrela"
    wrela_admit = REPO_ROOT / "target/release/wrela-admit"
    if not wrela.is_file() or not wrela_admit.is_file():
        raise RuntimeError(
            f"Missing release binaries ({wrela}, {wrela_admit}); build with "
            "`bash scripts/run_guarded.sh cargo build --release -p wrela-cli -p wrela-admit`"
        )

    results: Dict[str, Any] = {}
    specs = [
        ("bulk_frame", REPO_ROOT / "specs/scale/bulk_frame.wrela"),
        ("resident_kv_scale", REPO_ROOT / "specs/scale/resident_kv_scale.wrela"),
    ]
    # Use tiny valid RV64IM RET word purely for `wrela emit-challenge`
    tiny_ret = struct.pack("<I", 0x00008067)

    with tempfile.TemporaryDirectory(prefix="wrela_scale_canon_") as td:
        td_p = Path(td)
        tiny_bin = td_p / "tiny.bin"
        tiny_bin.write_bytes(tiny_ret)

        for name, spec_p in specs:
            # 1. Tier 2A `wrela check-spec --json`
            p_chk = subprocess.run(
                [str(wrela), "check-spec", str(spec_p), "--root", str(REPO_ROOT), "--json"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            assert p_chk.returncode == 0, f"wrela check-spec failed for {name}: {p_chk.stderr}"
            meta = json.loads(p_chk.stdout)
            assert meta["spec_version"] == "canonical", f"unexpected spec_version: {meta['spec_version']!r}"
            assert meta["source_authority"] == "canonical_only"
            assert meta["checker_version"] == 1
            assert meta["tlv_version"] == 1

            # 2. Tier 2A `wrela expand --json` + idempotence check + TLV extraction
            exp1 = td_p / f"exp1_{name}"
            exp2 = td_p / f"exp2_{name}"
            p_exp1 = subprocess.run(
                [str(wrela), "expand", str(spec_p), "--out-dir", str(exp1), "--root", str(REPO_ROOT), "--json"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            assert p_exp1.returncode == 0, f"wrela expand failed for {name}: {p_exp1.stderr}"
            exp_meta = json.loads(p_exp1.stdout)
            assert exp_meta["behavior_id"] == meta["behavior_id"]
            assert exp_meta["deploy_id"] == meta["deploy_id"]

            p_exp2 = subprocess.run(
                [str(wrela), "expand", str(exp1 / "canonical.wrela"), "--out-dir", str(exp2), "--root", str(REPO_ROOT), "--json"],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            assert p_exp2.returncode == 0, f"wrela expand (2nd pass) failed for {name}: {p_exp2.stderr}"
            assert (exp1 / "canonical.wrela").read_bytes() == (exp2 / "canonical.wrela").read_bytes()
            assert (exp1 / "behavior.tlv").read_bytes() == (exp2 / "behavior.tlv").read_bytes()
            assert (exp1 / "deploy.tlv").read_bytes() == (exp2 / "deploy.tlv").read_bytes()

            beh_tlv = exp1 / "behavior.tlv"
            dep_tlv = exp1 / "deploy.tlv"

            # 3. Tier 2A `wrela emit-challenge --json`
            ch_out = td_p / f"{name}_Challenge.lean"
            p_em = subprocess.run(
                [
                    str(wrela), "emit-challenge",
                    "--spec", str(spec_p),
                    "--bin", str(tiny_bin),
                    "--cost", "0,1,0,0,0,1,0,0",
                    "--out", str(ch_out),
                    "--root", str(REPO_ROOT),
                    "--json",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            assert p_em.returncode == 0, f"wrela emit-challenge failed for {name}: {p_em.stderr}"

            # 4. Tier 0A `wrela-admit verify-canonical --json`
            p_t0 = subprocess.run(
                [
                    str(wrela_admit), "verify-canonical",
                    "--spec", str(spec_p),
                    "--behavior-tlv", str(beh_tlv),
                    "--deploy-tlv", str(dep_tlv),
                    "--behavior-id", meta["behavior_id"],
                    "--deploy-id", meta["deploy_id"],
                    "--root", str(REPO_ROOT),
                    "--json",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
            )
            assert p_t0.returncode == 0, f"Tier 0A verify-canonical failed for {name}: {p_t0.stderr}"
            t0_res = json.loads(p_t0.stdout)
            assert t0_res["behavior_id"] == meta["behavior_id"]
            assert t0_res["deploy_id"] == meta["deploy_id"]
            assert t0_res["source_authority"] == "canonical_only"

            results[name] = {
                "evidence_kind": "canonical_source_verified",
                "behavior_id": meta["behavior_id"],
                "deploy_id": meta["deploy_id"],
                "spec_sha256": t0_res["spec_sha256"],
                "source_authority": t0_res["source_authority"],
                "checker_version": meta["checker_version"],
                "tlv_version": meta["tlv_version"],
                "expand_idempotent": True,
            }
            print(
                f"  PASS  {name}: Tier 2A + Tier 0A verified "
                f"(BehaviorId={meta['behavior_id'][:16]}..., DeployId={meta['deploy_id'][:16]}...)"
            )

        # 5. Live 6-kernel `wrela admit` for extensible large-memory RV64 profiles
        #    (`rv64im_standard_16m` & `rv64im_bulk_64m`) into an isolated temporary `.cas/`.
        seed_dir = REPO_ROOT / "cas_seed/canonical/min_u64"
        base_spec = (seed_dir / "spec.wrela").read_text(encoding="utf-8")
        base_sol = (seed_dir / "Solution.lean").read_text(encoding="utf-8")
        base_bin = seed_dir / "prog.bin"
        base_cost = (seed_dir / "cost.txt").read_text(encoding="utf-8").strip()

        profile_cas = td_p / "scale_profiles_cas"
        six_kernel_admissions: Dict[str, Any] = {}
        shared_bid: Optional[str] = None
        for prof_name, max_mem, frame_lean, expected_mem_prof in (
            ("rv64im_standard_16m", 16_777_216, "WrelaCore.TargetMachine.rv64Standard16mFrame", "standard_16m"),
            ("rv64im_bulk_64m", 67_108_864, "WrelaCore.TargetMachine.rv64Bulk64mFrame", "bulk_64m"),
        ):
            prof_spec = td_p / f"min_u64_{prof_name}.wrela"
            prof_sol = td_p / f"Solution_{prof_name}.lean"
            prof_spec.write_text(
                base_spec.replace("target rv64im;", f"target {prof_name};").replace(
                    "max_mem_bytes <= 4096;", f"max_mem_bytes <= {max_mem};"
                ),
                encoding="utf-8",
            )
            prof_sol.write_text(
                base_sol.replace(
                    "import WrelaCore.Core.Canonical",
                    "import WrelaCore.Core.Canonical\nimport WrelaCore.TargetMachine",
                )
                .replace('target := "rv64im"', f'target := "{prof_name}"')
                .replace("maxMemBytes := 4096", f"maxMemBytes := {max_mem}")
                .replace(
                    "WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame",
                    f"WrelaCore.Core.Canonical.TotalCorrectRv64 {frame_lean}",
                )
                .replace(
                    "initPureStateAtFrame standardFrame",
                    f"initPureStateAtFrame {frame_lean}",
                )
                .replace("HALT_ADDR", f"{frame_lean}.haltAddr"),
                encoding="utf-8",
            )
            p_adm = subprocess.run(
                [
                    str(wrela), "admit",
                    "--spec", str(prof_spec),
                    "--bin", str(base_bin),
                    "--solution-lean", str(prof_sol),
                    "--cost", base_cost,
                    "--promote",
                    "--cas", str(profile_cas),
                    "--root", str(REPO_ROOT),
                    "--json",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=180,
            )
            assert p_adm.returncode == 0, (
                f"live 6-kernel wrela admit failed for {prof_name}:\n"
                f"STDOUT:\n{p_adm.stdout}\nSTDERR:\n{p_adm.stderr}"
            )
            adm = json.loads(p_adm.stdout)
            verdict = adm["verdict"]
            assert verdict["kernels_ok"] == 6 and verdict["kernels_total"] == 6, (
                f"{prof_name}: expected 6/6 kernels, got {verdict}"
            )
            assert verdict["sandboxed"] is True, f"{prof_name}: expected sandboxed=true"
            assert adm["mem_profile"] == expected_mem_prof, (
                f"{prof_name}: expected mem_profile={expected_mem_prof}, got {adm['mem_profile']}"
            )
            assert adm["memory_mode"] == "private"
            if shared_bid is None:
                shared_bid = adm["behavior_id"]
            else:
                assert adm["behavior_id"] == shared_bid, "both RV64 profiles must share one BehaviorId"

            p_sel = subprocess.run(
                [
                    str(wrela), "select",
                    "--behavior", adm["behavior_id"],
                    "--target", prof_name,
                    "--cas", str(profile_cas),
                    "--root", str(REPO_ROOT),
                    "--json",
                ],
                cwd=str(REPO_ROOT),
                capture_output=True,
                text=True,
                timeout=60,
            )
            assert p_sel.returncode == 0, f"wrela select failed for {prof_name}: {p_sel.stderr}"
            sel = json.loads(p_sel.stdout)
            chosen = sel["selected"]
            assert chosen["receipt_id"] == adm["receipt_id"]
            assert chosen["target_id"] == adm["target_id"]
            assert chosen["memory_mode"] == "private"

            six_kernel_admissions[prof_name] = {
                "evidence_kind": "live_six_kernel_cas_admission",
                "behavior_id": adm["behavior_id"],
                "deploy_id": adm["deploy_id"],
                "target_id": adm["target_id"],
                "receipt_id": adm["receipt_id"],
                "mem_profile": adm["mem_profile"],
                "memory_mode": adm["memory_mode"],
                "kernels_ok": f"{verdict['kernels_ok']}/{verdict['kernels_total']}",
                "sandboxed": verdict["sandboxed"],
                "select_verified": True,
            }
            print(
                f"  PASS  live 6-kernel wrela admit ({prof_name}): 6/6 sandboxed=true "
                f"receipt={adm['receipt_id'][:16]}... mem_profile={adm['mem_profile']}"
            )

        assert (
            six_kernel_admissions["rv64im_standard_16m"]["target_id"]
            != six_kernel_admissions["rv64im_bulk_64m"]["target_id"]
        )
        results["live_six_kernel_rv64_profiles"] = six_kernel_admissions
    return results


# ---------------------------------------------------------------------------
# Stage 3: Live 1,280-Word RV64 Execution & 1 MiB 3-Engine Parity
# ---------------------------------------------------------------------------
def run_stage3_large1280w_and_1mib() -> Dict[str, Any]:
    print("=== Stage 3: Live 1,280-Word RV64 & 1 MiB Dual-Target/3-Engine Parity ===")
    qemu = shutil.which("qemu-riscv64")
    node = shutil.which("node")
    assert qemu and node, "qemu-riscv64 and node required"

    # Part A: Live 1,280-word RV64IM execution under bwrap + seccomp-bpf + qemu-riscv64
    qemu_bpf = build_qemu_seccomp_bpf()
    node_bpf = build_node_seccomp_bpf()
    wasmtime_bpf = build_wasmtime_seccomp_bpf()

    guest_1280 = (SCALE_DIR / "rv64_large_1280w.bin").read_bytes()
    assert len(guest_1280) == 5120
    large1280_cases = [
        ("empty_0w", 0x123456789ABCDEF0, []),
        ("small_8w", 0x000000000000002A, [1, 2, 3, 4, 5, 6, 7, 8]),
        ("medium_1024w", 0xCAFEBABE1337C0DE, [(i * 0x9E3779B97F4A7C15) & MASK64 for i in range(1024)]),
        ("frame_256kib_32768w", 0xFEDCBA9876543210, [(i * 0x100000001B3 + 7) & MASK64 for i in range(32768)]),
    ]
    with tempfile.TemporaryDirectory(prefix="wrela_scale_1280_") as td:
        for label, seed, xs in large1280_cases:
            elf_p = Path(td) / f"{label}.elf"
            elf_p.write_bytes(build_large1280_elf(guest_1280, seed, xs))
            elf_p.chmod(0o755)
            r = run_bwrap_seccomp(
                ["/qemu_bin", "-cpu", "rv64,c=false,f=false,d=false,zfa=false,zbb=false", "/guest.elf"],
                [(qemu, "/qemu_bin"), (str(elf_p), "/guest.elf")],
                qemu_bpf,
                timeout=30,
            )
            assert r.returncode == 0, f"large1280w {label} failed: rc={r.returncode} err={r.stderr}"
            assert len(r.stdout) == 16, f"expected 16 B output, got {len(r.stdout)}"
            got_x10, got_x11 = struct.unpack("<QQ", r.stdout)
            exp_x10 = large1280_python_spec(seed, xs)
            assert got_x11 == 0, f"large1280w {label}: bad status {got_x11}"
            assert got_x10 == exp_x10, f"large1280w {label}: x10={hex(got_x10)} != expected {hex(exp_x10)}"
        print(
            f"  PASS  rv64_large_1280w.bin (1,280 words / 5,120 B) live under bwrap+seccomp+qemu-riscv64 "
            f"across {len(large1280_cases)} cases including 256 KiB frame"
        )

    # Part B: 1 MiB (1,048,576 B) payload parity across bwrap+seccomp+qemu-riscv64, bwrap+seccomp+wasmtime, and bwrap+seccomp+node!
    bulk_rv_bytes = (SCALE_DIR / "bulk_1mib_rv64.bin").read_bytes()
    bulk_wasm = SCALE_DIR / "bulk_1mib.wasm"
    adapter_wasm = SCALE_DIR / "scale_frame_adapter.wasm"

    rng = random.Random(3101)
    payload_cases = [
        ("empty_0B", b""),
        ("odd_257B", bytes((i * 37 + 11) & 0xFF for i in range(257))),
        ("medium_192KiB_plus_1", rng.randbytes(196_609)),
        ("exact_1MiB", rng.randbytes(MAX_PAYLOAD_BYTES)),
    ]
    over_cap_payload = bytes([0xAB]) * (MAX_PAYLOAD_BYTES + 1)

    with tempfile.TemporaryDirectory(prefix="wrela_scale_bulk_") as td:
        bulk_elf = Path(td) / "bulk_1mib.elf"
        bulk_elf.write_bytes(build_warm_wsc1_rv64_elf(bulk_rv_bytes))
        bulk_elf.chmod(0o755)

        rv_cli = spawn_warm_qemu_rv64(bulk_elf)
        wt_cli = spawn_warm_wasmtime(bulk_wasm, adapter_wasm)
        try:
            # Plant secret canary on both targets first
            canary = struct.pack("<Q", 0xDEADBEEFCAFEBABE)
            st_r, _, _, _, _, _ = rv_cli.call(6, canary)
            st_w, _, _, _, _, _ = wt_cli.call(6, canary)
            assert st_r == 0 and st_w == 0

            parity_summary = []
            for label, payload in payload_cases:
                exp_out, exp_hash = golden_bulk_1mib(payload)
                exp_hash_bytes = struct.pack("<Q", exp_hash)

                st_r, out_r, eff_r, _, _, us_r = rv_cli.call(0, payload)
                st_w, out_w, eff_w, _, _, us_w = wt_cli.call(0, payload)

                assert st_r == 0 and st_w == 0, f"{label}: status rv={st_r}, wt={st_w}"
                assert out_r == exp_out and out_w == exp_out, f"{label}: output mismatch!"
                assert eff_r == exp_hash_bytes and eff_w == exp_hash_bytes, f"{label}: checksum mismatch!"
                assert canary not in out_r and canary not in eff_r, f"{label}: secret canary leaked!"
                assert canary not in out_w and canary not in eff_w, f"{label}: secret canary leaked!"
                parity_summary.append({
                    "case": label,
                    "bytes": len(payload),
                    "fnv1a_hex": f"0x{exp_hash:016x}",
                    "rv64_ms": round(us_r / 1000.0, 3),
                    "wasmtime_ms": round(us_w / 1000.0, 3),
                })

            # Over-capacity rejection (1,048,577 bytes = 1 MiB + 1) on BOTH targets!
            st_r_oc, out_r_oc, eff_r_oc, _, _, _ = rv_cli.call(0, over_cap_payload)
            st_w_oc, out_w_oc, eff_w_oc, _, _, _ = wt_cli.call(0, over_cap_payload)
            assert st_r_oc == -1 and st_w_oc == -1, f"1 MiB + 1 must reject with -1, got rv={st_r_oc} wt={st_w_oc}"
            assert out_r_oc == b"" and eff_r_oc == b"" and out_w_oc == b"" and eff_w_oc == b""
        finally:
            assert rv_cli.close() == 0
            assert wt_cli.close() == 0

        # Hostile RV64 trampoline OOB exploit rejection tests:
        # Verify trampoline rejects huge delta_len (RV_SECRET_BASE dump), huge out_len,
        # and exact +1 boundaries with exit code 7 and ZERO leaked bytes!
        hostile_elf = Path(td) / "hostile_tramp.elf"
        hostile_elf.write_bytes(build_warm_wsc1_rv64_elf(build_hostile_rv64_guest_bytes()))
        hostile_elf.chmod(0o755)
        canary_ok_hdr = struct.pack("<IiII", WSC1_MAGIC, 0, 0, 0)
        plant_canary_frame = struct.pack("<IIII", WSC1_MAGIC, 6, 8, 0) + canary
        hostile_cases = [
            ("secret_dump_a0_0x02080008_shl_24", 100),
            ("public_out_overrun_0x00ffffff", 101),
            ("delta_len_65_over_limit", 102),
            ("out_len_2mib_plus_1", 103),
        ]
        hostile_results: List[Dict[str, Any]] = []
        for attack_name, attack_op in hostile_cases:
            attack_stream = plant_canary_frame + struct.pack("<IIII", WSC1_MAGIC, attack_op, 0, 0)
            r_atk = run_bwrap_seccomp(
                ["/qemu_bin", "-cpu", "rv64,c=false,f=false,d=false,zfa=false,zbb=false", "/guest.elf"],
                [(qemu, "/qemu_bin"), (str(hostile_elf), "/guest.elf")],
                qemu_bpf,
                input_bytes=attack_stream,
                timeout=20,
            )
            assert r_atk.returncode == 7, (
                f"hostile trampoline test {attack_name} must exit 7, got rc={r_atk.returncode} stderr={r_atk.stderr}"
            )
            assert r_atk.stdout == canary_ok_hdr, (
                f"hostile trampoline test {attack_name} emitted unexpected extra bytes: "
                f"len={len(r_atk.stdout)} (expected only 16-byte op=6 header)"
            )
            assert canary not in r_atk.stdout, f"hostile trampoline test {attack_name} leaked RV_SECRET_BASE canary!"
            hostile_results.append({
                "attack": attack_name,
                "op": attack_op,
                "exit_code": r_atk.returncode,
                "extra_stdout_bytes": len(r_atk.stdout) - len(canary_ok_hdr),
                "secret_canary_leaked": False,
            })
        print(
            f"  PASS  Hostile RV64 trampoline OOB exploit rejection: {len(hostile_results)}/4 attacks "
            f"(RV_SECRET_BASE dump, RV_PUBLIC_OUT overrun, +1 bounds) cleanly exited rc=7 with 0 leaked bytes"
        )

        # Truncated frame rejection on BOTH targets (header claims 1024 B, stream sends 512 B then EOF)
        trunc_frame = struct.pack("<IIII", WSC1_MAGIC, 0, 1024, 0) + b"\x42" * 512
        r_trunc_rv = run_bwrap_seccomp(
            ["/qemu_bin", "-cpu", "rv64,c=false,f=false,d=false,zfa=false,zbb=false", "/guest.elf"],
            [(qemu, "/qemu_bin"), (str(bulk_elf), "/guest.elf")],
            qemu_bpf,
            input_bytes=trunc_frame,
            timeout=20,
        )
        assert r_trunc_rv.returncode != 0, "RV64 framing must reject truncated frame!"
        wasmtime_bin = shutil.which("wasmtime")
        assert wasmtime_bin, "wasmtime not found on PATH"
        r_trunc_wt = run_bwrap_seccomp(
            [
                "/wasmtime_bin", "run", "-C", "cache=n", "-C", "parallel-compilation=n",
                "-W", "simd=n", "-W", "relaxed-simd=n", "-W", "threads=n", "-W", "shared-memory=n",
                "--preload", "app=/app.wasm", "/adapter.wasm",
            ],
            [
                (wasmtime_bin, "/wasmtime_bin"),
                (str(bulk_wasm.resolve()), "/app.wasm"),
                (str(adapter_wasm.resolve()), "/adapter.wasm"),
            ],
            wasmtime_bpf,
            input_bytes=trunc_frame,
            timeout=20,
        )
        assert r_trunc_wt.returncode != 0, "Wasmtime adapter must reject truncated frame!"

        # Node/V8 direct linear-memory parity check strictly inside bwrap + seccomp-bpf!
        node_script = Path(td) / "check_bulk_node.mjs"
        node_script.write_text(
            """
import fs from 'node:fs';
const wasmPath = process.argv[2];
const payloadPath = process.argv[3];
const expectedHashHex = process.argv[4];
const expectedOutSha = process.argv[5];
const crypto = await import('node:crypto');

const bytes = fs.readFileSync(wasmPath);
const { instance } = await WebAssembly.instantiate(bytes, {});
const mem = new Uint8Array(instance.exports.memory.buffer);
const dv = new DataView(instance.exports.memory.buffer);
const handle_op = instance.exports.handle_op;

// 1. Empty 0 B
let packed = handle_op(0, 0);
if ((packed >>> 24) !== 8 || (packed & 0xffffff) !== 0) throw new Error('empty bad packed: ' + packed);

// 2. Exact 1 MiB
const payload = fs.readFileSync(payloadPath);
mem.set(payload, 0x00010000);
packed = handle_op(0, payload.length);
if ((packed >>> 24) !== 8 || (packed & 0xffffff) !== payload.length) throw new Error('1mib bad packed: ' + packed);
const outSlice = mem.subarray(0x00210000, 0x00210000 + payload.length);
const outSha = crypto.createHash('sha256').update(outSlice).digest('hex');
if (outSha !== expectedOutSha) throw new Error(`node 1mib out sha mismatch: ${outSha} != ${expectedOutSha}`);
const gotHash = dv.getBigUint64(0x00410000, true);
const gotHashHex = '0x' + gotHash.toString(16).padStart(16, '0');
if (gotHashHex !== expectedHashHex) throw new Error(`node 1mib hash mismatch: ${gotHashHex} != ${expectedHashHex}`);

// 3. Over-capacity 1 MiB + 1 rejection
const oc = handle_op(0, 1048577);
if (oc !== -1) throw new Error('node failed to reject 1 MiB + 1: ' + oc);
console.log(JSON.stringify({ node_ok: true, out_sha256: outSha, fnv1a_hex: gotHashHex, over_cap_rc: oc }));
""",
            encoding="utf-8",
        )
        p_1mib = payload_cases[-1][1]
        exp_out_1mib, exp_hash_1mib = golden_bulk_1mib(p_1mib)
        p_1mib_path = Path(td) / "payload_1mib.bin"
        p_1mib_path.write_bytes(p_1mib)
        r_node = run_bwrap_seccomp(
            ["/node_bin", "/check_bulk_node.mjs", "/bulk_1mib.wasm", "/payload_1mib.bin", f"0x{exp_hash_1mib:016x}", sha256_bytes(exp_out_1mib)],
            [
                (node, "/node_bin"),
                (str(node_script), "/check_bulk_node.mjs"),
                (str(bulk_wasm.resolve()), "/bulk_1mib.wasm"),
                (str(p_1mib_path), "/payload_1mib.bin"),
            ],
            node_bpf,
            timeout=30,
        )
        assert r_node.returncode == 0, (
            f"Sandboxed Node 1 MiB parity failed (rc={r_node.returncode}):\n"
            f"{r_node.stdout.decode(errors='replace')}\n{r_node.stderr.decode(errors='replace')}"
        )
        print(
            f"  PASS  1 MiB (1,048,576 B) payload bit-exact parity across bwrap+seccomp+qemu-riscv64, "
            f"bwrap+seccomp+wasmtime, and bwrap+seccomp+node + 1 MiB+1 & truncated rejections"
        )
        return {
            "large1280_cases_passed": len(large1280_cases),
            "bulk_1mib_cases": parity_summary,
            "hostile_rv64_trampoline_rejected": hostile_results,
            "over_capacity_1mib_plus_1_rejected": True,
            "truncated_frame_rejected": True,
            "node_parity": json.loads(r_node.stdout.decode("utf-8").strip()),
        }


# ---------------------------------------------------------------------------
# Stage 4: Mandatory Scaling Gate (N = 256, 4096, 65536 on BOTH Targets!)
# ---------------------------------------------------------------------------
def benchmark_target_at_size(
    target: str,
    n_keys: int,
    client: WarmWsc1Client,
    warmup: int = 100,
    samples: int = 1000,
    seed: int = 31000,
) -> Dict[str, Any]:
    """Run warm resident incremental single-key replacement benchmark on `client`."""
    canary_val = 0xDEADBEEFCAFEBABE
    canary_bytes = struct.pack("<Q", canary_val)
    st, _, _, _, _, _ = client.call(6, canary_bytes)
    assert st == 0, f"{target} N={n_keys}: set_secret_canary failed ({st})"

    # Seed initial N-key state via canonical checkpoint import (op == 4)
    rng = random.Random(seed + n_keys)
    golden: Dict[int, int] = {k: ((k * 0x9E3779B97F4A7C15 + 0x101) & MASK64) for k in range(n_keys)}
    init_cp = encode_canonical_checkpoint(golden)
    t_imp0 = time.perf_counter_ns()
    st, _, _, _, _, _ = client.call(4, init_cp)
    import_ms = (time.perf_counter_ns() - t_imp0) / 1e6
    assert st == 0, f"{target} N={n_keys}: import_checkpoint failed ({st})"

    expected_seq = 0
    # Warm-up (100 updates, excluded from steady-state stats)
    for step_i in range(warmup):
        k = rng.randrange(n_keys)
        v = ((step_i + 1) * 0x517CC1B727220A95 ^ k) & MASK64
        req = struct.pack("<QQ", k, v)
        st, out_b, delta_b, _, _, _ = client.call(1, req)
        assert st == 0
        expected_seq += 1
        golden[k] = v
        assert len(delta_b) == 29
        assert canary_bytes not in out_b and canary_bytes not in delta_b

    # Snapshot pre-measured base state for exact on-disk WAL CRC32 + replay verification
    wal_base_state: Dict[int, int] = dict(golden)
    wal_start_seq = expected_seq

    # Measured steady-state run (>= 1,000 fixed-width single-key replacements)
    boundary_bytes_list: List[int] = []
    delta_payload_bytes_list: List[int] = []
    delta_wal_bytes_list: List[int] = []
    guest_reported_touched_slots: List[int] = []
    host_touched_bytes: List[int] = []
    latencies_us: List[float] = []
    errors = 0

    with tempfile.NamedTemporaryFile(prefix=f"wrela_scale_wal_{target}_{n_keys}_", delete=True) as wal_f:
        for step_i in range(samples):
            k = rng.randrange(n_keys)
            v = ((step_i + 10001) * 0x2545F4914F6CDD1D ^ (k << 17)) & MASK64
            req = struct.pack("<QQ", k, v)
            st, out_b, delta_b, req_wire_b, resp_wire_b, el_us = client.call(1, req)
            if st != 0:
                errors += 1
                continue
            expected_seq += 1
            got_seq, touched = struct.unpack("<QQ", out_b)
            assert got_seq == expected_seq, f"{target} N={n_keys}: seq {got_seq} != {expected_seq}"
            assert touched == 1, f"{target} N={n_keys}: reported touched_slots={touched} != 1"

            # Verify exact 29-byte canonical delta (matches ResidentDelta.encodeMapDeltaBytes)
            schema, epoch, dseq, tag, dk, dv = decode_canonical_delta(delta_b)
            assert (schema, epoch, dseq, tag, dk, dv) == (1, 1, expected_seq, 1, k, v), (
                f"{target} N={n_keys}: delta mismatch {(schema, epoch, dseq, tag, dk, dv)}"
            )
            assert canary_bytes not in out_b and canary_bytes not in delta_b, (
                f"{target} N={n_keys}: secret canary leaked in public update!"
            )

            # Persist durable WAL record: [magic:u32, len:u32, crc32:u32] (12 B) + 29 B delta = 41 B
            crc = zlib.crc32(delta_b) & MASK32
            wal_rec = struct.pack("<III", 0x57444C31, len(delta_b), crc) + delta_b
            wal_before = wal_f.tell()
            wal_written = wal_f.write(wal_rec)
            wal_after = wal_f.tell()
            wal_delta_actual = wal_after - wal_before
            assert wal_delta_actual == wal_written == len(wal_rec)

            # Update golden model (O(1) single-key dict write)
            golden[k] = v

            frame_bytes_actual = req_wire_b + resp_wire_b
            boundary_bytes_list.append(frame_bytes_actual)
            delta_payload_bytes_list.append(len(delta_b))
            delta_wal_bytes_list.append(wal_delta_actual)
            guest_reported_touched_slots.append(touched)
            # Measured host I/O bytes = actual pipe frame bytes written/read + actual WAL bytes written
            host_touched_bytes.append(frame_bytes_actual + wal_delta_actual)
            latencies_us.append(el_us)

        wal_f.flush()
        os.fsync(wal_f.fileno())
        wal_total_bytes = wal_f.tell()

        # On-disk WAL readback + per-record CRC32 verification + full state replay == golden!
        t_rep0 = time.perf_counter_ns()
        wal_f.seek(0)
        wal_disk_bytes = wal_f.read()
        assert len(wal_disk_bytes) == wal_total_bytes, (
            f"{target} N={n_keys}: WAL readback len {len(wal_disk_bytes)} != {wal_total_bytes}"
        )
        replay_map: Dict[int, int] = dict(wal_base_state)
        off = 0
        replayed_records = 0
        prev_seq = wal_start_seq
        while off < len(wal_disk_bytes):
            assert off + 12 <= len(wal_disk_bytes), f"{target} N={n_keys}: truncated WAL header at {off}"
            rec_magic, rec_len, rec_crc = struct.unpack_from("<III", wal_disk_bytes, off)
            off += 12
            assert rec_magic == 0x57444C31, f"{target} N={n_keys}: bad WAL magic {hex(rec_magic)}"
            assert rec_len == 29 and off + rec_len <= len(wal_disk_bytes), (
                f"{target} N={n_keys}: bad WAL record len {rec_len} at {off}"
            )
            rec_delta = wal_disk_bytes[off : off + rec_len]
            off += rec_len
            calc_crc = zlib.crc32(rec_delta) & MASK32
            assert calc_crc == rec_crc, (
                f"{target} N={n_keys}: WAL CRC32 mismatch at record {replayed_records}: "
                f"{hex(calc_crc)} != {hex(rec_crc)}"
            )
            r_schema, r_epoch, r_seq, r_tag, r_k, r_v = decode_canonical_delta(rec_delta)
            assert (r_schema, r_epoch, r_tag) == (1, 1, 1)
            assert r_seq == prev_seq + 1, f"{target} N={n_keys}: WAL seq gap {r_seq} != {prev_seq + 1}"
            prev_seq = r_seq
            replay_map[r_k] = r_v
            replayed_records += 1
        assert replayed_records == samples, f"{target} N={n_keys}: replayed {replayed_records} != {samples}"
        assert replay_map == golden, f"{target} N={n_keys}: on-disk WAL replay state != golden!"
        replay_ms = (time.perf_counter_ns() - t_rep0) / 1e6

    assert errors == 0, f"{target} N={n_keys}: {errors} update errors"

    # Full canonical checkpoint export & 100% golden reference validation!
    t_exp0 = time.perf_counter_ns()
    st_exp, cp_bytes, _, _, _, _ = client.call(3, b"")
    export_ms = (time.perf_counter_ns() - t_exp0) / 1e6
    assert st_exp == 0, f"{target} N={n_keys}: export_checkpoint failed ({st_exp})"
    expected_cp = encode_canonical_checkpoint(golden)
    assert len(cp_bytes) == 4 + 16 * n_keys, f"{target} N={n_keys}: bad checkpoint len {len(cp_bytes)}"
    assert cp_bytes == expected_cp, f"{target} N={n_keys}: full {n_keys}-key state mismatch vs golden model!"
    assert canary_bytes not in cp_bytes, f"{target} N={n_keys}: secret canary leaked in checkpoint!"

    p95_boundary = int(percentile([float(x) for x in boundary_bytes_list], 95))
    p95_delta_payload = int(percentile([float(x) for x in delta_payload_bytes_list], 95))
    p95_delta_wal = int(percentile([float(x) for x in delta_wal_bytes_list], 95))
    amortized_cp_bytes = len(cp_bytes) / float(samples)
    # Physical write amplification: 4 KiB block per unbatched fsync vs batched sequential append
    fs_block = 4096
    unbatched_write_amp = fs_block / float(p95_delta_wal)
    batched_write_amp = ((wal_total_bytes + fs_block - 1) // fs_block * fs_block) / float(wal_total_bytes)

    return {
        "target": target,
        "occupied_keys": n_keys,
        "warmup_updates": warmup,
        "measured_updates": samples,
        "errors": errors,
        "p95_boundary_bytes": p95_boundary,
        "p95_delta_payload_bytes": p95_delta_payload,
        "p95_delta_wal_bytes": p95_delta_wal,
        "max_guest_reported_touched_slots": max(guest_reported_touched_slots),
        "max_host_touched_bytes": max(host_touched_bytes),
        "latency_us_p50": round(percentile(latencies_us, 50), 2),
        "latency_us_p95": round(percentile(latencies_us, 95), 2),
        "latency_us_p99": round(percentile(latencies_us, 99), 2),
        "checkpoint_bytes": len(cp_bytes),
        "checkpoint_interval_updates": samples,
        "amortized_checkpoint_bytes_per_update": round(amortized_cp_bytes, 2),
        "wal_total_bytes": wal_total_bytes,
        "wal_crc32_and_replay_verified": True,
        "physical_write_amp_unbatched_4k": round(unbatched_write_amp, 2),
        "physical_write_amp_batched_4k": round(batched_write_amp, 3),
        "checkpoint_import_ms": round(import_ms, 3),
        "checkpoint_export_ms": round(export_ms, 3),
        "wal_replay_ms": round(replay_ms, 3),
        "golden_full_state_verified": True,
        "secret_canary_absent": True,
        "checkpoint_sha256": sha256_bytes(cp_bytes),
    }


def run_stage4_scaling_gate() -> Dict[str, Any]:
    print("=== Stage 4: Mandatory Scaling Gate (N = 256, 4096, 65536 on RV64IM & Wasm) ===")
    kv_rv_path = SCALE_DIR / "resident_kv_65k_rv64.bin"
    kv_rv_bytes = kv_rv_path.read_bytes()
    kv_wasm = SCALE_DIR / "resident_kv_65k.wasm"
    adapter_wasm = SCALE_DIR / "scale_frame_adapter.wasm"
    node = shutil.which("node")
    assert node
    node_bpf = build_node_seccomp_bpf()

    # 0. Independent static O(1) loop-freedom + bounded-instruction verification on BOTH binaries!
    wasm_static_o1 = verify_wasm_op1_loop_free(kv_wasm)
    rv64_static_o1 = verify_rv64_op1_loop_free(kv_rv_path)
    print(
        f"  PASS  Independent static O(1) CFG verification: "
        f"wasm op==1={wasm_static_o1['op1_static_instr_count']} insns (0 loops/calls/branches), "
        f"rv64 op==1<={rv64_static_o1['op1_max_dynamic_instrs']} dynamic insns (0 back-edges, strict DAG)"
    )

    sizes = [256, 4096, 65536]
    results_by_target: Dict[str, Dict[int, Dict[str, Any]]] = {"wasm_int": {}, "rv64im": {}}

    with tempfile.TemporaryDirectory(prefix="wrela_scale_gate_") as td:
        kv_elf = Path(td) / "resident_kv_65k.elf"
        kv_elf.write_bytes(build_warm_wsc1_rv64_elf(kv_rv_bytes))
        kv_elf.chmod(0o755)

        # 1. Warm persistent Wasm (`bwrap + seccomp + wasmtime --preload`) across N=256, 4096, 65536
        wt_cli = spawn_warm_wasmtime(kv_wasm, adapter_wasm)
        try:
            for n in sizes:
                m = benchmark_target_at_size("wasm_int", n, wt_cli, warmup=100, samples=1000)
                results_by_target["wasm_int"][n] = m
                print(
                    f"  [wasm_int] N={n:5d}: p95_boundary={m['p95_boundary_bytes']}B "
                    f"p95_delta={m['p95_delta_wal_bytes']}B (payload {m['p95_delta_payload_bytes']}B) "
                    f"host_io={m['max_host_touched_bytes']}B "
                    f"lat(p50/p95/p99)={m['latency_us_p50']}/{m['latency_us_p95']}/{m['latency_us_p99']}us "
                    f"cp={m['checkpoint_bytes']}B wal_crc32=OK"
                )
        finally:
            assert wt_cli.close() == 0

        # 2. Warm persistent RV64IM (`bwrap + seccomp + qemu-riscv64`) across N=256, 4096, 65536
        rv_cli = spawn_warm_qemu_rv64(kv_elf)
        try:
            for n in sizes:
                m = benchmark_target_at_size("rv64im", n, rv_cli, warmup=100, samples=1000)
                results_by_target["rv64im"][n] = m
                print(
                    f"  [rv64im]      N={n:5d}: p95_boundary={m['p95_boundary_bytes']}B "
                    f"p95_delta={m['p95_delta_wal_bytes']}B (payload {m['p95_delta_payload_bytes']}B) "
                    f"host_io={m['max_host_touched_bytes']}B "
                    f"lat(p50/p95/p99)={m['latency_us_p50']}/{m['latency_us_p95']}/{m['latency_us_p99']}us "
                    f"cp={m['checkpoint_bytes']}B wal_crc32=OK"
                )
        finally:
            assert rv_cli.close() == 0

        # Assert bit-for-bit identical final checkpoints between rv64im and wasm_int at ALL 3 sizes!
        for n in sizes:
            assert results_by_target["rv64im"][n]["checkpoint_sha256"] == results_by_target["wasm_int"][n]["checkpoint_sha256"], (
                f"Cross-target checkpoint SHA mismatch at N={n}!"
            )

        # 3. Two-way live cross-target checkpoint migration (`rv64im -> wasm_int -> rv64im`) at N=65,536
        #    PLUS over-capacity/malformed rejections!
        rv_m = spawn_warm_qemu_rv64(kv_elf)
        wt_m = spawn_warm_wasmtime(kv_wasm, adapter_wasm)
        rv_m2 = spawn_warm_qemu_rv64(kv_elf)
        try:
            # Seed 65,536 keys on rv_m with canary A
            golden65k = {k: ((k * 17 + 99) & MASK64) for k in range(65536)}
            assert rv_m.call(6, struct.pack("<Q", 0xDEADBEEFCAFEBABE))[0] == 0
            assert rv_m.call(4, encode_canonical_checkpoint(golden65k))[0] == 0
            for i in range(50):
                k = (i * 1301) % 65536
                v = (i * 0x1122334455667788 + 1) & MASK64
                st, _, _, _, _, _ = rv_m.call(1, struct.pack("<QQ", k, v))
                assert st == 0
                golden65k[k] = v
            st, cp_rv_to_wt, _, _, _, _ = rv_m.call(3, b"")
            assert st == 0 and cp_rv_to_wt == encode_canonical_checkpoint(golden65k)

            # Import rv64im checkpoint directly into wasm_int with DIFFERENT canary B!
            assert wt_m.call(6, struct.pack("<Q", 0x1337C0DE55AA9988))[0] == 0
            assert wt_m.call(4, cp_rv_to_wt)[0] == 0
            for i in range(50):
                k = (i * 2027 + 5) % 65536
                v = (i * 0x8877665544332211 + 3) & MASK64
                st, _, _, _, _, _ = wt_m.call(1, struct.pack("<QQ", k, v))
                assert st == 0
                golden65k[k] = v
            st, cp_wt_to_rv, _, _, _, _ = wt_m.call(3, b"")
            assert st == 0 and cp_wt_to_rv == encode_canonical_checkpoint(golden65k)

            # Import wasm_int checkpoint back into fresh rv64im instance & verify 100% parity!
            assert rv_m2.call(4, cp_wt_to_rv)[0] == 0
            st, cp_roundtrip, _, _, _, _ = rv_m2.call(3, b"")
            assert st == 0 and cp_roundtrip == cp_wt_to_rv

            # Over-capacity & malformed rejections on BOTH targets
            for label, cli in (("rv64im", rv_m2), ("wasm_int", wt_m)):
                assert cli.call(1, struct.pack("<QQ", 65536, 42))[0] == -1, f"{label}: key=65536 must reject"
                bad_cnt_cp = struct.pack("<I", 65537) + b"\x00" * 16
                assert cli.call(4, bad_cnt_cp)[0] == -1, f"{label}: count=65537 must reject"
                trunc_cp = struct.pack("<I", 10) + b"\x00" * 16
                assert cli.call(4, trunc_cp)[0] == -2, f"{label}: truncated cp must reject"
                dup_cp = struct.pack("<IQQQQ", 2, 5, 100, 5, 200)
                assert cli.call(4, dup_cp)[0] == -2, f"{label}: duplicate key cp must reject"
                unsorted_cp = struct.pack("<IQQQQ", 2, 10, 100, 5, 200)
                assert cli.call(4, unsorted_cp)[0] == -2, f"{label}: unsorted key cp must reject"
        finally:
            assert rv_m.close() == 0
            assert wt_m.close() == 0
            assert rv_m2.close() == 0

        # 4. Two-run secret noninterference check on BOTH `wasm_int` AND `rv64im`!
        ni_by_target: Dict[str, List[Tuple[bytes, bytes]]] = {}
        for tgt_name, spawner in (
            ("wasm_int", lambda: spawn_warm_wasmtime(kv_wasm, adapter_wasm)),
            ("rv64im", lambda: spawn_warm_qemu_rv64(kv_elf)),
        ):
            outs: List[Tuple[bytes, bytes]] = []
            for canary_val in (0xDEADBEEFCAFEBABE, 0x9988776655443322):
                cli_ni = spawner()
                try:
                    assert cli_ni.call(6, struct.pack("<Q", canary_val))[0] == 0
                    reps = []
                    for idx in range(32):
                        st, out_b, delta_b, _, _, _ = cli_ni.call(1, struct.pack("<QQ", idx * 3, idx * 77 + 1))
                        assert st == 0
                        reps.append(out_b + delta_b)
                    st, cp_b, _, _, _, _ = cli_ni.call(3, b"")
                    assert st == 0
                    outs.append((b"".join(reps), cp_b))
                finally:
                    assert cli_ni.close() == 0
            assert outs[0] == outs[1], f"Two-run secret noninterference violated on {tgt_name}!"
            ni_by_target[tgt_name] = outs
        assert ni_by_target["wasm_int"][0] == ni_by_target["rv64im"][0], (
            "Cross-target noninterference trace mismatch between wasm_int and rv64im!"
        )

        # 5. Sandboxed Node/V8 (`bwrap + seccomp-bpf`) parity + INDEPENDENT raw 1 MiB resident table
        #    Uint8Array byte-diff across ALL 65,536 slots (`RESIDENT_BASE + 0x40 .. + 0x100040`)
        #    at BOTH N=256 (overwrite & fresh insert) and N=65,536 (overwrite)!
        node_kv = Path(td) / "check_kv_node.mjs"
        node_kv.write_text(
            """
import fs from 'node:fs';
import crypto from 'node:crypto';
const wasmPath = process.argv[2];
const cp256Path = process.argv[3];
const cp65kPath = process.argv[4];
const expectedSha65k = process.argv[5];

const RESIDENT_TABLE_BASE = 0x00450040;
const TABLE_SLOTS = 65536;
const TABLE_BYTES = TABLE_SLOTS * 16; // 1,048,576 bytes (full 1 MiB table)
const SECRET_BASE = 0x02490000;
const SECRET_SIZE = 0x00040000;

const { instance } = await WebAssembly.instantiate(fs.readFileSync(wasmPath), {});
const mem = new Uint8Array(instance.exports.memory.buffer);
const dv = new DataView(instance.exports.memory.buffer);
const handle_op = instance.exports.handle_op;

function diffResidentOp1(keyBigInt, valBigInt) {
  const beforeTable = mem.slice(RESIDENT_TABLE_BASE, RESIDENT_TABLE_BASE + TABLE_BYTES);
  const beforeSecret = mem.slice(SECRET_BASE, SECRET_BASE + SECRET_SIZE);
  dv.setBigUint64(0x00010000, keyBigInt, true);
  dv.setBigUint64(0x00010008, valBigInt, true);
  const packed = handle_op(1, 16);
  if ((packed >>> 24) !== 29 || (packed & 0xffffff) !== 16) {
    throw new Error('node replace bad packed: ' + packed);
  }
  const afterTable = mem.subarray(RESIDENT_TABLE_BASE, RESIDENT_TABLE_BASE + TABLE_BYTES);
  const afterSecret = mem.subarray(SECRET_BASE, SECRET_BASE + SECRET_SIZE);

  let mutatedBytes = 0;
  const mutatedSlots = new Set();
  for (let i = 0; i < TABLE_BYTES; i++) {
    if (beforeTable[i] !== afterTable[i]) {
      mutatedBytes++;
      mutatedSlots.add(i >>> 4);
    }
  }
  let secretMutatedBytes = 0;
  for (let i = 0; i < SECRET_SIZE; i++) {
    if (beforeSecret[i] !== afterSecret[i]) secretMutatedBytes++;
  }
  const slotList = Array.from(mutatedSlots);
  if (mutatedBytes <= 0 || mutatedBytes > 16) {
    throw new Error(`Expected 1..16 mutated bytes in 1 MiB table, got ${mutatedBytes}`);
  }
  if (slotList.length !== 1 || slotList[0] !== Number(keyBigInt)) {
    throw new Error(`Expected strictly 1 mutated slot (${keyBigInt}), got ${JSON.stringify(slotList)}`);
  }
  if (secretMutatedBytes !== 0) {
    throw new Error(`SECRET_BASE mutated during op==1 (${secretMutatedBytes} bytes)`);
  }
  return {
    key: Number(keyBigInt),
    table_bytes_scanned: TABLE_BYTES,
    mutated_bytes: mutatedBytes,
    mutated_slots: slotList.length,
    mutated_slot_index: slotList[0],
    secret_mutated_bytes: secretMutatedBytes,
  };
}

// Plant secret canary first
dv.setBigUint64(0x00010000, 0xdeadbeefcafebaben, true);
if (handle_op(6, 8) !== 0) throw new Error('node set secret failed');

// Case A: N=256 (overwrite existing key 17 + fresh insert new key 300)
const cp256 = fs.readFileSync(cp256Path);
mem.set(cp256, 0x01450000);
if (handle_op(4, cp256.length) !== 0) throw new Error('node import 256 failed');
const diff256Overwrite = diffResidentOp1(17n, 0x0102030405060708n);
const diff256Insert = diffResidentOp1(300n, 0x1122334455667788n);

// Case B: N=65,536 (overwrite key 65535 + restore + verify exact export SHA-256)
const cp65k = fs.readFileSync(cp65kPath);
mem.set(cp65k, 0x01450000);
if (handle_op(4, cp65k.length) !== 0) throw new Error('node import 65k failed');
const origVal = dv.getBigUint64(0x01450004 + 65535 * 16 + 8, true);
const newVal = origVal ^ 0x123456789abcdef0n;
const diff65kOverwrite = diffResidentOp1(65535n, newVal);
const diff65kRestore = diffResidentOp1(65535n, origVal);

const expLen = handle_op(3, 0);
const expSha = crypto.createHash('sha256').update(mem.subarray(0x01450000, 0x01450000 + expLen)).digest('hex');
if (expSha !== expectedSha65k) throw new Error(`node kv export sha mismatch: ${expSha} != ${expectedSha65k}`);
console.log(JSON.stringify({
  node_kv_65k_ok: true,
  export_len: expLen,
  sha256: expSha,
  independent_memory_diffs: {
    n256_overwrite: diff256Overwrite,
    n256_fresh_insert: diff256Insert,
    n65536_overwrite: diff65kOverwrite,
    n65536_restore: diff65kRestore,
  },
}));
""",
            encoding="utf-8",
        )
        cp256_file = Path(td) / "cp_256.bin"
        cp256_file.write_bytes(encode_canonical_checkpoint({k: (k * 31 + 7) & MASK64 for k in range(256)}))
        cp65k_file = Path(td) / "cp_65k.bin"
        cp65k_file.write_bytes(cp_roundtrip)
        r_nkv = run_bwrap_seccomp(
            ["/node_bin", "/check_kv_node.mjs", "/resident_kv_65k.wasm", "/cp_256.bin", "/cp_65k.bin", sha256_bytes(cp_roundtrip)],
            [
                (node, "/node_bin"),
                (str(node_kv), "/check_kv_node.mjs"),
                (str(kv_wasm.resolve()), "/resident_kv_65k.wasm"),
                (str(cp256_file), "/cp_256.bin"),
                (str(cp65k_file), "/cp_65k.bin"),
            ],
            node_bpf,
            timeout=30,
        )
        assert r_nkv.returncode == 0, (
            f"Sandboxed Node KV 65K parity & memory-diff failed (rc={r_nkv.returncode}):\n"
            f"{r_nkv.stdout.decode(errors='replace')}\n{r_nkv.stderr.decode(errors='replace')}"
        )
        node_kv_report = json.loads(r_nkv.stdout.decode("utf-8").strip())
        diffs = node_kv_report["independent_memory_diffs"]
        independent_max_mutated_slots = max(d["mutated_slots"] for d in diffs.values())
        independent_max_mutated_bytes = max(d["mutated_bytes"] for d in diffs.values())
        assert independent_max_mutated_slots == 1 and independent_max_mutated_bytes <= 16
        print(
            f"  PASS  Independent 1 MiB resident table byte-diff (bwrap+seccomp+node): "
            f"N=256 overwrite={diffs['n256_overwrite']['mutated_bytes']}B/1 slot, "
            f"insert={diffs['n256_fresh_insert']['mutated_bytes']}B/1 slot, "
            f"N=65536 overwrite={diffs['n65536_overwrite']['mutated_bytes']}B/1 slot "
            f"(out of 1,048,576 B scanned; 0 B secret mutated)"
        )

    # 6. Enforce Mandatory Scaling Gate strictly on BOTH targets using independently verified bounds!
    def check_scaling_gate(
        p95_b_256: float,
        p95_b_65k: float,
        p95_d_256: float,
        p95_d_65k: float,
        independent_mutated_slots_65k: int,
        loop_free_o1: bool,
    ) -> Tuple[bool, float, float]:
        b_ratio = p95_b_65k / p95_b_256
        d_ratio = p95_d_65k / p95_d_256
        ok = (b_ratio <= 4.0) and (d_ratio <= 4.0) and (independent_mutated_slots_65k <= 1) and loop_free_o1
        return ok, round(b_ratio, 4), round(d_ratio, 4)

    gate_summary: Dict[str, Any] = {}
    for tgt, loop_free in (
        ("wasm_int", wasm_static_o1["strictly_O1_loop_free"]),
        ("rv64im", rv64_static_o1["strictly_O1_dag"]),
    ):
        m256 = results_by_target[tgt][256]
        m65k = results_by_target[tgt][65536]
        ok, b_ratio, d_ratio = check_scaling_gate(
            m256["p95_boundary_bytes"],
            m65k["p95_boundary_bytes"],
            m256["p95_delta_wal_bytes"],
            m65k["p95_delta_wal_bytes"],
            independent_max_mutated_slots,
            loop_free,
        )
        assert ok, f"SCALING GATE FAILED for {tgt}: boundary_ratio={b_ratio}x, delta_ratio={d_ratio}x"
        gate_summary[tgt] = {
            "passed": ok,
            "boundary_ratio_65k_vs_256": b_ratio,
            "delta_ratio_65k_vs_256": d_ratio,
            "independent_max_mutated_slots_at_65k": independent_max_mutated_slots,
            "independent_max_mutated_bytes_at_65k": diffs["n65536_overwrite"]["mutated_bytes"],
            "static_loop_free_O1": loop_free,
        }

    # 7. Negative test: feed LIVE MEASURED checkpoint_bytes (N=256 vs N=65,536) into scaling gate!
    full_copy_256 = results_by_target["rv64im"][256]["checkpoint_bytes"]
    full_copy_65k = results_by_target["rv64im"][65536]["checkpoint_bytes"]
    assert full_copy_256 == results_by_target["wasm_int"][256]["checkpoint_bytes"] == 4 + 16 * 256
    assert full_copy_65k == results_by_target["wasm_int"][65536]["checkpoint_bytes"] == 4 + 16 * 65536
    neg_ok, neg_b_ratio, neg_d_ratio = check_scaling_gate(
        full_copy_256, full_copy_65k, full_copy_256, full_copy_65k, 65536, False
    )
    assert not neg_ok and neg_b_ratio > 4.0 and neg_d_ratio > 4.0, (
        f"Negative full-copy control MUST fail scaling gate! got ok={neg_ok}, ratio={neg_b_ratio}x"
    )
    print(
        f"  PASS  Scaling Gate strictly passed on BOTH targets: "
        f"wasm_int ratio={gate_summary['wasm_int']['boundary_ratio_65k_vs_256']}x / {gate_summary['wasm_int']['delta_ratio_65k_vs_256']}x, "
        f"rv64im ratio={gate_summary['rv64im']['boundary_ratio_65k_vs_256']}x / {gate_summary['rv64im']['delta_ratio_65k_vs_256']}x (ceiling <= 4.0x)"
    )
    print(
        f"  PASS  Negative full-copy control (live measured checkpoint_bytes) cleanly REJECTED by scaling gate "
        f"({full_copy_256} B -> {full_copy_65k} B, ratio={neg_b_ratio}x > 4.0x)"
    )
    print("  PASS  65,536-key two-way cross-target migration (rv64im <-> wasm_int), sandboxed Node parity, dual-target secret noninterference & boundary rejections")

    return {
        "independent_static_O1_verification": {
            "wasm": wasm_static_o1,
            "rv64im": rv64_static_o1,
        },
        "independent_node_memory_diff": node_kv_report,
        "metrics_by_target": {
            tgt: {str(k): v for k, v in mp.items()} for tgt, mp in results_by_target.items()
        },
        "scaling_gate": gate_summary,
        "cross_target_65k_two_way_migration": True,
        "two_run_secret_noninterference_targets": ["wasm_int", "rv64im"],
        "negative_full_copy_rejected": {
            "passed_gate": neg_ok,
            "source": "live_measured_checkpoint_bytes",
            "full_copy_256_bytes": full_copy_256,
            "full_copy_65536_bytes": full_copy_65k,
            "ratio_65k_vs_256": neg_b_ratio,
        },
    }


def validate_and_load_tier1_bench(json_path: Optional[Path]) -> Dict[str, Any]:
    """Stage 5: Execute (or validate pre-run) Tier 1 `wrela-serve-core` `scale_benchmark_tests`."""
    print("=== Stage 5: Tier 1 wrela-serve-core 65K Resident Scaling Gate ===")
    with tempfile.TemporaryDirectory(prefix="wrela_tier1_scale_") as td:
        if json_path is None:
            out_file = Path(td) / "tier1_scale_bench.json"
            env = dict(os.environ)
            env["WRELA_SCALE_BENCH_JSON_OUT"] = str(out_file)
            cmd = [
                "cargo", "test", "--release",
                "-p", "wrela-serve-core",
                "--test", "scale_benchmark_tests",
                "--", "--nocapture",
            ]
            r = subprocess.run(cmd, cwd=str(REPO_ROOT), env=env, capture_output=True, text=True, timeout=600)
            if r.returncode != 0:
                raise RuntimeError(
                    f"Tier 1 scale_benchmark_tests failed (rc={r.returncode}):\n"
                    f"STDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
                )
            data = json.loads(out_file.read_text(encoding="utf-8"))
        else:
            data = json.loads(json_path.read_text(encoding="utf-8"))

    assert data.get("runner") == "tier1_wrela_serve_core"
    assert data.get("cas_verified_open") is True
    assert data.get("cross_target_canonical_parity_all_sizes") is True
    gate = data["scaling_gate"]
    metrics = data["metrics_by_target"]
    for tgt in ("rv64im", "wasm_int"):
        g = gate[tgt]
        assert g["passed"] is True, f"Tier 1 scaling gate failed for {tgt}: {g}"
        assert float(g["boundary_ratio_65k_vs_256"]) <= 4.0
        assert float(g["wal_delta_ratio_65k_vs_256"]) <= 4.0
        assert g["max_touched_slots_65k"] == 1
        assert g["no_full_copy_or_scan_on_update_path"] is True
        for sz in ("256", "4096", "65536"):
            m = metrics[tgt][sz]
            assert m["measured_updates"] >= 1000
            assert m["max_touched_slots"] == 1
            assert m["golden_full_state_verified"] is True
            assert m["secret_canary_absent"] is True
        print(
            f"  PASS  Tier 1 [{tgt}]: 256->4096->65536 "
            f"p95_boundary={metrics[tgt]['65536']['p95_boundary_bytes']}B "
            f"({g['boundary_ratio_65k_vs_256']}x), "
            f"p95_wal={metrics[tgt]['65536']['p95_wal_delta_bytes']}B "
            f"({g['wal_delta_ratio_65k_vs_256']}x), "
            f"compact_us={metrics[tgt]['65536']['compaction_time_us']}, "
            f"replay_us={metrics[tgt]['65536']['wal_replay_recovery_us']}"
        )
    return data


def main() -> None:
    ap = argparse.ArgumentParser(description="Scale Profile & 65K Delta Verification Harness")
    ap.add_argument("--generate-fixtures", action="store_true", help="Regenerate committed .bin and .wasm fixtures")
    ap.add_argument("--json-out", default=None, help="Optional path to write full JSON evidence report")
    ap.add_argument(
        "--tier1-bench-json",
        default=None,
        help="Optional pre-generated JSON report from `cargo test --release -p wrela-serve-core --test scale_benchmark_tests`",
    )
    ap.add_argument(
        "--skip-tier1-rust",
        action="store_true",
        help="Skip invoking cargo test for Stage 5 (only for targeted debugging)",
    )
    args = ap.parse_args()

    if args.generate_fixtures:
        generate_fixtures()
        return

    t0 = time.monotonic()
    s1 = run_stage1_lean_and_binary_parity()
    s2 = run_stage2_canonical_specs()
    s3 = run_stage3_large1280w_and_1mib()
    s4 = run_stage4_scaling_gate()
    s5 = None
    if args.tier1_bench_json:
        s5 = validate_and_load_tier1_bench(Path(args.tier1_bench_json))
    elif not args.skip_tier1_rust:
        s5 = validate_and_load_tier1_bench(None)
    elapsed_s = round(time.monotonic() - t0, 2)

    report = {
        "suite": "scale_profiles_and_65k_deltas",
        "elapsed_seconds": elapsed_s,
        "evidence_boundaries": {
            "live_six_kernel_cas_admissions": ["rv64im_standard_16m", "rv64im_bulk_64m"],
            "lean_checked_witness": "cas_seed/scale/ScaleProfileProof.lean",
            "canonical_source_verified": [
                "specs/scale/bulk_frame.wrela",
                "specs/scale/resident_kv_scale.wrela",
            ],
            "tier1_rust_scaling_gate_included": s5 is not None,
        },
        "stage1_lean_and_parity": s1,
        "stage2_canonical_specs_and_six_kernel_profiles": s2,
        "stage3_large1280w_and_1mib": s3,
        "stage4_cross_engine_scaling_gate": s4,
        "stage5_tier1_rust_scaling_gate": s5,
        "all_passed": True,
    }
    if args.json_out:
        Path(args.json_out).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    stage_count = 5 if s5 is not None else 4
    print(f"\nALL {stage_count} SCALE VERIFICATION STAGES PASSED in {elapsed_s}s!")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
