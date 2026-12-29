#!/usr/bin/env python3
"""Deterministic generator & live `wrela try-proof` + `wrela admit --promote` (6/6 paranoid
kernels) + live QEMU end-to-end verification harness for Bridge-4B-V4-E2E
(`cas_seed/e2e_proofs/domains/`).

Pure Python standard library only (zero external dependencies).
Generates deterministic `prog.bin`, `cost.txt`, and zero-`sorry` `Solution.lean`
for every v4 target matching the EXACT `Challenge.lean` emitted by
`crates/wrela-spec/src/lean_emit.rs` (`emit_ext_challenge_lean`) against hardened
`Wrela/Constitution/V3Semantics.lean` (Audit-J1/J2), then verifies:
  1. Source hygiene (zero sorry/admit/native_decide/bv_decide/Float/custom axioms/unsafe/partial/opaque).
  2. Live `wrela try-proof` (exact challenge/solution match, zero Lean warnings, strictly
     standard axioms ⊆ {propext, Classical.choice, Quot.sound}).
  3. Live `wrela admit --promote` into an ephemeral `tempfile.TemporaryDirectory()` CAS
     (cleaned up on exit) across all 6/6 independent paranoid Lean kernels (`sandboxed: true`:
     Lean default, Lean paranoid, con-leche, con-ron, lean4lean, nanoda).
  4. Live sandboxed `qemu-riscv64` execution of every positive RV64IM binary across
     comprehensive test vectors.
  5. Strict live `wrela admit` rejection of both adversarial cheats PLUS 6/6 paranoid
     formal refutation proofs (`¬ TotalCorrectExtSpec ...`) and live QEMU exploit checks.

Run on heavy remote VM:
    wrela-gcp-exec -- env PYTHONDONTWRITEBYTECODE=1 python3 cas_seed/e2e_proofs/domains/gen_and_verify_domains_e2e.py
"""

from __future__ import annotations

import argparse
import concurrent.futures
import dataclasses
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

SUITE_DIR = Path(__file__).resolve().parent
REPO_ROOT = SUITE_DIR.parent.parent.parent
if str(REPO_ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
import parallel_six_kernels as p6k  # noqa: E402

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
STUB_ECALL = 0x0000_0073
MASK64 = (1 << 64) - 1

CHALLENGE_DEF_NAMES: List[str] = ["candidateWords", "candidateCostBound"]
CHALLENGE_THEOREM_NAMES: List[str] = [
    "candidate_words_exact",
    "candidate_cost_exact",
    "candidate_total_correct",
    "candidate_budget_ok",
    "spec_non_vacuous",
]
PERMITTED_AXIOMS: List[str] = ["propext", "Quot.sound", "Classical.choice"]
EXPECTED_KERNELS: List[str] = [
    "Lean default",
    "Lean paranoid",
    "lean4lean",
    "nanoda",
    "con-leche",
    "con-ron",
]
LEAN_SPECIAL_CONSTS: List[str] = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
    "propext", "Quot.sound", "Classical.choice",
]

# ---------------------------------------------------------------------------
# Bit-Exact RV64IM Encoders (matching Wrela/Isa/Rv64.lean)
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


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def SLT(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x2, rd, 0x33)
def SLTU(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x3, rd, 0x33)
def XOR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x4, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)
def MUL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x0, rd, 0x33)
def DIV(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x01, rs2, rs1, 0x4, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13)
def SRAI(rd: int, rs1: int, shamt: int) -> int: return enc_i((0x10 << 6) | (shamt & 0x3F), rs1, 0x5, rd, 0x13)
def LUI(rd: int, imm20: int) -> int: return enc_u(imm20, rd, 0x37)

def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def LBU(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)
def SB(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x0)

def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x7)

def JAL(rd: int, imm: int) -> int: return enc_j(imm, rd)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)


def words_to_bytes(words: Sequence[int]) -> bytes:
    for idx, w in enumerate(words):
        if (w & 0x7F) == 0x73:
            raise ValueError(f"forbidden SYSTEM opcode 0x73 at word {idx}: {w:#010x}")
    return b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)


def bytes_to_words(raw: bytes) -> List[int]:
    if len(raw) == 0 or len(raw) % 4 != 0:
        raise ValueError(f"invalid RV64IM binary length: {len(raw)} bytes")
    words = [struct.unpack_from("<I", raw, off)[0] for off in range(0, len(raw), 4)]
    for idx, w in enumerate(words):
        if (w & 0x7F) == 0x73:
            raise ValueError(f"forbidden SYSTEM opcode 0x73 at word {idx}: {w:#010x}")
    return words


def fmt_words_lean(words: Sequence[int]) -> str:
    return "[" + ", ".join(f"0x{w & 0xFFFFFFFF:08x}#32" for w in words) + "]"


@dataclasses.dataclass(frozen=True)
class LinearCost:
    alu_n: int
    alu_c: int
    mem_n: int
    mem_c: int
    br_n: int
    br_c: int
    md_n: int
    md_c: int

    def to_csv8(self) -> str:
        return (
            f"{self.alu_n},{self.alu_c},{self.mem_n},{self.mem_c},"
            f"{self.br_n},{self.br_c},{self.md_n},{self.md_c}"
        )

    def to_lean_literal(self) -> str:
        def ax(lin: int, cst: int) -> str:
            return f"{{ linNum := {lin}, linDen := 1, logMul := 0, quadMul := 0, constVal := {cst} }}"
        return (
            f"{{ alu := {ax(self.alu_n, self.alu_c)}, "
            f"mem := {ax(self.mem_n, self.mem_c)}, "
            f"branch := {ax(self.br_n, self.br_c)}, "
            f"mulDiv := {ax(self.md_n, self.md_c)} }}"
        )


# ---------------------------------------------------------------------------
# Static ELF64 Builder & Sandboxed Live qemu-riscv64 Executor
# ---------------------------------------------------------------------------


def _write_phdr(buf: bytearray, off: int, flags: int, p_off: int, vaddr: int, size: int) -> None:
    struct.pack_into("<IIQQQQQQ", buf, off, 1, flags, p_off, vaddr, vaddr, size, size, 0x1000)


def build_static_elf64_machine(
    words: Sequence[int],
    input_words: Sequence[int],
    *,
    cmd: int = 0,
    args: Tuple[int, int, int] = (0, 0, 0),
    out_words: int = 0,
    max_effects: int = 0,
) -> bytes:
    code_file_off = ELF_HDR_SIZE + RAM_SIZE
    image = bytearray(code_file_off + CODE_SEG_SIZE)

    image[0:4] = b"\x7fELF"
    image[4] = 2
    image[5] = 1
    image[6] = 1
    struct.pack_into("<HHIQQQIHHHHHH", image, 16,
                     2, 243, 1, START_ADDR, 64, 0, 0, 64, 56, 3, 0, 0, 0)

    _write_phdr(image, 64, 4, 0, ELF_HDR_VADDR, ELF_HDR_SIZE)
    _write_phdr(image, 64 + 56, 6, ELF_HDR_SIZE, RAM_BASE, RAM_SIZE)
    _write_phdr(image, 64 + 112, 5, code_file_off, CODE_BASE, CODE_SEG_SIZE)

    a1 = len(input_words)
    a2 = cmd
    a3, a4, a5 = args
    a6, a7 = OUT_BASE, EFFECT_BASE
    out_bytes = out_words * 8
    eff_bytes = max_effects * 32

    init_regs = [
        HALT_ADDR, INIT_SP, IN_BASE, a1, a2, a3, a4, a5, a6, a7, out_bytes, eff_bytes,
    ]
    for idx, val in enumerate(init_regs):
        struct.pack_into("<Q", image, INIT_TABLE_FILE_OFF + idx * 8, val & MASK64)

    for idx, val in enumerate(input_words):
        struct.pack_into("<Q", image, ELF_HDR_SIZE + idx * 8, val & MASK64)

    for idx, w in enumerate(words):
        struct.pack_into("<I", image, code_file_off + idx * 4, w & 0xFFFFFFFF)

    start_off = code_file_off + (START_ADDR - CODE_BASE)
    struct.pack_into("<I", image, start_off, JAL(0, BOOTSTRAP_ADDR - START_ADDR))

    halt_stub: List[int] = [
        LUI(5, RAM_BASE >> 12),
        SD(5, 10, RET_SAVE_A0_OFF),
        SD(5, 11, RET_SAVE_A1_OFF),
        SD(5, 12, RET_SAVE_A2_OFF),
        ADDI(10, 0, 1),
        ADDI(11, 5, RET_SAVE_A0_OFF),
        ADDI(12, 0, 24),
        ADDI(17, 0, 64),
        STUB_ECALL,
    ]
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


def exec_elf_qemu(elf_bytes: bytes, timeout_s: float = 15.0) -> bytes:
    qemu_bin = shutil.which("qemu-riscv64")
    bwrap_bin = shutil.which("bwrap")
    if not qemu_bin or not bwrap_bin:
        raise RuntimeError("qemu-riscv64 and bwrap must both be installed on PATH")
    with tempfile.NamedTemporaryFile(prefix="wrela_v4e2e_", suffix=".elf", delete=False) as tf:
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


def run_machine_qemu(
    words: Sequence[int],
    input_words: Sequence[int],
    *,
    cmd: int = 0,
    args: Tuple[int, int, int] = (0, 0, 0),
    out_words: int = 0,
    max_effects: int = 0,
) -> Tuple[int, int, int, List[int], List[Tuple[int, int, int, int]]]:
    elf = build_static_elf64_machine(
        words, input_words, cmd=cmd, args=args, out_words=out_words, max_effects=max_effects
    )
    raw = exec_elf_qemu(elf)
    status, reply, eff_cnt = struct.unpack_from("<QQQ", raw, 0)
    post = list(struct.unpack_from(f"<{out_words}Q", raw, 24)) if out_words > 0 else []
    effs: List[Tuple[int, int, int, int]] = []
    if max_effects > 0:
        eff_off = 24 + out_words * 8
        for i in range(min(eff_cnt, max_effects)):
            effs.append(struct.unpack_from("<4Q", raw, eff_off + i * 32))
    return status, reply, eff_cnt, post, effs


# ---------------------------------------------------------------------------
# Exact Challenge.lean Emitter via Real `crates/wrela-spec`
# ---------------------------------------------------------------------------

_EMITTER_RS = r'''
use std::{env, fs};
use wrela_spec::{check_source, CostBound};

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 5 {
        eprintln!("usage: emit_ext_helper <defaults.wrela> <spec.wrela> <prog.bin> <cost_csv>");
        std::process::exit(2);
    }
    let defaults = fs::read(&args[1]).expect("read defaults");
    let src = fs::read_to_string(&args[2]).expect("read spec");
    let bin = fs::read(&args[3]).expect("read prog.bin");
    assert!(bin.len() % 4 == 0 && !bin.is_empty(), "invalid prog.bin length");
    let mut words = Vec::with_capacity(bin.len() / 4);
    for ch in bin.chunks_exact(4) {
        words.push(u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]));
    }
    let cost = CostBound::parse(&args[4]).expect("parse CostBound");
    let checked = check_source(&src, &defaults).unwrap_or_else(|e| {
        eprintln!("check_source failed: {e}");
        std::process::exit(1);
    });
    let chal = checked
        .emit_ext_challenge_lean(&words, &cost)
        .unwrap_or_else(|e| {
            eprintln!("emit_ext_challenge_lean failed: {e}");
            std::process::exit(1);
        });
    let spec_term = checked.emit_ext_spec_lean().expect("emit_ext_spec_lean");
    let deploy_term = checked
        .emit_ext_deploy_budget_lean()
        .expect("emit_ext_deploy_budget_lean");
    println!("<<<WRELA_SPEC_TERM>>>");
    println!("{spec_term}");
    println!("<<<WRELA_DEPLOY_TERM>>>");
    println!("{deploy_term}");
    println!("<<<WRELA_CHALLENGE_LEAN>>>");
    print!("{chal}");
}
'''


class WrelaSpecEmitter:
    """Compiles a tiny ephemeral Rust helper linked against `crates/wrela-spec` to emit
    the EXACT `ExtSpec`, `DeployBudgetExtSpec`, and `Challenge.lean` from `emit_ext_challenge_lean`."""

    def __init__(self, repo_root: Path) -> None:
        self.repo_root = repo_root
        self._tmp_dir = Path(tempfile.mkdtemp(prefix="wrela_v4e2e_emit_"))
        self._bin_path = self._tmp_dir / "emit_ext_helper"
        self._built = False

    def close(self) -> None:
        shutil.rmtree(self._tmp_dir, ignore_errors=True)

    def _ensure_built(self) -> None:
        if self._built:
            return
        src_rs = self._tmp_dir / "emit_ext_helper.rs"
        src_rs.write_text(_EMITTER_RS, encoding="utf-8")

        def _try_rustc(rlib_p: Path, deps_p: Path) -> subprocess.CompletedProcess[str]:
            return subprocess.run(
                [
                    "rustc",
                    "--edition", "2024",
                    "-L", f"dependency={deps_p}",
                    "--extern", f"wrela_spec={rlib_p}",
                    str(src_rs),
                    "-o", str(self._bin_path),
                ],
                cwd=self.repo_root,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )

        target_candidates = []
        if os.environ.get("CARGO_TARGET_DIR"):
            target_candidates.append(Path(os.environ["CARGO_TARGET_DIR"]) / "debug")
        target_candidates.append(self.repo_root / "target" / "debug")
        for dbg_dir in target_candidates:
            rlib_c = dbg_dir / "libwrela_spec.rlib"
            deps_c = dbg_dir / "deps"
            if rlib_c.is_file() and deps_c.is_dir():
                rproc = _try_rustc(rlib_c, deps_c)
                if rproc.returncode == 0:
                    self._built = True
                    return

        proc = subprocess.run(
            ["cargo", "build", "--lib", "-p", "wrela-spec"],
            cwd=self.repo_root,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"cargo build --lib -p wrela-spec failed:\n{proc.stdout}")
        base_dbg = Path(os.environ["CARGO_TARGET_DIR"]) / "debug" if os.environ.get("CARGO_TARGET_DIR") else (self.repo_root / "target" / "debug")
        rlib = base_dbg / "libwrela_spec.rlib"
        deps_dir = base_dbg / "deps"
        if not rlib.is_file():
            raise RuntimeError(f"missing {rlib}")
        rproc = _try_rustc(rlib, deps_dir)
        if rproc.returncode != 0:
            raise RuntimeError(f"rustc emit_ext_helper failed:\n{rproc.stdout}")
        self._built = True

    def emit(self, spec_path: Path, prog_bin: Path, cost_csv: str) -> Tuple[str, str, str]:
        self._ensure_built()
        proc = subprocess.run(
            [
                str(self._bin_path),
                str(self.repo_root / "wrela" / "defaults.wrela"),
                str(spec_path),
                str(prog_bin),
                cost_csv,
            ],
            cwd=self.repo_root,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"emit_ext_helper failed on {spec_path}: {proc.stderr}")
        out = proc.stdout
        m1 = out.index("<<<WRELA_SPEC_TERM>>>\n") + len("<<<WRELA_SPEC_TERM>>>\n")
        m2 = out.index("\n<<<WRELA_DEPLOY_TERM>>>\n")
        m3 = m2 + len("\n<<<WRELA_DEPLOY_TERM>>>\n")
        m4 = out.index("\n<<<WRELA_CHALLENGE_LEAN>>>\n")
        m5 = m4 + len("\n<<<WRELA_CHALLENGE_LEAN>>>\n")
        return out[m1:m2], out[m3:m4], out[m5:]


# ---------------------------------------------------------------------------
# Hygiene Audit, Binary Parity, & 6-Kernel `lake comparator --paranoid`
# ---------------------------------------------------------------------------


def _strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


FORBIDDEN_PATTERNS: List[Tuple[str, re.Pattern[str]]] = [
    ("sorry",          re.compile(r"\bsorry\b")),
    ("admit",          re.compile(r"\badmit\b")),
    ("native_decide",  re.compile(r"\bnative_decide\b")),
    ("bv_decide",      re.compile(r"\bbv_decide\b")),
    ("Float",          re.compile(r"\bFloat\b")),
    ("axiom",          re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("@[extern",       re.compile(r"@\[\s*extern\b")),
    ("unsafe",         re.compile(r"(?m)^\s*unsafe\b")),
    ("partial",        re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\b")),
    ("opaque",         re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
]


def audit_solution_hygiene(sol_path: Path) -> List[str]:
    cleaned = _strip_lean_comments(sol_path.read_text(encoding="utf-8"))
    errs: List[str] = []
    for name, pat in FORBIDDEN_PATTERNS:
        if pat.search(cleaned):
            errs.append(f"{sol_path.name}: forbidden token `{name}` found")
    return errs


def extract_ndjson_axioms(ndjson_path: Path) -> List[str]:
    name_by_id: Dict[int, str] = {}
    axiom_ids: List[int] = []
    with ndjson_path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            rec = json.loads(line)
            if "in" in rec:
                nid = rec["in"]
                if "str" in rec:
                    pre = name_by_id.get(rec["str"]["pre"], "")
                    seg = rec["str"]["str"]
                    name_by_id[nid] = f"{pre}.{seg}" if pre else seg
                elif "num" in rec:
                    pre = name_by_id.get(rec["num"]["pre"], "")
                    num = rec["num"]["i"]
                    name_by_id[nid] = f"{pre}.{num}" if pre else str(num)
            elif "axiom" in rec:
                axiom_ids.append(rec["axiom"]["name"])
    return sorted({name_by_id.get(nid, f"<id:{nid}>") for nid in axiom_ids})


def get_lean_env() -> Tuple[str, str]:
    sysroot = subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=REPO_ROOT, text=True
    ).strip()
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=REPO_ROOT, text=True
    ).strip()
    return sysroot, lean_path


def _bwrap_cmd(
    work_dir: Path,
    writable: bool,
    sysroot: str,
    lean_path: str,
    cmd_args: Sequence[str],
) -> List[str]:
    bwrap_bin = shutil.which("bwrap")
    if not bwrap_bin:
        raise RuntimeError("bwrap not found on PATH")
    args: List[str] = [bwrap_bin, "--ro-bind", "/", "/"]
    for m in ("/home", "/root", "/run", "/run/user", "/var", "/tmp"):
        if os.path.exists(m):
            args.extend(["--tmpfs", m])
    args.extend(["--dir", "/tmp/home", "--dev", "/dev", "--proc", "/proc", "--clearenv"])
    readable: Set[str] = set()
    for p in [sysroot, *lean_path.split(":")]:
        if p and os.path.exists(p):
            readable.add(p)
            real = os.path.realpath(p)
            if os.path.exists(real):
                readable.add(real)
    for p in sorted(readable):
        args.extend(["--ro-bind", p, p])
    args.extend(["--bind" if writable else "--ro-bind", str(work_dir), str(work_dir)])
    full_lean_path = f"{sysroot}/lib/lean:{lean_path}:{work_dir}"
    args.extend([
        "--setenv", "PATH", f"/usr/bin:/bin:{sysroot}/bin",
        "--setenv", "LEAN_PATH", full_lean_path,
        "--setenv", "LEAN_SYSROOT", sysroot,
        "--setenv", "HOME", "/tmp/home",
        "--unshare-all",
        "--hostname", "wrela-sandbox",
        "--new-session",
        "--die-with-parent",
        "--chdir", str(work_dir),
        "--",
        *cmd_args,
    ])
    return args


@dataclasses.dataclass
class ComparatorResult:
    label: str
    ok: bool
    elapsed_s: float
    sandboxed: bool
    compare_statements: str
    check_axioms: str
    axioms: List[str]
    kernel_judgements: Dict[str, str]
    error: Optional[str] = None


def verify_comparator_6kernel(
    label: str,
    challenge_lean: str,
    solution_lean: str,
    sysroot: str,
    lean_path: str,
    *,
    def_names: Sequence[str] = CHALLENGE_DEF_NAMES,
    thm_names: Sequence[str] = CHALLENGE_THEOREM_NAMES,
) -> ComparatorResult:
    """Compile Challenge.lean & Solution.lean (Solution inside bwrap), export cones via
    `leanexport`, audit axioms, and run `lake comparator --paranoid --json` (all 6/6 kernels!)."""
    t0 = time.monotonic()
    tmp_root = Path(tempfile.mkdtemp(prefix=f"wrela_v4e2e_cmp_{label}_"))
    try:
        ch_dir = tmp_root / "ch"
        sol_dir = tmp_root / "sol"
        cmp_dir = tmp_root / "cmp"
        ch_dir.mkdir()
        sol_dir.mkdir()
        cmp_dir.mkdir()

        ch_file = ch_dir / "Challenge.lean"
        sol_file = sol_dir / "Solution.lean"
        ch_file.write_text(challenge_lean, encoding="utf-8")
        sol_file.write_text(solution_lean, encoding="utf-8")

        lean_bin = f"{sysroot}/bin/lean"
        export_bin = f"{sysroot}/bin/leanexport"
        lake_bin = f"{sysroot}/bin/lake"

        # 1. Compile & export Challenge.lean (trusted)
        ch_env = os.environ.copy()
        ch_env["LEAN_PATH"] = f"{sysroot}/lib/lean:{lean_path}:{ch_dir}"
        p_ch = subprocess.run(
            [lean_bin, "-o", str(ch_dir / "Challenge.olean"), str(ch_file)],
            cwd=ch_dir, env=ch_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, timeout=300,
        )
        if p_ch.returncode != 0:
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=False, compare_statements="challenge_compile_failed",
                check_axioms="skipped", axioms=[], kernel_judgements={},
                error=f"Challenge compile failed:\n{p_ch.stdout[-2500:]}",
            )
        ch_ndjson = cmp_dir / "challenge.ndjson"
        with ch_ndjson.open("w", encoding="utf-8") as fh:
            p_che = subprocess.run(
                [export_bin, "Challenge", "--", *LEAN_SPECIAL_CONSTS,
                 *def_names, *thm_names],
                cwd=ch_dir, env=ch_env, stdout=fh, stderr=subprocess.PIPE,
                text=True, timeout=300,
            )
        if p_che.returncode != 0:
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=False, compare_statements="challenge_export_failed",
                check_axioms="skipped", axioms=[], kernel_judgements={},
                error=f"Challenge export failed:\n{p_che.stderr[-2000:]}",
            )

        # 2. Compile & export Solution.lean inside hardened bwrap sandbox
        p_sol = subprocess.run(
            _bwrap_cmd(sol_dir, True, sysroot, lean_path,
                       [lean_bin, "-o", str(sol_dir / "Solution.olean"), str(sol_file)]),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=300,
        )
        if p_sol.returncode != 0:
            err_lines = [ln for ln in p_sol.stdout.splitlines() if "error" in ln or "⊢" in ln or "case " in ln]
            snippet = "\n".join(err_lines[:80]) if err_lines else p_sol.stdout[:6000]
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=True, compare_statements="solution_compile_failed",
                check_axioms="skipped", axioms=[], kernel_judgements={},
                error=f"Solution compile failed:\n{snippet}",
            )
        sol_warnings = [ln for ln in p_sol.stdout.splitlines() if "warning:" in ln.lower()]
        if sol_warnings:
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=True, compare_statements="solution_warnings",
                check_axioms="skipped", axioms=[], kernel_judgements={},
                error="Solution emitted Lean warnings:\n" + "\n".join(sol_warnings[:40]),
            )
        sol_ndjson = cmp_dir / "solution.ndjson"
        with sol_ndjson.open("w", encoding="utf-8") as fh:
            p_sole = subprocess.run(
                _bwrap_cmd(sol_dir, False, sysroot, lean_path,
                           [export_bin, "Solution", "--", *LEAN_SPECIAL_CONSTS,
                            *def_names, *thm_names]),
                stdout=fh, stderr=subprocess.PIPE, text=True, timeout=300,
            )
        if p_sole.returncode != 0:
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=True, compare_statements="solution_export_failed",
                check_axioms="skipped", axioms=[], kernel_judgements={},
                error=f"Solution export failed:\n{p_sole.stderr[-2000:]}",
            )

        axioms = extract_ndjson_axioms(sol_ndjson)
        bad_ax = sorted(set(axioms) - set(PERMITTED_AXIOMS))
        if bad_ax:
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=True, compare_statements="skipped",
                check_axioms="forbidden_axioms", axioms=axioms, kernel_judgements={},
                error=f"forbidden axioms in Solution NDJSON: {bad_ax}",
            )

        # 3. Run all 6/6 independent paranoid kernels in parallel inside hardened `bwrap`!
        shutil.copy2(REPO_ROOT / "lean-toolchain", cmp_dir / "lean-toolchain")
        shutil.copy2(REPO_ROOT / "lake-manifest.json", cmp_dir / "lake-manifest.json")
        (cmp_dir / "lakefile.toml").write_text('name = "domains_e2e_cmp"\nversion = "0.1.0"\n', encoding="utf-8")
        cfg = {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "definition_names": list(def_names),
            "theorem_names": list(thm_names),
            "permitted_axioms": PERMITTED_AXIOMS,
        }
        cfg_path = cmp_dir / "comparator.json"
        cfg_path.write_text(json.dumps(cfg, indent=2), encoding="utf-8")

        try:
            payload = p6k.run_parallel_six_kernels_comparator(
                REPO_ROOT,
                sysroot,
                cfg_path,
                ch_ndjson,
                sol_ndjson,
                cmp_dir,
                lake_bin=lake_bin,
                cwd=cmp_dir,
                timeout=600,
            )
            cmp_rc = int(payload.get("_returncode", 0))
        except Exception as exc:
            return ComparatorResult(
                label=label, ok=False, elapsed_s=time.monotonic() - t0,
                sandboxed=False, compare_statements="runner_error",
                check_axioms="runner_error", axioms=axioms, kernel_judgements={},
                error=f"parallel 6-kernel comparator failed: {exc}",
            )

        judgement = payload.get("judgement")
        sandboxed = bool(payload.get("sandboxed", False))
        report = payload.get("report", {})
        cmp_stmt = (report.get("compare_statements") or {}).get("judgement", "missing")
        chk_ax = (report.get("check_axioms") or {}).get("judgement", "missing")
        k_reports = report.get("kernel_reports") or {}
        k_judgements = {k: (k_reports.get(k) or {}).get("judgement", "missing") for k in EXPECTED_KERNELS}

        all_ok = (
            cmp_rc == 0
            and judgement == "accepted"
            and sandboxed
            and cmp_stmt == "success"
            and chk_ax == "success"
            and all(v == "success" for v in k_judgements.values())
        )
        err = None if all_ok else (
            f"comparator rejected: rc={cmp_rc}, judgement={judgement}, "
            f"sandboxed={sandboxed}, compare_statements={cmp_stmt}, check_axioms={chk_ax}, "
            f"kernels={k_judgements}, detail={json.dumps(report)[:1500]}"
        )
        return ComparatorResult(
            label=label, ok=all_ok, elapsed_s=time.monotonic() - t0,
            sandboxed=sandboxed, compare_statements=cmp_stmt, check_axioms=chk_ax,
            axioms=axioms, kernel_judgements=k_judgements, error=err,
        )
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


@dataclasses.dataclass
class TryProofResult:
    ok: bool
    elapsed_s: float
    axioms: List[str]
    warnings: List[str]
    error: Optional[str] = None


@dataclasses.dataclass
class AdmitResult:
    accepted: bool
    elapsed_s: float
    returncode: int
    sandboxed: bool
    kernels_ok: int
    kernels_total: int
    kernel_judgements: Dict[str, str]
    receipt_id: Optional[str] = None
    behavior_id: Optional[str] = None
    bin_digest: Optional[str] = None
    promoted_head_record: Optional[str] = None
    error: Optional[str] = None


def _find_wrela_bin(repo_root: Path) -> Path:
    """Locate the release `wrela` CLI binary (building it if not yet built)."""
    rel = repo_root / "target" / "release" / "wrela"
    if rel.is_file() and os.access(rel, os.X_OK):
        return rel
    dbg = repo_root / "target" / "debug" / "wrela"
    if dbg.is_file() and os.access(dbg, os.X_OK):
        return dbg
    on_path = shutil.which("wrela")
    if on_path:
        return Path(on_path)
    bproc = subprocess.run(
        ["cargo", "build", "--release", "--bin", "wrela"],
        cwd=repo_root,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if bproc.returncode != 0 or not rel.is_file():
        raise RuntimeError(f"cargo build --release --bin wrela failed:\n{bproc.stdout[-3000:]}")
    return rel


def _parse_try_proof_axioms(stdout_text: str) -> List[str]:
    found: Set[str] = set()
    for match in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", stdout_text):
        for tok in match.group(1).split(","):
            ax = tok.strip()
            if ax:
                found.add(ax)
    return sorted(found)


def run_wrela_try_proof(
    wrela_bin: Path,
    spec_path: Path,
    prog_path: Path,
    cost_csv: str,
    sol_path: Path,
    cas_dir: Path,
) -> TryProofResult:
    """Run live `wrela try-proof --json`, auditing ok=true, zero warnings, and axioms."""
    t0 = time.monotonic()
    proc = subprocess.run(
        [
            str(wrela_bin),
            "try-proof",
            "--spec", str(spec_path),
            "--bin", str(prog_path),
            "--cost", cost_csv,
            "--solution-lean", str(sol_path),
            "--root", str(REPO_ROOT),
            "--cas", str(cas_dir),
            "--json",
        ],
        cwd=REPO_ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=300,
    )
    elapsed = time.monotonic() - t0
    raw = proc.stdout.strip()
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError as exc:
        return TryProofResult(
            ok=False, elapsed_s=elapsed, axioms=[], warnings=[],
            error=f"wrela try-proof JSON parse failed (rc={proc.returncode}, {exc}): "
                  f"stdout={raw[-1200:]} stderr={proc.stderr[-1200:]}",
        )
    lean_out = str(payload.get("stdout") or "")
    lean_err = str(payload.get("stderr") or "")
    warnings = [
        ln for ln in (lean_out + "\n" + lean_err + "\n" + proc.stderr).splitlines()
        if "warning:" in ln.lower()
    ]
    axioms = _parse_try_proof_axioms(lean_out)
    bad_ax = sorted(set(axioms) - set(PERMITTED_AXIOMS))
    missing_checks = [
        thm for thm in CHALLENGE_THEOREM_NAMES
        if f"_check_thm_{thm}" not in lean_out
    ]
    ok = (
        proc.returncode == 0
        and payload.get("ok") is True
        and not warnings
        and not bad_ax
        and not missing_checks
    )
    err: Optional[str] = None
    if not ok:
        parts = [f"rc={proc.returncode}", f"ok={payload.get('ok')}"]
        if warnings:
            parts.append(f"warnings={warnings[:10]}")
        if bad_ax:
            parts.append(f"forbidden_axioms={bad_ax}")
        if missing_checks:
            parts.append(f"missing_checks={missing_checks}")
        if lean_err:
            parts.append(f"lean_stderr={lean_err[-1200:]}")
        if proc.stderr:
            parts.append(f"cli_stderr={proc.stderr[-1200:]}")
        err = "; ".join(parts)
    return TryProofResult(ok=ok, elapsed_s=elapsed, axioms=axioms, warnings=warnings, error=err)


def run_wrela_admit(
    wrela_bin: Path,
    spec_path: Path,
    prog_path: Path,
    cost_csv: str,
    sol_path: Path,
    cas_dir: Path,
    *,
    promote: bool,
) -> AdmitResult:
    """Run live `wrela admit [--promote] --cas <tmp> --json` across 6/6 paranoid Lean kernels."""
    t0 = time.monotonic()
    cmd = [
        str(wrela_bin),
        "admit",
        "--spec", str(spec_path),
        "--bin", str(prog_path),
        "--cost", cost_csv,
        "--solution-lean", str(sol_path),
        "--root", str(REPO_ROOT),
        "--cas", str(cas_dir),
        "--json",
    ]
    if promote:
        cmd.append("--promote")
    proc = subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=600,
    )
    elapsed = time.monotonic() - t0
    raw = proc.stdout.strip()
    if proc.returncode != 0:
        detail = (proc.stderr.strip() or raw)[-1200:]
        return AdmitResult(
            accepted=False,
            elapsed_s=elapsed,
            returncode=proc.returncode,
            sandboxed=False,
            kernels_ok=0,
            kernels_total=len(EXPECTED_KERNELS),
            kernel_judgements={},
            error=detail,
        )
    try:
        payload = json.loads(raw)
    except json.JSONDecodeError as exc:
        return AdmitResult(
            accepted=False,
            elapsed_s=elapsed,
            returncode=proc.returncode,
            sandboxed=False,
            kernels_ok=0,
            kernels_total=len(EXPECTED_KERNELS),
            kernel_judgements={},
            error=f"wrela admit JSON parse failed ({exc}): stdout={raw[-1200:]} stderr={proc.stderr[-1200:]}",
        )
    verdict = payload.get("verdict") or {}
    k_details = verdict.get("kernel_details") or []
    by_name = {str(item.get("name")): item for item in k_details}
    k_judgements = {
        k: str((by_name.get(k) or {}).get("judgement", "missing"))
        for k in EXPECTED_KERNELS
    }
    all_kernels_pass = all(
        (by_name.get(k) or {}).get("passed") is True and k_judgements[k] == "success"
        for k in EXPECTED_KERNELS
    )
    sandboxed = bool(verdict.get("sandboxed", False))
    kernels_ok = int(verdict.get("kernels_ok", 0))
    kernels_total = int(verdict.get("kernels_total", 0))
    receipt_id = payload.get("receipt_id")
    behavior_id = payload.get("behavior_id")
    bin_digest = payload.get("bin_digest")
    promoted_head = payload.get("promoted_head_record")
    accepted = (
        verdict.get("accepted") is True
        and sandboxed
        and kernels_ok == len(EXPECTED_KERNELS)
        and kernels_total == len(EXPECTED_KERNELS)
        and all_kernels_pass
        and bool(receipt_id)
        and bool(behavior_id)
        and bool(bin_digest)
        and (not promote or bool(promoted_head))
    )
    err = None if accepted else (
        f"admit verdict incomplete: accepted={verdict.get('accepted')} sandboxed={sandboxed} "
        f"kernels={kernels_ok}/{kernels_total} judgements={k_judgements} "
        f"promoted_head={promoted_head} failure={verdict.get('failure_stage')}:{verdict.get('failure_reason')}"
    )
    return AdmitResult(
        accepted=accepted,
        elapsed_s=elapsed,
        returncode=proc.returncode,
        sandboxed=sandboxed,
        kernels_ok=kernels_ok,
        kernels_total=kernels_total,
        kernel_judgements=k_judgements,
        receipt_id=receipt_id,
        behavior_id=behavior_id,
        bin_digest=bin_digest,
        promoted_head_record=promoted_head,
        error=err,
    )


# ---------------------------------------------------------------------------
# Target 1: `self_stab_counter` (`specs/machines/self_stab_counter.wrela`)
# ---------------------------------------------------------------------------


def build_self_stab_words() -> List[int]:
    """106-word RV64IM binary for `specs/machines/self_stab_counter.wrela`.

    Handles:
      - cmd = 0: scrub() — 3 branches:
          * valid_now && clean == 1: unchanged, 0 effects, ok(counter)
          * !valid_now: clamp to min(counter, 1000), set (clamped, clamped, parity, 0),
                        emit fault_detected(old_counter, old_mirror) [tag 0], ok(clamped)
          * valid_now && clean != 1: set clean = 1, emit fault_repaired(counter) [tag 1], ok(counter)
      - cmd = 1: increment() — requires clean==1, counter<1000, counter==mirror, parity==bit_parity(counter)
      - cmd = 2: reset() — unconditionally resets to [0, 0, 0, 1], ok(())
      - cmd >= 3: atomic reject (status=1, unchanged state, 0 effects).
    """
    words: List[int] = []
    labels: Dict[str, int] = {}
    fixups: List[Tuple[int, str, int, int, str]] = []

    def lbl(name: str) -> None: labels[name] = len(words)
    def emit(w: int) -> None: words.append(w)
    def br(kind: str, r1: int, r2: int, target: str) -> None:
        fixups.append((len(words), kind, r1, r2, target))
        words.append(0)
    def jal(rd: int, target: str) -> None:
        fixups.append((len(words), "JAL", rd, 0, target))
        words.append(0)

    # 0..4: load 4 state words & dispatch cmd == 0
    emit(LD(5, 10, 0))           # 0:  counter
    emit(LD(6, 10, 8))           # 1:  mirror
    emit(LD(7, 10, 16))          # 2:  parity
    emit(LD(28, 10, 24))         # 3:  clean
    br("BNE", 12, 0, "cmd_not_0")  # 4

    # cmd == 0: scrub()
    emit(ADDI(29, 5, 0))         # 5
    jal(3, "calc_parity")        # 6:  x29 = bitParity64(counter)
    emit(ADDI(30, 0, 1000))      # 7:  MAX_COUNT = 1000
    br("BLTU", 30, 5, "scrub_repair_clamp")  # 8
    br("BNE", 5, 6, "scrub_repair_keep")     # 9
    br("BNE", 7, 29, "scrub_repair_keep")    # 10
    emit(ADDI(31, 0, 1))                     # 11
    br("BNE", 28, 31, "scrub_promote")       # 12

    # Branch A: valid_now && clean == 1 (indices 13..20)
    emit(SD(16, 5, 0))           # 13
    emit(SD(16, 6, 8))           # 14
    emit(SD(16, 7, 16))          # 15
    emit(SD(16, 28, 24))         # 16
    emit(ADDI(10, 0, 0))         # 17
    emit(ADDI(11, 5, 0))         # 18
    emit(ADDI(12, 0, 0))         # 19
    emit(JALR(0, 1, 0))          # 20

    # Branch C: valid_now && clean != 1 (indices 21..33)
    lbl("scrub_promote")         # 21
    emit(ADDI(28, 0, 1))         # 21: clean = 1 (also tag 1 = fault_repaired)
    emit(SD(17, 28, 0))          # 22: eff.tag = 1
    emit(SD(17, 5, 8))           # 23: eff.arg0 = counter
    emit(SD(17, 0, 16))          # 24: eff.arg1 = 0
    emit(SD(17, 0, 24))          # 25: eff.arg2 = 0
    emit(SD(16, 5, 0))           # 26
    emit(SD(16, 5, 8))           # 27
    emit(SD(16, 29, 16))         # 28
    emit(SD(16, 28, 24))         # 29
    emit(ADDI(10, 0, 0))         # 30
    emit(ADDI(11, 5, 0))         # 31
    emit(ADDI(12, 0, 1))         # 32: 1 effect
    emit(JALR(0, 1, 0))          # 33

    # Branch B1: counter > 1000 (indices 34..40)
    lbl("scrub_repair_clamp")    # 34
    emit(SD(17, 0, 0))           # 34: eff.tag = 0 (fault_detected)
    emit(SD(17, 5, 8))           # 35: eff.arg0 = old_counter
    emit(SD(17, 6, 16))          # 36: eff.arg1 = old_mirror
    emit(SD(17, 0, 24))          # 37: eff.arg2 = 0
    emit(ADDI(5, 0, 1000))       # 38: clamped = 1000
    emit(ADDI(29, 0, 0))         # 39: bit_parity(1000) = 0
    jal(0, "scrub_repair_write") # 40

    # Branch B2: counter <= 1000, mirror/parity mismatch (indices 41..44)
    lbl("scrub_repair_keep")     # 41
    emit(SD(17, 0, 0))           # 41: eff.tag = 0 (fault_detected)
    emit(SD(17, 5, 8))           # 42: eff.arg0 = old_counter
    emit(SD(17, 6, 16))          # 43: eff.arg1 = old_mirror
    emit(SD(17, 0, 24))          # 44: eff.arg2 = 0

    # Shared repair epilogue (indices 45..52)
    lbl("scrub_repair_write")    # 45
    emit(SD(16, 5, 0))           # 45
    emit(SD(16, 5, 8))           # 46
    emit(SD(16, 29, 16))         # 47
    emit(SD(16, 0, 24))          # 48: clean = 0
    emit(ADDI(10, 0, 0))         # 49
    emit(ADDI(11, 5, 0))         # 50
    emit(ADDI(12, 0, 1))         # 51: 1 effect
    emit(JALR(0, 1, 0))          # 52

    # cmd != 0 (indices 53..54)
    lbl("cmd_not_0")             # 53
    emit(ADDI(31, 0, 1))         # 53
    br("BNE", 12, 31, "check_cmd2")  # 54

    # cmd == 1: increment() (indices 55..72)
    br("BNE", 28, 31, "reject")  # 55
    emit(ADDI(30, 0, 1000))      # 56
    br("BGEU", 5, 30, "reject")  # 57
    br("BNE", 5, 6, "reject")    # 58
    emit(ADDI(29, 5, 0))         # 59
    jal(3, "calc_parity")        # 60
    br("BNE", 7, 29, "reject")   # 61
    emit(ADDI(5, 5, 1))          # 62
    emit(ADDI(29, 5, 0))         # 63
    jal(3, "calc_parity")        # 64
    emit(SD(16, 5, 0))           # 65
    emit(SD(16, 5, 8))           # 66
    emit(SD(16, 29, 16))         # 67
    emit(SD(16, 28, 24))         # 68
    emit(ADDI(10, 0, 0))         # 69
    emit(ADDI(11, 5, 0))         # 70
    emit(ADDI(12, 0, 0))         # 71
    emit(JALR(0, 1, 0))          # 72

    # cmd == 2: reset() (indices 73..83)
    lbl("check_cmd2")            # 73
    emit(ADDI(31, 0, 2))         # 73
    br("BNE", 12, 31, "reject")  # 74
    emit(ADDI(28, 0, 1))         # 75
    emit(SD(16, 0, 0))           # 76
    emit(SD(16, 0, 8))           # 77
    emit(SD(16, 0, 16))          # 78
    emit(SD(16, 28, 24))         # 79
    emit(ADDI(10, 0, 0))         # 80
    emit(ADDI(11, 0, 0))         # 81
    emit(ADDI(12, 0, 0))         # 82
    emit(JALR(0, 1, 0))          # 83

    # reject (indices 84..91)
    lbl("reject")                # 84
    emit(SD(16, 5, 0))           # 84
    emit(SD(16, 6, 8))           # 85
    emit(SD(16, 7, 16))          # 86
    emit(SD(16, 28, 24))         # 87
    emit(ADDI(10, 0, 1))         # 88
    emit(ADDI(11, 0, 0))         # 89
    emit(ADDI(12, 0, 0))         # 90
    emit(JALR(0, 1, 0))          # 91

    # calc_parity subroutine (indices 92..105)
    lbl("calc_parity")           # 92
    emit(SRLI(31, 29, 32))       # 92
    emit(XOR(29, 29, 31))        # 93
    emit(SRLI(31, 29, 16))       # 94
    emit(XOR(29, 29, 31))        # 95
    emit(SRLI(31, 29, 8))        # 96
    emit(XOR(29, 29, 31))        # 97
    emit(SRLI(31, 29, 4))        # 98
    emit(XOR(29, 29, 31))        # 99
    emit(SRLI(31, 29, 2))        # 100
    emit(XOR(29, 29, 31))        # 101
    emit(SRLI(31, 29, 1))        # 102
    emit(XOR(29, 29, 31))        # 103
    emit(ANDI(29, 29, 1))        # 104
    emit(JALR(0, 3, 0))          # 105

    for idx, kind, r1, r2, target in fixups:
        delta = (labels[target] - idx) * 4
        if kind == "BNE": words[idx] = BNE(r1, r2, delta)
        elif kind == "BLTU": words[idx] = BLTU(r1, r2, delta)
        elif kind == "BGEU": words[idx] = BGEU(r1, r2, delta)
        elif kind == "JAL": words[idx] = JAL(r1, delta)
        else: raise AssertionError(kind)
    return words


SELF_STAB_COST = LinearCost(alu_n=0, alu_c=34, mem_n=0, mem_c=12, br_n=0, br_c=11, md_n=0, md_c=0)


def generate_self_stab_solution(spec_term: str, deploy_term: str, words: Sequence[int]) -> str:
    prefix = "WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine "
    assert spec_term.startswith(prefix), "unexpected spec_term prefix for self_stab_counter"
    machine_term = spec_term[len(prefix):]
    words_lit = fmt_words_lean(words)
    cost_lit = SELF_STAB_COST.to_lean_literal()

    return f"""import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.RelationsAndOwnership

def candidateWords : List (BitVec 32) := {words_lit}

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lit}

theorem candidate_words_exact :
    candidateWords = {words_lit} := rfl

theorem candidate_cost_exact :
    candidateCostBound = {cost_lit} := rfl

private def selfStabMachine : ExtMachineSpec := {machine_term}

private def selfStabDeploy : DeployBudgetExtSpec := {deploy_term}

/-! ## 1. Bit-Exact Proof: 6-Fold XOR Parity == `popcount(w) % 2` -/

private def bitParity64 (w : Word) : Word :=
  let w1 := w ^^^ BitVec.ushiftRight w 32
  let w2 := w1 ^^^ BitVec.ushiftRight w1 16
  let w3 := w2 ^^^ BitVec.ushiftRight w2 8
  let w4 := w3 ^^^ BitVec.ushiftRight w3 4
  let w5 := w4 ^^^ BitVec.ushiftRight w4 2
  let w6 := w5 ^^^ BitVec.ushiftRight w5 1
  w6 &&& BitVec.signExtend 64 1#12

private def xorRange (w : Word) (lo : Nat) : Nat → Bool
  | 0       => false
  | len + 1 => xorRange w lo len ^^ w.getLsbD (lo + len)

private theorem xorRange_add (w : Word) (lo a b : Nat) :
    xorRange w lo (a + b) = (xorRange w lo a ^^ xorRange w (lo + a) b) := by
  induction b with
  | zero => simp [xorRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have h2 : lo + (a + b) = (lo + a) + b := by omega
    rw [h1, xorRange, xorRange, ih, h2, Bool.xor_assoc]

private theorem xorRange_fold (w : Word) (k lo n : Nat) (hbound : lo + n + k ≤ 64) :
    xorRange (w ^^^ BitVec.ushiftRight w k) lo n =
      (xorRange w lo n ^^ xorRange w (lo + k) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorRange
    rw [ih (by omega)]
    have hlt : lo + n < 64 := by omega
    have hbit : (w ^^^ BitVec.ushiftRight w k).getLsbD (lo + n) =
        (w.getLsbD (lo + n) ^^ w.getLsbD (lo + k + n)) := by
      change (w ^^^ (w >>> k)).getLsbD (lo + n) = _
      rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight]
      have heq : k + (lo + n) = lo + k + n := by omega
      rw [heq]
    rw [hbit]
    cases xorRange w lo n <;> cases xorRange w (lo + k) n <;>
      cases w.getLsbD (lo + n) <;> cases w.getLsbD (lo + k + n) <;> rfl

private theorem popcountNatAux_mod2_eq_xorRange (w : Word) (k : Nat) :
    (popcountNatAux w k % 2 == 1) = xorRange w 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold popcountNatAux xorRange
    rw [Nat.zero_add]
    cases hb : w.getLsbD k
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.xor_false]
      exact ih
    · simp only [↓reduceIte, Bool.xor_true]
      have hlt : popcountNatAux w k % 2 < 2 := Nat.mod_lt _ (by decide)
      cases hrem : popcountNatAux w k % 2 with
      | zero =>
        rw [hrem] at ih
        have h1 : (popcountNatAux w k + 1) % 2 = 1 := by omega
        rw [h1]
        cases hx : xorRange w 0 k <;> simp [hx] at ih ⊢
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0
        rw [hrem] at ih
        have h0 : (popcountNatAux w k + 1) % 2 = 0 := by omega
        rw [h0]
        cases hx : xorRange w 0 k <;> simp [hx] at ih ⊢

private theorem popcountNatAux_le (w : Word) (k : Nat) : popcountNatAux w k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold popcountNatAux
    cases w.getLsbD k <;> simp <;> omega

private theorem bitParity64_eq_popcount_mod2 (w : Word) :
    bitParity64 w = BitVec.ofNat 64 (popcountNat w % 2) := by
  let w1 := w ^^^ BitVec.ushiftRight w 32
  let w2 := w1 ^^^ BitVec.ushiftRight w1 16
  let w3 := w2 ^^^ BitVec.ushiftRight w2 8
  let w4 := w3 ^^^ BitVec.ushiftRight w3 4
  let w5 := w4 ^^^ BitVec.ushiftRight w4 2
  let w6 := w5 ^^^ BitVec.ushiftRight w5 1
  have h1 : xorRange w1 0 32 = xorRange w 0 64 := by
    rw [xorRange_fold w 32 0 32 (by decide), ← xorRange_add w 0 32 32]
  have h2 : xorRange w2 0 16 = xorRange w 0 64 := by
    rw [xorRange_fold w1 16 0 16 (by decide), ← xorRange_add w1 0 16 16, h1]
  have h3 : xorRange w3 0 8 = xorRange w 0 64 := by
    rw [xorRange_fold w2 8 0 8 (by decide), ← xorRange_add w2 0 8 8, h2]
  have h4 : xorRange w4 0 4 = xorRange w 0 64 := by
    rw [xorRange_fold w3 4 0 4 (by decide), ← xorRange_add w3 0 4 4, h3]
  have h5 : xorRange w5 0 2 = xorRange w 0 64 := by
    rw [xorRange_fold w4 2 0 2 (by decide), ← xorRange_add w4 0 2 2, h4]
  have h6 : xorRange w6 0 1 = xorRange w 0 64 := by
    rw [xorRange_fold w5 1 0 1 (by decide), ← xorRange_add w5 0 1 1, h5]
  have hlsb : w6.getLsbD 0 = (popcountNat w % 2 == 1) := by
    have hx : xorRange w6 0 1 = w6.getLsbD 0 := by simp [xorRange]
    rw [← hx, h6]
    exact (popcountNatAux_mod2_eq_xorRange w 64).symm
  have hse : BitVec.signExtend 64 1#12 = 1#64 := rfl
  change w6 &&& BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (popcountNat w % 2)
  rw [hse]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    rw [hlsb]
    have h10 : (1#64 : Word).getLsbD 0 = true := rfl
    rw [h10, Bool.and_true]
    have hmodlt : popcountNat w % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hrem : popcountNat w % 2 with
    | zero => rfl
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ j =>
    have h1s : (1#64 : Word).getLsbD (j + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    rw [h1s, Bool.and_false]
    have hmodlt : popcountNat w % 2 < 2 := Nat.mod_lt _ (by decide)
    cases hrem : popcountNat w % 2 with
    | zero => simp [BitVec.getLsbD_ofNat]
    | succ m =>
      have hm0 : m = 0 := by omega
      subst hm0
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem evalArith_mod2_popcount (w : Word) :
    evalArith .mod (BitVec.ofNat 64 (popcountNat w)) 2#64 = bitParity64 w := by
  rw [bitParity64_eq_popcount_mod2]
  unfold evalArith
  have hle : popcountNat w ≤ 64 := popcountNatAux_le w 64
  have h2 : (2#64 : Word).toNat = 2 := rfl
  have hwn : (BitVec.ofNat 64 (popcountNat w)).toNat = popcountNat w := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hwn, h2]
  rfl

private theorem bitParity64_1000 : bitParity64 1000#64 = 0#64 := rfl
private theorem bitParity64_0 : bitParity64 0#64 = 0#64 := rfl

/-! ## 2. Flat Single-Constructor RV64IM Step Combinators & Memory Lemmas -/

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

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE candidateWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : candidateWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_imm_zero (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem pc_inc (m : Nat) (_hm : 4 * (m + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem base_disj4 (base : Word) (hb : base.toNat + 32 ≤ 2 ^ 64)
    (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    (base + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (base + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((base + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (base + BitVec.ofNat 64 (8 * i)).toNat ∨
     (base + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (base + BitVec.ofNat 64 (8 * j)).toNat) := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · left; omega
  · right; omega

private theorem out_eff_disj (i j : Nat) (hi : i < 4) (hj : j < 4) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (EFFECT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have hout : OUT_BASE.toNat = 0x40004000 := rfl
  have heff : EFFECT_BASE.toNat = 0x40006000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  exact ⟨by omega, by omega, Or.inl (by omega)⟩

private theorem read4_write4 (base : Word) (hb : base.toNat + 32 ≤ 2 ^ 64)
    (m : Word → BitVec 8) (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (base + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (base + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (base + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (base + BitVec.signExtend 64 24#12) w3
    readDword m4 (base + BitVec.ofNat 64 (8 * 0)) = w0 ∧
    readDword m4 (base + BitVec.ofNat 64 (8 * 1)) = w1 ∧
    readDword m4 (base + BitVec.ofNat 64 (8 * 2)) = w2 ∧
    readDword m4 (base + BitVec.ofNat 64 (8 * 3)) = w3 := by
  intro m1 m2 m3 m4
  have a0 : base + BitVec.signExtend 64 0#12 = base + BitVec.ofNat 64 (8 * 0) := by rfl
  have a1 : base + BitVec.signExtend 64 8#12 = base + BitVec.ofNat 64 (8 * 1) := by rfl
  have a2 : base + BitVec.signExtend 64 16#12 = base + BitVec.ofNat 64 (8 * 2) := by rfl
  have a3 : base + BitVec.signExtend 64 24#12 = base + BitVec.ofNat 64 (8 * 3) := by rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := base_disj4 base hb 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := base_disj4 base hb 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := base_disj4 base hb 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_same]
  · simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := base_disj4 base hb 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := base_disj4 base hb 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  · simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := base_disj4 base hb 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_same]
  · simp only [m4, a3]
    exact readDword_writeDword_same _ _ _

private theorem readEffect0_write4_out_preserved (m : Word → BitVec 8)
    (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    readEffectAt EFFECT_BASE m4 0 = readEffectAt EFFECT_BASE m 0 := by
  intro m1 m2 m3 m4
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have hslot : ∀ i (hi : i < 4),
      readDword m4 (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) =
      readDword m  (EFFECT_BASE + BitVec.ofNat 64 (8 * i)) := by
    intro i hi
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_eff_disj i 3 hi (by decide)
    have ⟨e1, e2, e3⟩ := out_eff_disj i 2 hi (by decide)
    have ⟨f1, f2, f3⟩ := out_eff_disj i 1 hi (by decide)
    have ⟨g1, g2, g3⟩ := out_eff_disj i 0 hi (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_disjoint _ _ _ _ g1 g2 g3]
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have e1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  unfold readEffectAt
  dsimp only
  rw [e1, e2, e3, e0, hslot 0 (by decide), hslot 1 (by decide), hslot 2 (by decide), hslot 3 (by decide)]

private theorem if_t {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private def initStab (ws : List Word) (cmd : Word) : MachineState :=
  {{ initMachineState candidateWords ws cmd 0#64 0#64 0#64 with ramEnd := SpecBridge.EXT_RAM_END }}

/-! ## 3. Reusable RV64IM Subroutine Lemmas (Exact Cost Tracking) -/

private theorem step_load4 (w0 w1 w2 w3 cmd : Word) :
    let s0 := initStab [w0, w1, w2, w3] cmd
    ∃ s4, stepN 4 s0 = some s4 ∧
      s4.code = loadWords CODE_BASE candidateWords ∧
      s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) ∧
      s4.cost = {{ alu := 0, mem := 4, branch := 0, mulDiv := 0 }} ∧
      s4.getReg .x1 = HALT_ADDR ∧
      s4.getReg .x5 = w0 ∧ s4.getReg .x6 = w1 ∧
      s4.getReg .x7 = w2 ∧ s4.getReg .x28 = w3 ∧
      s4.getReg .x12 = cmd ∧ s4.getReg .x16 = OUT_BASE ∧ s4.getReg .x17 = EFFECT_BASE := by
  intro s0
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE [w0, w1, w2, w3] := rfl
  have hld0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = w0 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 0 (by simp) (by simp [MAX_ARRAY_LEN])
  have hld1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = w1 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 1 (by simp) (by simp [MAX_ARRAY_LEN])
  have hld2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = w2 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 2 (by simp) (by simp [MAX_ARRAY_LEN])
  have hld3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = w3 := by
    rw [hmem0]; exact readDword_initPureMem [w0, w1, w2, w3] 3 (by simp) (by simp [MAX_ARRAY_LEN])
  obtain ⟨s1, hs1, hp1', hc1, hm1, hk1, hr1⟩ :=
    mk_step_reg (by decide) (step_LD s0 .x5 .x10 0#12
      (fetch_at s0 0 _ hcode0 (by simp [s0, initStab]) rfl (by decide)) (inBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * 1) := by rw [hp1']; rfl
  obtain ⟨s2, hs2, hp2', hc2, hm2, hk2, hr2⟩ :=
    mk_step_reg (by decide) (step_LD s1 .x6 .x10 8#12
      (fetch_at s1 1 _ (hc1.trans hcode0) hp1 rfl (by decide))
      (by rw [hr1]; simp [s0, initStab]; exact inBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * 2) := by rw [hp2', hp1]; rfl
  obtain ⟨s3, hs3, hp3', hc3, hm3, hk3, hr3⟩ :=
    mk_step_reg (by decide) (step_LD s2 .x7 .x10 16#12
      (fetch_at s2 2 _ (hc2.trans (hc1.trans hcode0)) hp2 rfl (by decide))
      (by rw [hr2, hr1]; simp [s0, initStab]; exact inBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * 3) := by rw [hp3', hp2]; rfl
  obtain ⟨s4, hs4, hp4', hc4, _, hk4, hr4⟩ :=
    mk_step_reg (by decide) (step_LD s3 .x28 .x10 24#12
      (fetch_at s3 3 _ (hc3.trans (hc2.trans (hc1.trans hcode0))) hp3 rfl (by decide))
      (by rw [hr3, hr2, hr1]; simp [s0, initStab]; exact inBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * 4) := by rw [hp4', hp3]; rfl
  refine ⟨s4,
    by rw [stepN_cons 3 s0 s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3,
           stepN_cons 0 s3 s4 hs4, stepN_zero],
    hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode0))), hp4,
    by rw [hk4, hk3, hk2, hk1]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_t rfl]; exact hld0,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_t rfl, hr1, if_f (by decide), hm1]; exact hld1,
    by rw [hr4, if_f (by decide), hr3, if_t rfl, hr2, if_f (by decide), hr1, if_f (by decide), hm2, hm1]; exact hld2,
    by rw [hr4, if_t rfl, hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide), hm3, hm2, hm1]; exact hld3,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl,
    by rw [hr4, if_f (by decide), hr3, if_f (by decide), hr2, if_f (by decide), hr1, if_f (by decide)]; rfl⟩

private theorem step_calc_parity (s : MachineState) (retPC : Word)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92))
    (hx3 : s.getReg .x3 = retPC)
    (halign : isAlignedPC (retPC &&& 0xfffffffffffffffe#64) = true) :
    ∃ s', stepN 14 s = some s' ∧
      s'.pc = (retPC &&& 0xfffffffffffffffe#64) ∧
      s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + {{ alu := 13, mem := 0, branch := 1, mulDiv := 0 }} ∧
      s'.getReg .x29 = bitParity64 (s.getReg .x29) ∧
      (∀ r, r ≠ .x29 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  have fold2 : ∀ (st : MachineState) (idx : Nat) (sh : BitVec 6),
      st.code = loadWords CODE_BASE candidateWords →
      st.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx) →
      candidateWords[idx]? = some (encode (.SRLI .x31 .x29 sh)) →
      candidateWords[idx + 1]? = some (encode (.XOR .x29 .x29 .x31)) →
      4 * (idx + 2) < 2 ^ 64 →
      ∃ st', stepN 2 st = some st' ∧
        st'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) ∧
        st'.code = st.code ∧ st'.mem = st.mem ∧
        st'.cost = st.cost + {{ alu := 2, mem := 0, branch := 0, mulDiv := 0 }} ∧
        st'.getReg .x29 = (st.getReg .x29 ^^^ BitVec.ushiftRight (st.getReg .x29) sh.toNat) ∧
        (∀ r, r ≠ .x29 → r ≠ .x31 → st'.getReg r = st.getReg r) := by
    intro st idx sh hcs hps hk0 hk1 hbd
    obtain ⟨t1, ht1, hp1', hc1, hm1, hk1c, hr1⟩ :=
      mk_step_reg (by decide) (step_SRLI st .x31 .x29 sh (fetch_at st idx _ hcs hps hk0 (by omega)))
    have hp1 : t1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [hp1', hps, pc_inc idx (by omega)]
    obtain ⟨t2, ht2, hp2', hc2, hm2, hk2c, hr2⟩ :=
      mk_step_reg (by decide) (step_XOR t1 .x29 .x29 .x31
        (fetch_at t1 (idx + 1) _ (hc1.trans hcs) hp1 hk1 (by omega)))
    have hp2 : t2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 2)) := by
      rw [hp2', hp1, pc_inc (idx + 1) (by omega)]
    refine ⟨t2, by rw [stepN_cons 1 st t1 ht1, stepN_cons 0 t1 t2 ht2, stepN_zero],
      hp2, hc2.trans hc1, hm2.trans hm1, ?_, ?_, ?_⟩
    · rw [hk2c, hk1c, CostVec.add_assoc]; rfl
    · rw [hr2, if_t rfl, hr1, if_f (by decide), hr1, if_t rfl]
    · intro r h29 h31; rw [hr2, if_f h29, hr1, if_f h31]
  obtain ⟨s1, hs1, hp1, hc1, hm1, hk1, hx29_1, hpr1⟩ := fold2 s 92 32#6 hcode hpc rfl rfl (by decide)
  obtain ⟨s2, hs2, hp2, hc2, hm2, hk2, hx29_2, hpr2⟩ := fold2 s1 94 16#6 (hc1.trans hcode) hp1 rfl rfl (by decide)
  obtain ⟨s3, hs3, hp3, hc3, hm3, hk3, hx29_3, hpr3⟩ := fold2 s2 96 8#6 (hc2.trans (hc1.trans hcode)) hp2 rfl rfl (by decide)
  obtain ⟨s4, hs4, hp4, hc4, hm4, hk4, hx29_4, hpr4⟩ := fold2 s3 98 4#6 (hc3.trans (hc2.trans (hc1.trans hcode))) hp3 rfl rfl (by decide)
  obtain ⟨s5, hs5, hp5, hc5, hm5, hk5, hx29_5, hpr5⟩ := fold2 s4 100 2#6 (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))) hp4 rfl rfl (by decide)
  obtain ⟨s6, hs6, hp6, hc6, hm6, hk6, hx29_6, hpr6⟩ := fold2 s5 102 1#6 (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode))))) hp5 rfl rfl (by decide)
  have hcode6 : s6.code = loadWords CODE_BASE candidateWords :=
    hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans (hc1.trans hcode)))))
  obtain ⟨s7, hs7, hp7', hc7, hm7, hk7, hr7⟩ :=
    mk_step_reg (by decide) (step_ANDI s6 .x29 .x29 1#12 (fetch_at s6 104 _ hcode6 hp6 rfl (by decide)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 105) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = retPC := by
    rw [hr7, if_f (by decide),
        hpr6 .x3 (by decide) (by decide), hpr5 .x3 (by decide) (by decide),
        hpr4 .x3 (by decide) (by decide), hpr3 .x3 (by decide) (by decide),
        hpr2 .x3 (by decide) (by decide), hpr1 .x3 (by decide) (by decide), hx3]
  have hjalr := step_JALR s7 .x0 .x3 0#12
    (fetch_at s7 105 _ (hc7.trans hcode6) hp7 rfl (by decide))
    (by rw [hx3_7, add_imm_zero]; exact halign)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s8, hs8, hp8', hc8, hm8, hk8, hr8⟩ := mk_step_pc hjalr
  have h12 : stepN 12 s = some s6 :=
    stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hs1 hs2) hs3) hs4) hs5) hs6
  have h2 : stepN 2 s6 = some s8 := by
    rw [stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero]
  refine ⟨s8, stepN_trans h12 h2, by rw [hp8', hx3_7, add_imm_zero],
    hc8.trans (hc7.trans (hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1)))))),
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))),
    ?_, ?_, ?_⟩
  · rw [hk8, hk7, hk6, hk5, hk4, hk3, hk2, hk1]
    simp only [CostVec.add_assoc]; rfl
  · rw [hr8, hr7, if_t rfl, hx29_6, hx29_5, hx29_4, hx29_3, hx29_2, hx29_1]; rfl
  · intro r h29 h31
    rw [hr8, hr7, if_f h29,
        hpr6 r h29 h31, hpr5 r h29 h31, hpr4 r h29 h31,
        hpr3 r h29 h31, hpr2 r h29 h31, hpr1 r h29 h31]

private theorem step_write_eff (s : MachineState) (k : Nat) (rTag rA0 rA1 rA2 : Reg)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx17 : s.getReg .x17 = EFFECT_BASE)
    (hk0 : candidateWords[k]? = some (encode (.SD .x17 rTag 0#12)))
    (hk1 : candidateWords[k + 1]? = some (encode (.SD .x17 rA0 8#12)))
    (hk2 : candidateWords[k + 2]? = some (encode (.SD .x17 rA1 16#12)))
    (hk3 : candidateWords[k + 3]? = some (encode (.SD .x17 rA2 24#12)))
    (hbd : 4 * (k + 4) < 2 ^ 64) :
    ∃ s', stepN 4 s = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) ∧
      s'.code = s.code ∧
      s'.cost = s.cost + {{ alu := 0, mem := 4, branch := 0, mulDiv := 0 }} ∧
      (∀ r, s'.getReg r = s.getReg r) ∧
      readEffectAt EFFECT_BASE s'.mem 0 =
        {{ tag := s.getReg rTag, arg0 := s.getReg rA0, arg1 := s.getReg rA1, arg2 := s.getReg rA2 }} := by
  obtain ⟨s1, hs1, hp1', hc1, hm1, hk1c, hr1⟩ :=
    mk_step_mem (step_SD s .x17 rTag 0#12 (fetch_at s k _ hcode hpc hk0 (by omega))
      (by rw [hx17]; exact effectBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pc_inc k (by omega)]
  have hc1' : s1.code = loadWords CODE_BASE candidateWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, hk2c, hr2⟩ :=
    mk_step_mem (step_SD s1 .x17 rA0 8#12 (fetch_at s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx17]; exact effectBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pc_inc (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE candidateWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, hk3c, hr3⟩ :=
    mk_step_mem (step_SD s2 .x17 rA1 16#12 (fetch_at s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx17]; exact effectBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pc_inc (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE candidateWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, hk4c, hr4⟩ :=
    mk_step_mem (step_SD s3 .x17 rA2 24#12 (fetch_at s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx17]; exact effectBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pc_inc (k + 3) (by omega)]
  have hm4Eq : s4.mem =
      writeDword
        (writeDword
          (writeDword
            (writeDword s.mem (EFFECT_BASE + BitVec.signExtend 64 0#12) (s.getReg rTag))
            (EFFECT_BASE + BitVec.signExtend 64 8#12) (s.getReg rA0))
          (EFFECT_BASE + BitVec.signExtend 64 16#12) (s.getReg rA1))
        (EFFECT_BASE + BitVec.signExtend 64 24#12) (s.getReg rA2) := by
    simp only [hm4, hm3, hm2, hm1, hr3, hr2, hr1, hx17]
  have ⟨r0, r1, r2, r3⟩ := read4_write4 EFFECT_BASE (by decide) s.mem
    (s.getReg rTag) (s.getReg rA0) (s.getReg rA1) (s.getReg rA2)
  refine ⟨s4,
    by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3,
           stepN_cons 0 s3 s4 hs4, stepN_zero],
    hp4, hc4.trans (hc3.trans (hc2.trans hc1)),
    by rw [hk4c, hk3c, hk2c, hk1c]; simp only [CostVec.add_assoc]; rfl,
    fun r => by rw [hr4, hr3, hr2, hr1], ?_⟩
  change ({{ tag := readDword s4.mem (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)),
             arg0 := readDword s4.mem ((EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64),
             arg1 := readDword s4.mem ((EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64),
             arg2 := readDword s4.mem ((EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64) }} : EffectRecord) = _
  have e0 : EFFECT_BASE + BitVec.ofNat 64 (32 * 0) = EFFECT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have e1 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 8#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have e2 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 16#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have e3 : (EFFECT_BASE + BitVec.ofNat 64 (32 * 0)) + 24#64 = EFFECT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  rw [hm4Eq, e1, e2, e3, e0, r0, r1, r2, r3]

private theorem step_emit4_ret (s : MachineState) (k : Nat) (r0 r1 r2 r3 rRep : Reg)
    (statusImm effImm : BitVec 12)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hrRep : rRep ≠ .x10)
    (hk0 : candidateWords[k]? = some (encode (.SD .x16 r0 0#12)))
    (hk1 : candidateWords[k + 1]? = some (encode (.SD .x16 r1 8#12)))
    (hk2 : candidateWords[k + 2]? = some (encode (.SD .x16 r2 16#12)))
    (hk3 : candidateWords[k + 3]? = some (encode (.SD .x16 r3 24#12)))
    (hk4 : candidateWords[k + 4]? = some (encode (.ADDI .x10 .x0 statusImm)))
    (hk5 : candidateWords[k + 5]? = some (encode (.ADDI .x11 rRep 0#12)))
    (hk6 : candidateWords[k + 6]? = some (encode (.ADDI .x12 .x0 effImm)))
    (hk7 : candidateWords[k + 7]? = some (encode (.JALR .x0 .x1 0#12)))
    (hbd : 4 * (k + 8) < 2 ^ 64) :
    ∃ s', stepN 8 s = some s' ∧ s'.pc = HALT_ADDR ∧
      s'.cost = s.cost + {{ alu := 3, mem := 4, branch := 1, mulDiv := 0 }} ∧
      s'.getReg .x10 = BitVec.signExtend 64 statusImm ∧
      s'.getReg .x11 = s.getReg rRep ∧
      s'.getReg .x12 = BitVec.signExtend 64 effImm ∧
      readOutWords s'.mem 4 = [s.getReg r0, s.getReg r1, s.getReg r2, s.getReg r3] ∧
      readEffectAt EFFECT_BASE s'.mem 0 = readEffectAt EFFECT_BASE s.mem 0 := by
  obtain ⟨s1, hs1, hp1', hc1, hm1, hk1c, hr1⟩ :=
    mk_step_mem (step_SD s .x16 r0 0#12 (fetch_at s k _ hcode hpc hk0 (by omega))
      (by rw [hx16]; exact outBase_valid_dword 0 (by decide)))
  have hp1 : s1.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 1)) := by rw [hp1', hpc, pc_inc k (by omega)]
  have hc1' : s1.code = loadWords CODE_BASE candidateWords := hc1.trans hcode
  obtain ⟨s2, hs2, hp2', hc2, hm2, hk2c, hr2⟩ :=
    mk_step_mem (step_SD s1 .x16 r1 8#12 (fetch_at s1 (k + 1) _ hc1' hp1 hk1 (by omega))
      (by rw [hr1, hx16]; exact outBase_valid_dword 1 (by decide)))
  have hp2 : s2.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 2)) := by rw [hp2', hp1, pc_inc (k + 1) (by omega)]
  have hc2' : s2.code = loadWords CODE_BASE candidateWords := hc2.trans hc1'
  obtain ⟨s3, hs3, hp3', hc3, hm3, hk3c, hr3⟩ :=
    mk_step_mem (step_SD s2 .x16 r2 16#12 (fetch_at s2 (k + 2) _ hc2' hp2 hk2 (by omega))
      (by rw [hr2, hr1, hx16]; exact outBase_valid_dword 2 (by decide)))
  have hp3 : s3.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 3)) := by rw [hp3', hp2, pc_inc (k + 2) (by omega)]
  have hc3' : s3.code = loadWords CODE_BASE candidateWords := hc3.trans hc2'
  obtain ⟨s4, hs4, hp4', hc4, hm4, hk4c, hr4⟩ :=
    mk_step_mem (step_SD s3 .x16 r3 24#12 (fetch_at s3 (k + 3) _ hc3' hp3 hk3 (by omega))
      (by rw [hr3, hr2, hr1, hx16]; exact outBase_valid_dword 3 (by decide)))
  have hp4 : s4.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 4)) := by rw [hp4', hp3, pc_inc (k + 3) (by omega)]
  have hc4' : s4.code = loadWords CODE_BASE candidateWords := hc4.trans hc3'
  obtain ⟨s5, hs5, hp5', hc5, hm5, hk5c, hr5⟩ :=
    mk_step_reg (by decide) (step_ADDI s4 .x10 .x0 statusImm (fetch_at s4 (k + 4) _ hc4' hp4 hk4 (by omega)))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 5)) := by rw [hp5', hp4, pc_inc (k + 4) (by omega)]
  have hc5' : s5.code = loadWords CODE_BASE candidateWords := hc5.trans hc4'
  obtain ⟨s6, hs6, hp6', hc6, hm6, hk6c, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x11 rRep 0#12 (fetch_at s5 (k + 5) _ hc5' hp5 hk5 (by omega)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 6)) := by rw [hp6', hp5, pc_inc (k + 5) (by omega)]
  have hc6' : s6.code = loadWords CODE_BASE candidateWords := hc6.trans hc5'
  obtain ⟨s7, hs7, hp7', hc7, hm7, hk7c, hr7⟩ :=
    mk_step_reg (by decide) (step_ADDI s6 .x12 .x0 effImm (fetch_at s6 (k + 6) _ hc6' hp6 hk6 (by omega)))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * (k + 7)) := by rw [hp7', hp6, pc_inc (k + 6) (by omega)]
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by
    rw [hr7, if_f (by decide), hr6, if_f (by decide), hr5, if_f (by decide), hr4, hr3, hr2, hr1, hx1]
  have hjalr := step_JALR s7 .x0 .x1 0#12
    (fetch_at s7 (k + 7) _ (hc7.trans hc6') hp7 hk7 (by omega)) (by rw [hx1_7]; rfl)
  simp only [MachineState.setReg_x0] at hjalr
  obtain ⟨s8, hs8, hp8', _, hm8, hk8c, hr8⟩ := mk_step_pc hjalr
  have hm4Eq : s4.mem =
      writeDword
        (writeDword
          (writeDword
            (writeDword s.mem (OUT_BASE + BitVec.signExtend 64 0#12) (s.getReg r0))
            (OUT_BASE + BitVec.signExtend 64 8#12) (s.getReg r1))
          (OUT_BASE + BitVec.signExtend 64 16#12) (s.getReg r2))
        (OUT_BASE + BitVec.signExtend 64 24#12) (s.getReg r3) := by
    simp only [hm4, hm3, hm2, hm1, hr3, hr2, hr1, hx16]
  have ⟨r0', r1', r2', r3'⟩ := read4_write4 OUT_BASE (by decide) s.mem
    (s.getReg r0) (s.getReg r1) (s.getReg r2) (s.getReg r3)
  refine ⟨s8,
    by rw [stepN_cons 7 s s1 hs1, stepN_cons 6 s1 s2 hs2, stepN_cons 5 s2 s3 hs3,
           stepN_cons 4 s3 s4 hs4, stepN_cons 3 s4 s5 hs5, stepN_cons 2 s5 s6 hs6,
           stepN_cons 1 s6 s7 hs7, stepN_cons 0 s7 s8 hs8, stepN_zero],
    by rw [hp8', hx1_7]; rfl,
    by rw [hk8c, hk7c, hk6c, hk5c, hk4c, hk3c, hk2c, hk1c]; simp only [CostVec.add_assoc]; rfl,
    by rw [hr8, hr7, if_f (by decide), hr6, if_f (by decide), hr5, if_t rfl, MachineState.getReg_x0, BitVec.zero_add],
    by rw [hr8, hr7, if_f (by decide), hr6, if_t rfl, hr5, if_f hrRep, hr4, hr3, hr2, hr1, add_imm_zero],
    by rw [hr8, hr7, if_t rfl, MachineState.getReg_x0, BitVec.zero_add],
    ?_, ?_⟩
  · rw [hm8, hm7, hm6, hm5, hm4Eq]
    change [readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
            readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
            readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
            readDword _ (OUT_BASE + BitVec.ofNat 64 (8 * 3))] = _
    rw [r0', r1', r2', r3']
  · rw [hm8, hm7, hm6, hm5, hm4Eq]
    exact readEffect0_write4_out_preserved s.mem (s.getReg r0) (s.getReg r1) (s.getReg r2) (s.getReg r3)

/-! ## 4. Pure Mathematical Transition & `V3Semantics` Characterization -/

private def scrubWords : List Word → List Word
  | [c, m, p, cl] =>
    if BitVec.ult 1000#64 c then [1000#64, 1000#64, 0#64, 0#64]
    else if c != m || p != bitParity64 c then [c, c, bitParity64 c, 0#64]
    else if cl != 1#64 then [c, c, bitParity64 c, 1#64]
    else [c, m, p, cl]
  | ws => ws

private theorem evalV3Params_selfStab :
    evalExtParams selfStabMachine.structs selfStabMachine.enums selfStabMachine.defs selfStabMachine.params =
      [("MAX_COUNT", .u64 1000#64)] := rfl

private theorem v3ParamsValid_selfStab :
    extParamsValid selfStabMachine.structs selfStabMachine.enums selfStabMachine.defs selfStabMachine.params := by
  intro p hp
  simp only [selfStabMachine, List.mem_singleton] at hp
  subst hp
  exact ⟨.u64 1000#64, rfl, rfl⟩

private theorem evalV3Expr_var_some (f : Nat) (env : ExtEnv) (x : String) (v : ExtVal)
    (h : env.lookup x = some v) :
    evalExtExpr (f + 1) env (.var x) = v := by
  change (match env.lookup x with | some u => u | none => (lookupNullaryEnumVar env.enums x).getD ExtVal.err) = v
  rw [h]

private theorem evalV3Expr_and (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool (b1 && b2) := by
  change (match evalExtExpr f env e1 with
    | ExtVal.bool false => ExtVal.bool false
    | ExtVal.bool true => match evalExtExpr f env e2 with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
    | _ => ExtVal.err) = _
  rw [h1, h2]; cases b1 <;> rfl

private theorem evalV3Expr_implies (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .implies e1 e2) = .bool (!b1 || b2) := by
  change (match evalExtExpr f env e1 with
    | ExtVal.bool false => ExtVal.bool true
    | ExtVal.bool true => match evalExtExpr f env e2 with | ExtVal.bool b => ExtVal.bool b | _ => ExtVal.err
    | _ => ExtVal.err) = _
  rw [h1, h2]; cases b1 <;> rfl

private theorem evalV3Expr_not (f : Nat) (env : ExtEnv) (e : ExtExpr) (b : Bool)
    (h : evalExtExpr f env e = .bool b) :
    evalExtExpr (f + 1) env (.unOp .not e) = .bool (!b) := by
  unfold evalExtExpr
  rw [h]

private theorem evalV3Expr_eq_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .eq e1 e2) = .bool (a == b) := by
  change (match extValEqAux 32 (evalExtExpr f env e1) (evalExtExpr f env e2) with
    | some x => ExtVal.bool x | none => ExtVal.err) = _
  rw [h1, h2]
  simp only [extValEqAux]

private theorem evalV3Expr_le_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .le e1 e2) = .bool (decide (a.toNat ≤ b.toNat)) := by
  change extValOrd .le (evalExtExpr f env e1) (evalExtExpr f env e2) = _
  rw [h1, h2]
  change ExtVal.bool (decide (Int.ofNat a.toNat ≤ Int.ofNat b.toNat)) = _
  congr 1; exact decide_eq_decide.mpr Int.ofNat_le

private theorem evalV3Expr_lt_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .lt e1 e2) = .bool (decide (a.toNat < b.toNat)) := by
  change extValOrd .lt (evalExtExpr f env e1) (evalExtExpr f env e2) = _
  rw [h1, h2]
  change ExtVal.bool (decide (Int.ofNat a.toNat < Int.ofNat b.toNat)) = _
  congr 1; exact decide_eq_decide.mpr Int.ofNat_lt

private theorem evalV3Expr_gt_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .gt e1 e2) = .bool (decide (b.toNat < a.toNat)) := by
  change extValOrd .gt (evalExtExpr f env e1) (evalExtExpr f env e2) = _
  rw [h1, h2]
  change ExtVal.bool (decide (Int.ofNat b.toNat < Int.ofNat a.toNat)) = _
  congr 1; exact decide_eq_decide.mpr Int.ofNat_lt

private theorem evalV3Expr_ite_false (f : Nat) (env : ExtEnv) (c t e : ExtExpr)
    (hc : evalExtExpr f env c = .bool false) :
    evalExtExpr (f + 1) env (.ite c t e) = evalExtExpr f env e := by
  change (match evalExtExpr f env c with
    | ExtVal.bool true => evalExtExpr f env t
    | ExtVal.bool false => evalExtExpr f env e
    | _ => ExtVal.err) = _
  rw [hc]

private theorem eval_bit_parity_u64_rfl (w : Word) :
    ExtVal.u64 (evalArith .mod (BitVec.ofNat 64 (popcountNat w)) 2#64) = .u64 (bitParity64 w) :=
  congrArg ExtVal.u64 (evalArith_mod2_popcount w)

private theorem v3MachineDomainTrace_selfStab_iff (st : List ExtVal) (tr : List ExtEffectEvent) :
    extMachineDomainTrace selfStabMachine st tr ↔
      ∃ c m p : Word, ∃ cl : Bool,
        st = [.u64 c, .u64 m, .u64 p, .bool cl] ∧
        c.toNat ≤ 1000 ∧
        (cl = true → c = m ∧ p = bitParity64 c) := by
  constructor
  · rintro ⟨_, ⟨hlen, hty⟩, hinvs⟩
    match st with
    | [v0, v1, v2, v3] =>
      have ht0 := hty 0 (by decide) (by simp)
      have ht1 := hty 1 (by decide) (by simp)
      have ht2 := hty 2 (by decide) (by simp)
      have ht3 := hty 3 (by decide) (by simp)
      cases v0 with
      | u64 c =>
        cases v1 with
        | u64 m =>
          cases v2 with
          | u64 p =>
            cases v3 with
            | bool cl =>
              have hinv0 := hinvs _ (List.Mem.head _)
              have hinv1 := hinvs _ (List.Mem.tail _ (List.Mem.head _))
              let envS := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] tr
              have hle : c.toNat ≤ 1000 := by
                change evalExtExpr 256 envS (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true at hinv0
                have hcmp := evalV3Expr_le_u64 255 envS (.var "counter") (.var "MAX_COUNT") c 1000#64 rfl rfl
                rw [hcmp, ExtVal.bool.injEq, decide_eq_true_eq] at hinv0
                have h1000 : (1000#64 : Word).toNat = 1000 := rfl
                omega
              refine ⟨c, m, p, cl, rfl, hle, fun hclTrue => ?_⟩
              subst hclTrue
              let envT := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool true] tr
              change evalExtExpr 256 envT
                (.binOp .implies (.var "clean")
                  (.binOp .and
                    (.binOp .eq (.var "counter") (.var "mirror"))
                    (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])))) = .bool true at hinv1
              have hbp : evalExtExpr 253 envT (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
                eval_bit_parity_u64_rfl c
              have hcmE : evalExtExpr 254 envT (.binOp .eq (.var "counter") (.var "mirror")) = .bool (c == m) :=
                evalV3Expr_eq_u64 253 envT (.var "counter") (.var "mirror") c m rfl rfl
              have hpeE : evalExtExpr 254 envT (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) =
                  .bool (p == bitParity64 c) :=
                evalV3Expr_eq_u64 253 envT (.var "parity") (.call "bit_parity" [.var "counter"]) p (bitParity64 c) rfl hbp
              have handE := evalV3Expr_and 254 envT _ _ (c == m) (p == bitParity64 c) hcmE hpeE
              have himpE := evalV3Expr_implies 255 envT (.var "clean") _ true ((c == m) && (p == bitParity64 c)) rfl handE
              rw [himpE, ExtVal.bool.injEq] at hinv1
              simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hinv1
              exact hinv1
            | _ => cases ht3
          | _ => cases ht2
        | _ => cases ht1
      | _ => cases ht0
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [selfStabMachine] at hlen
  · rintro ⟨c, m, p, cl, rfl, hle, hcl⟩
    refine ⟨v3ParamsValid_selfStab, ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
    · match i with
      | 0 | 1 | 2 | 3 => rfl
      | i + 4 =>
        have hi4 : i + 4 < 4 := hi
        omega
    · simp only [selfStabMachine, List.mem_cons, List.not_mem_nil, or_false] at hinv
      let envS := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] tr
      rcases hinv with rfl | rfl
      · change evalExtExpr 256 envS (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true
        rw [evalV3Expr_le_u64 255 envS (.var "counter") (.var "MAX_COUNT") c 1000#64 rfl rfl]
        have h1000 : (1000#64 : Word).toNat = 1000 := rfl
        simp only [ExtVal.bool.injEq, decide_eq_true_eq]; omega
      · change evalExtExpr 256 envS
          (.binOp .implies (.var "clean")
            (.binOp .and
              (.binOp .eq (.var "counter") (.var "mirror"))
              (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])))) = .bool true
        cases cl with
        | false => rfl
        | true =>
          obtain ⟨hcm, hpar⟩ := hcl rfl
          have hbp : evalExtExpr 253 envS (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
            eval_bit_parity_u64_rfl c
          have hcmE : evalExtExpr 254 envS (.binOp .eq (.var "counter") (.var "mirror")) = .bool true := by
            rw [evalV3Expr_eq_u64 253 envS _ _ c m rfl rfl, hcm, beq_self_eq_true]
          have hpeE : evalExtExpr 254 envS (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) = .bool true := by
            rw [evalV3Expr_eq_u64 253 envS _ _ p (bitParity64 c) rfl hbp, hpar, beq_self_eq_true]
          have handE := evalV3Expr_and 254 envS _ _ true true hcmE hpeE
          exact evalV3Expr_implies 255 envS (.var "clean") _ true true rfl handE

private theorem v3MachineDomain_selfStab_iff (st : List ExtVal) :
    extMachineDomain selfStabMachine st ↔
      ∃ c m p : Word, ∃ cl : Bool,
        st = [.u64 c, .u64 m, .u64 p, .bool cl] ∧
        c.toNat ≤ 1000 ∧
        (cl = true → c = m ∧ p = bitParity64 c) :=
  v3MachineDomainTrace_selfStab_iff st []

private theorem decMem_u64_0 (m : Word → BitVec 8) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 0 =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0))), 1) := rfl

private theorem decMem_u64_1 (m : Word → BitVec 8) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 1 =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1))), 2) := rfl

private theorem decMem_u64_2 (m : Word → BitVec 8) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 2 =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2))), 3) := rfl

private theorem decMem_bool_3 (m : Word → BitVec 8) (b : Bool)
    (hw : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = if b then 1#64 else 0#64) :
    decodeExtValFromMemAux [] [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL .bool 3 =
      some (.bool b, 4) := by
  unfold decodeExtValFromMemAux EXT_TYPE_FUEL
  dsimp only
  rw [hw]
  cases b <;> rfl

private theorem decodeV3ValsFromMem_cons (s : List ExtStructDecl) (e : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (t : ExtType) (ts : List ExtType) (off : Nat)
    (v : ExtVal) (off' : Nat) (vs : List ExtVal) (fin : Nat)
    (hv : decodeExtValFromMemAux s e base m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL t off = some (v, off'))
    (hrest : decodeExtValsFromMem s e base m ts off' EXT_OUT_MAX_WORDS = some (vs, fin)) :
    decodeExtValsFromMem s e base m (t :: ts) off EXT_OUT_MAX_WORDS = some (v :: vs, fin) := by
  unfold decodeExtValsFromMem
  unfold decodeExtValsFromMem.go
  rw [hv]
  dsimp only
  change (match decodeExtValsFromMem s e base m ts off' EXT_OUT_MAX_WORDS with
    | none => none
    | some (vs, fin) => some (v :: vs, fin)) = _
  rw [hrest]

private theorem decodeV3StateFromMem_selfStab (m : Word → BitVec 8) (c mir par cl : Word) (clB : Bool)
    (hr : readOutWords m 4 = [c, mir, par, cl])
    (hcl : cl = if clB then 1#64 else 0#64) :
    decodeExtStateFromMem selfStabMachine.structs selfStabMachine.enums selfStabMachine.states OUT_BASE m EXT_OUT_MAX_WORDS =
      some ([.u64 c, .u64 mir, .u64 par, .bool clB], 4) := by
  have r0 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = c := by
    have h := congrArg (fun xs => xs[0]?) hr; simpa [readOutWords, readOutWordsAt] using h
  have r1 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = mir := by
    have h := congrArg (fun xs => xs[1]?) hr; simpa [readOutWords, readOutWordsAt] using h
  have r2 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = par := by
    have h := congrArg (fun xs => xs[2]?) hr; simpa [readOutWords, readOutWordsAt] using h
  have r3 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = if clB then 1#64 else 0#64 := by
    have h := congrArg (fun xs => xs[3]?) hr; rw [← hcl]; simpa [readOutWords, readOutWordsAt] using h
  unfold decodeExtStateFromMem
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  have hst0 : selfStabMachine.states.map (·.ty) = [.u64, .u64, .u64, .bool] := rfl
  rw [hs0, he0, hst0]
  exact decodeV3ValsFromMem_cons [] [] OUT_BASE m .u64 _ 0 (.u64 c) 1 _ 4 (by rw [decMem_u64_0, r0])
    (decodeV3ValsFromMem_cons [] [] OUT_BASE m .u64 _ 1 (.u64 mir) 2 _ 4 (by rw [decMem_u64_1, r1])
      (decodeV3ValsFromMem_cons [] [] OUT_BASE m .u64 _ 2 (.u64 par) 3 _ 4 (by rw [decMem_u64_2, r2])
        (decodeV3ValsFromMem_cons [] [] OUT_BASE m .bool [] 3 (.bool clB) 4 [] 4 (decMem_bool_3 m clB r3) rfl)))

private theorem decodeV3State_selfStab (c mir par : Word) (clB : Bool) :
    decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
      [c, mir, par, if clB then 1#64 else 0#64] =
      some ([.u64 c, .u64 mir, .u64 par, .bool clB], []) := by
  cases clB <;> rfl

/-! ## 5. Symbolic RV64IM Proofs for All 4 Dispatch Branches (`scrub`, `increment`, `reset`, unknown) -/

private theorem rv64_scrub_exec (c m p cl : Word) :
    ∃ steps s',
      stepN steps (initStab [c, m, p, cl] 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = (if BitVec.ult 1000#64 c then 1000#64 else c) ∧
      readOutWords s'.mem 4 = scrubWords [c, m, p, cl] ∧
      (if BitVec.ult 1000#64 c || (c != m || p != bitParity64 c) then
         s'.getReg .x12 = 1#64 ∧
         readEffectAt EFFECT_BASE s'.mem 0 = {{ tag := 0#64, arg0 := c, arg1 := m, arg2 := 0#64 }}
       else if cl != 1#64 then
         s'.getReg .x12 = 1#64 ∧
         readEffectAt EFFECT_BASE s'.mem 0 = {{ tag := 1#64, arg0 := c, arg1 := 0#64, arg2 := 0#64 }}
       else
         s'.getReg .x12 = 0#64) := by
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, hx5_4, hx6_4, hx7_4, hx28_4, hx12_4, hx16_4, hx17_4⟩ :=
    step_load4 c m p cl 0#64
  -- 4: BNE x12, x0, cmd_not_0 (not taken since cmd == 0)
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 5) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- 5: ADDI x29, x5, 0
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x29 .x5 0#12 (fetch_at s5 5 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 6) := by rw [hp6', hp5]; rfl
  -- 6: JAL x3, calc_parity (idx 92)
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_reg (by decide) (step_JAL s6 .x3 (BitVec.ofNat 21 ((92 - 6) * 4))
      (fetch_at s6 6 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp7', hp6]; rfl
  have hx3_7 : s7.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hr7, if_t rfl, hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  -- Call calc_parity (14 steps) -> returns to idx 7 with x29 = bitParity64 c
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hx29_8', hpr8⟩ :=
    step_calc_parity s7 (CODE_BASE + BitVec.ofNat 64 (4 * 7)) hcode7 hp7 hx3_7 rfl
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 7) := by rw [hp8']; rfl
  have hx29_8 : s8.getReg .x29 = bitParity64 c := by
    rw [hx29_8', hr7, if_f (by decide), hr6, if_t rfl, hr5, hx5_4, add_imm_zero]
  have hx5_8 : s8.getReg .x5 = c := by rw [hpr8 .x5 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx5_4]
  have hx6_8 : s8.getReg .x6 = m := by rw [hpr8 .x6 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx6_4]
  have hx7_8 : s8.getReg .x7 = p := by rw [hpr8 .x7 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx7_4]
  have hx28_8 : s8.getReg .x28 = cl := by rw [hpr8 .x28 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx28_4]
  have hx1_8 : s8.getReg .x1 = HALT_ADDR := by rw [hpr8 .x1 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx1_4]
  have hx16_8 : s8.getReg .x16 = OUT_BASE := by rw [hpr8 .x16 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx16_4]
  have hx17_8 : s8.getReg .x17 = EFFECT_BASE := by rw [hpr8 .x17 (by decide) (by decide), hr7, if_f (by decide), hr6, if_f (by decide), hr5, hx17_4]
  -- 7: ADDI x30, x0, 1000
  obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
    mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at s8 7 _ (hc8.trans hcode7) hp8 rfl (by decide)))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 8) := by rw [hp9', hp8]; rfl
  have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_t rfl, MachineState.getReg_x0]; rfl
  have hx5_9 : s9.getReg .x5 = c := by rw [hr9, if_f (by decide), hx5_8]
  -- 8: BLTU x30, x5, scrub_repair_clamp (idx 34)
  obtain ⟨s10, hs10, hp10', hc10, _, hk10, hr10⟩ :=
    mk_step_pc (step_BLTU s9 .x30 .x5 (BitVec.ofNat 13 ((34 - 8) * 4))
      (fetch_at s9 8 _ (hc9.trans (hc8.trans hcode7)) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
  have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hc10.trans (hc9.trans (hc8.trans hcode7))
  have hk10Eq : s10.cost = {{ alu := 15, mem := 4, branch := 4, mulDiv := 0 }} := by
    rw [hk10, hk9, hk8, hk7, hk6, hk5, hk4]; rfl
  have hpre : stepN 23 (initStab [c, m, p, cl] 0#64) = some s10 :=
    stepN_trans (stepN_trans hs4
      (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero]))
      (stepN_trans hs8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]))
  have hx5_10 : s10.getReg .x5 = c := by rw [hr10, hx5_9]
  have hx6_10 : s10.getReg .x6 = m := by rw [hr10, hr9, if_f (by decide), hx6_8]
  have hx7_10 : s10.getReg .x7 = p := by rw [hr10, hr9, if_f (by decide), hx7_8]
  have hx28_10 : s10.getReg .x28 = cl := by rw [hr10, hr9, if_f (by decide), hx28_8]
  have hx29_10 : s10.getReg .x29 = bitParity64 c := by rw [hr10, hr9, if_f (by decide), hx29_8]
  have hx1_10 : s10.getReg .x1 = HALT_ADDR := by rw [hr10, hr9, if_f (by decide), hx1_8]
  have hx16_10 : s10.getReg .x16 = OUT_BASE := by rw [hr10, hr9, if_f (by decide), hx16_8]
  have hx17_10 : s10.getReg .x17 = EFFECT_BASE := by rw [hr10, hr9, if_f (by decide), hx17_8]
  by_cases hgt : BitVec.ult 1000#64 c = true
  · -- Branch B1: counter > 1000 -> scrub_repair_clamp (34..40 -> 45..52)
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 34) := by
      rw [hp10', hx30_9, hx5_9, hgt, if_t rfl, hp9]; rfl
    obtain ⟨se, hse, hpe, hce, hke, hre, heff⟩ :=
      step_write_eff s10 34 .x0 .x5 .x6 .x0 hcode10 hp10 hx17_10 rfl rfl rfl rfl (by decide)
    obtain ⟨s11, hs11, hp11', hc11, hm11, hk11, hr11⟩ :=
      mk_step_reg (by decide) (step_ADDI se .x5 .x0 1000#12 (fetch_at se 38 _ (hce.trans hcode10) hpe rfl (by decide)))
    have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 39) := by rw [hp11', hpe]; rfl
    obtain ⟨s12, hs12, hp12', hc12, hm12, hk12, hr12⟩ :=
      mk_step_reg (by decide) (step_ADDI s11 .x29 .x0 0#12 (fetch_at s11 39 _ (hc11.trans (hce.trans hcode10)) hp11 rfl (by decide)))
    have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 40) := by rw [hp12', hp11]; rfl
    have hjal := step_JAL s12 .x0 (BitVec.ofNat 21 ((45 - 40) * 4))
      (fetch_at s12 40 _ (hc12.trans (hc11.trans (hce.trans hcode10))) hp12 rfl (by decide)) rfl (by rw [hp12]; rfl)
    simp only [MachineState.setReg_x0] at hjal
    obtain ⟨s13, hs13, hp13', hc13, hm13, hk13, hr13⟩ := mk_step_pc hjal
    have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 45) := by rw [hp13', hp12]; rfl
    obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
      step_emit4_ret s13 45 .x5 .x5 .x29 .x0 .x5 0#12 1#12
        (hc13.trans (hc12.trans (hc11.trans (hce.trans hcode10)))) hp13
        (by rw [hr13, hr12, if_f (by decide), hr11, if_f (by decide), hre, hx1_10])
        (by rw [hr13, hr12, if_f (by decide), hr11, if_f (by decide), hre, hx16_10])
        (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    have hx5_13 : s13.getReg .x5 = 1000#64 := by rw [hr13, hr12, if_f (by decide), hr11, if_t rfl, MachineState.getReg_x0]; rfl
    have hx29_13 : s13.getReg .x29 = 0#64 := by rw [hr13, hr12, if_t rfl, MachineState.getReg_x0]; rfl
    have hmid : stepN 3 se = some s13 := by
      rw [stepN_cons 2 se s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
    refine ⟨23 + 4 + 3 + 8, sf,
      stepN_trans (stepN_trans (stepN_trans hpre hse) hmid) hsf,
      hpcf, ?_, hx10f, ?_, ?_, ?_⟩
    · rw [hkf, hk13, hk12, hk11, hke, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
    · simp only [hgt, ↓reduceIte]; rw [hx11f, hx5_13]
    · simp only [scrubWords, hgt, ↓reduceIte]; rw [houtf, hx5_13, hx29_13, MachineState.getReg_x0]
    · simp only [hgt, Bool.true_or, ↓reduceIte]
      refine ⟨hx12f, ?_⟩
      rw [hefff, hm13, hm12, hm11, heff, hx5_10, hx6_10, MachineState.getReg_x0]
  · have hgtF : BitVec.ult 1000#64 c = false := Bool.eq_false_iff.mpr hgt
    have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 9) := by
      rw [hp10', hx30_9, hx5_9, hgtF]; simp [hp9]; rfl
    -- 9: BNE x5, x6, scrub_repair_keep (idx 41)
    obtain ⟨s11, hs11, hp11', hc11, _, hk11, hr11⟩ :=
      mk_step_pc (step_BNE s10 .x5 .x6 (BitVec.ofNat 13 ((41 - 9) * 4))
        (fetch_at s10 9 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
    have hcode11 : s11.code = loadWords CODE_BASE candidateWords := hc11.trans hcode10
    have repairKeepHelper : ∀ (st : MachineState) (nPre : Nat),
        stepN nPre (initStab [c, m, p, cl] 0#64) = some st →
        st.code = loadWords CODE_BASE candidateWords →
        st.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) →
        st.cost.le {{ alu := 15, mem := 4, branch := 6, mulDiv := 0 }} →
        st.getReg .x1 = HALT_ADDR → st.getReg .x5 = c → st.getReg .x6 = m →
        st.getReg .x29 = bitParity64 c → st.getReg .x16 = OUT_BASE → st.getReg .x17 = EFFECT_BASE →
        (c != m || p != bitParity64 c) = true →
        ∃ steps s',
          stepN steps (initStab [c, m, p, cl] 0#64) = some s' ∧
          s'.pc = HALT_ADDR ∧ s'.cost.le (candidateCostBound.eval 4) ∧
          s'.getReg .x10 = 0#64 ∧
          s'.getReg .x11 = (if BitVec.ult 1000#64 c then 1000#64 else c) ∧
          readOutWords s'.mem 4 = scrubWords [c, m, p, cl] ∧
          (if BitVec.ult 1000#64 c || (c != m || p != bitParity64 c) then
             s'.getReg .x12 = 1#64 ∧
             readEffectAt EFFECT_BASE s'.mem 0 = {{ tag := 0#64, arg0 := c, arg1 := m, arg2 := 0#64 }}
           else if cl != 1#64 then
             s'.getReg .x12 = 1#64 ∧
             readEffectAt EFFECT_BASE s'.mem 0 = {{ tag := 1#64, arg0 := c, arg1 := 0#64, arg2 := 0#64 }}
           else s'.getReg .x12 = 0#64) := by
      intro st nPre hst hcs hps hks hx1s hx5s hx6s hx29s hx16s hx17s hbad
      obtain ⟨se, hse, hpe, hce, hke, hre, heff⟩ :=
        step_write_eff st 41 .x0 .x5 .x6 .x0 hcs hps hx17s rfl rfl rfl rfl (by decide)
      obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
        step_emit4_ret se 45 .x5 .x5 .x29 .x0 .x5 0#12 1#12 (hce.trans hcs) hpe
          (by rw [hre, hx1s]) (by rw [hre, hx16s]) (by decide)
          rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      refine ⟨nPre + 4 + 8, sf, stepN_trans (stepN_trans hst hse) hsf, hpcf, ?_, hx10f, ?_, ?_, ?_⟩
      · rw [hkf, hke]
        have hcb : candidateCostBound.eval 4 = {{ alu := 34, mem := 12, branch := 11, mulDiv := 0 }} := rfl
        rw [hcb]
        cases hstC : st.cost with
        | mk ca cm cb' cd =>
          rw [hstC] at hks
          obtain ⟨hca, hcm, hcb'', hcd⟩ := hks
          dsimp only at hca hcm hcb'' hcd
          exact ⟨by change ca + 0 + 3 ≤ 34; omega,
                 by change cm + 4 + 4 ≤ 12; omega,
                 by change cb' + 0 + 1 ≤ 11; omega,
                 by change cd + 0 + 0 ≤ 0; omega⟩
      · simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hre, hx5s]
      · simp only [scrubWords, hgtF, Bool.false_eq_true, ↓reduceIte, hbad]
        rw [houtf, hre, hre, hre, hx5s, hx29s, MachineState.getReg_x0]
      · simp only [hgtF, hbad, Bool.false_or, ↓reduceIte]
        refine ⟨hx12f, ?_⟩
        rw [hefff, heff, hx5s, hx6s, MachineState.getReg_x0]
    by_cases hmir : (c != m) = true
    · have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) := by
        rw [hp11', hx5_10, hx6_10, hmir, if_t rfl, hp10]; rfl
      exact repairKeepHelper s11 24
        (stepN_trans hpre (by rw [stepN_one]; exact hs11)) hcode11 hp11
        (by rw [hk11, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩)
        (by rw [hr11, hx1_10]) (by rw [hr11, hx5_10]) (by rw [hr11, hx6_10])
        (by rw [hr11, hx29_10]) (by rw [hr11, hx16_10]) (by rw [hr11, hx17_10])
        (by simp [hmir])
    · have hmirF : (c != m) = false := Bool.eq_false_iff.mpr hmir
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 10) := by
        rw [hp11', hx5_10, hx6_10, hmirF]; simp [hp10]; rfl
      -- 10: BNE x7, x29, scrub_repair_keep (idx 41)
      obtain ⟨s12, hs12, hp12', hc12, _, hk12, hr12⟩ :=
        mk_step_pc (step_BNE s11 .x7 .x29 (BitVec.ofNat 13 ((41 - 10) * 4))
          (fetch_at s11 10 _ hcode11 hp11 rfl (by decide)) rfl (by intro _; rw [hp11]; rfl))
      have hcode12 : s12.code = loadWords CODE_BASE candidateWords := hc12.trans hcode11
      have hpre12 : stepN 25 (initStab [c, m, p, cl] 0#64) = some s12 :=
        stepN_trans hpre (by rw [stepN_cons 1 s10 s11 hs11, stepN_cons 0 s11 s12 hs12, stepN_zero])
      by_cases hpar : (p != bitParity64 c) = true
      · have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 41) := by
          rw [hp12', hr11, hx7_10, hr11, hx29_10, hpar, if_t rfl, hp11]; rfl
        exact repairKeepHelper s12 25 hpre12 hcode12 hp12
          (by rw [hk12, hk11, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩)
          (by rw [hr12, hr11, hx1_10]) (by rw [hr12, hr11, hx5_10]) (by rw [hr12, hr11, hx6_10])
          (by rw [hr12, hr11, hx29_10]) (by rw [hr12, hr11, hx16_10]) (by rw [hr12, hr11, hx17_10])
          (by simp [hpar])
      · have hparF : (p != bitParity64 c) = false := Bool.eq_false_iff.mpr hpar
        have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 11) := by
          rw [hp12', hr11, hx7_10, hr11, hx29_10, hparF]; simp [hp11]; rfl
        -- 11: ADDI x31, x0, 1
        obtain ⟨s13, hs13, hp13', hc13, _, hk13, hr13⟩ :=
          mk_step_reg (by decide) (step_ADDI s12 .x31 .x0 1#12 (fetch_at s12 11 _ hcode12 hp12 rfl (by decide)))
        have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 12) := by rw [hp13', hp12]; rfl
        have hx31_13 : s13.getReg .x31 = 1#64 := by rw [hr13, if_t rfl, MachineState.getReg_x0]; rfl
        have hx28_13 : s13.getReg .x28 = cl := by rw [hr13, if_f (by decide), hr12, hr11, hx28_10]
        -- 12: BNE x28, x31, scrub_promote (idx 21)
        obtain ⟨s14, hs14, hp14', hc14, _, hk14, hr14⟩ :=
          mk_step_pc (step_BNE s13 .x28 .x31 (BitVec.ofNat 13 ((21 - 12) * 4))
            (fetch_at s13 12 _ (hc13.trans hcode12) hp13 rfl (by decide)) rfl (by intro _; rw [hp13]; rfl))
        have hcode14 : s14.code = loadWords CODE_BASE candidateWords := hc14.trans (hc13.trans hcode12)
        have hpre14 : stepN 27 (initStab [c, m, p, cl] 0#64) = some s14 :=
          stepN_trans hpre12 (by rw [stepN_cons 1 s12 s13 hs13, stepN_cons 0 s13 s14 hs14, stepN_zero])
        have hk14Eq : s14.cost = {{ alu := 16, mem := 4, branch := 7, mulDiv := 0 }} := by
          rw [hk14, hk13, hk12, hk11, hk10Eq]; rfl
        have hx1_14 : s14.getReg .x1 = HALT_ADDR := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx1_10]
        have hx5_14 : s14.getReg .x5 = c := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx5_10]
        have hx6_14 : s14.getReg .x6 = m := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx6_10]
        have hx7_14 : s14.getReg .x7 = p := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx7_10]
        have hx28_14 : s14.getReg .x28 = cl := by rw [hr14, hx28_13]
        have hx29_14 : s14.getReg .x29 = bitParity64 c := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx29_10]
        have hx16_14 : s14.getReg .x16 = OUT_BASE := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx16_10]
        have hx17_14 : s14.getReg .x17 = EFFECT_BASE := by rw [hr14, hr13, if_f (by decide), hr12, hr11, hx17_10]
        by_cases hcl : (cl != 1#64) = true
        · -- Branch C: valid_now && clean != 1 -> scrub_promote (21..33)
          have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 21) := by
            rw [hp14', hx28_13, hx31_13, hcl, if_t rfl, hp13]; rfl
          obtain ⟨s15, hs15, hp15', hc15, _, hk15, hr15⟩ :=
            mk_step_reg (by decide) (step_ADDI s14 .x28 .x0 1#12 (fetch_at s14 21 _ hcode14 hp14 rfl (by decide)))
          have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 22) := by rw [hp15', hp14]; rfl
          have hx28_15 : s15.getReg .x28 = 1#64 := by rw [hr15, if_t rfl, MachineState.getReg_x0]; rfl
          have hx5_15 : s15.getReg .x5 = c := by rw [hr15, if_f (by decide), hx5_14]
          obtain ⟨se, hse, hpe, hce, hke, hre, heff⟩ :=
            step_write_eff s15 22 .x28 .x5 .x0 .x0 (hc15.trans hcode14) hp15
              (by rw [hr15, if_f (by decide), hx17_14]) rfl rfl rfl rfl (by decide)
          obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, hefff⟩ :=
            step_emit4_ret se 26 .x5 .x5 .x29 .x28 .x5 0#12 1#12 (hce.trans (hc15.trans hcode14)) hpe
              (by rw [hre, hr15, if_f (by decide), hx1_14])
              (by rw [hre, hr15, if_f (by decide), hx16_14])
              (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
          refine ⟨27 + 1 + 4 + 8, sf,
            stepN_trans (stepN_trans (stepN_trans hpre14 (by rw [stepN_one]; exact hs15)) hse) hsf,
            hpcf, ?_, hx10f, ?_, ?_, ?_⟩
          · rw [hkf, hke, hk15, hk14Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
          · simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hre, hx5_15]
          · simp only [scrubWords, hgtF, hmirF, hparF, hcl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have hx29_15 : s15.getReg .x29 = bitParity64 c := by rw [hr15, if_f (by decide), hx29_14]
            rw [houtf, hre, hre, hre, hx5_15, hx29_15, hx28_15]
          · simp only [hgtF, hmirF, hparF, hcl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            refine ⟨hx12f, ?_⟩
            rw [hefff, heff, hx28_15, hx5_15, MachineState.getReg_x0]
        · -- Branch A: valid_now && clean == 1 (13..20)
          have hclF : (cl != 1#64) = false := Bool.eq_false_iff.mpr hcl
          have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 13) := by
            rw [hp14', hx28_13, hx31_13, hclF]; simp [hp13]; rfl
          obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
            step_emit4_ret s14 13 .x5 .x6 .x7 .x28 .x5 0#12 0#12 hcode14 hp14 hx1_14 hx16_14
              (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
          refine ⟨27 + 8, sf, stepN_trans hpre14 hsf, hpcf, ?_, hx10f, ?_, ?_, ?_⟩
          · rw [hkf, hk14Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
          · simp only [hgtF, Bool.false_eq_true, ↓reduceIte]; rw [hx11f, hx5_14]
          · simp only [scrubWords, hgtF, hmirF, hparF, hclF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            rw [houtf, hx5_14, hx6_14, hx7_14, hx28_14]
          · simp only [hgtF, hmirF, hparF, hclF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            exact hx12f

private theorem rv64_increment_exec (c m p : Word) (cl : Bool)
    (_hle : c.toNat ≤ 1000) (hclInv : cl = true → c = m ∧ p = bitParity64 c) :
    let clW : Word := if cl then 1#64 else 0#64
    ∃ steps s',
      stepN steps (initStab [c, m, p, clW] 1#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x12 = 0#64 ∧
      (if cl && decide (c.toNat < 1000) then
         s'.getReg .x10 = 0#64 ∧
         s'.getReg .x11 = c + 1#64 ∧
         readOutWords s'.mem 4 = [c + 1#64, c + 1#64, bitParity64 (c + 1#64), 1#64]
       else
         s'.getReg .x10 = 1#64 ∧
         s'.getReg .x11 = 0#64 ∧
         readOutWords s'.mem 4 = [c, m, p, clW]) := by
  intro clW
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, hx5_4, hx6_4, hx7_4, hx28_4, hx12_4, hx16_4, _⟩ :=
    step_load4 c m p clW 1#64
  -- 4: BNE x12, x0, cmd_not_0 (taken -> 53)
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  -- 53: ADDI x31, x0, 1
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at s5 53 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 1#64 := by rw [hr6, if_f (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_t rfl, MachineState.getReg_x0]; rfl
  -- 54: BNE x12, x31, check_cmd2 (not taken -> 55)
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 (BitVec.ofNat 13 ((73 - 54) * 4))
      (fetch_at s6 54 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) := by
    rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  have hcode7 : s7.code = loadWords CODE_BASE candidateWords := hc7.trans (hc6.trans (hc5.trans hcode4))
  have hpre7 : stepN 7 (initStab [c, m, p, clW] 1#64) = some s7 :=
    stepN_trans hs4 (by rw [stepN_cons 2 s4 s5 hs5, stepN_cons 1 s5 s6 hs6, stepN_cons 0 s6 s7 hs7, stepN_zero])
  have hk7Eq : s7.cost = {{ alu := 1, mem := 4, branch := 2, mulDiv := 0 }} := by rw [hk7, hk6, hk5, hk4]; rfl
  have hx1_7 : s7.getReg .x1 = HALT_ADDR := by rw [hr7, hr6, if_f (by decide), hr5, hx1_4]
  have hx5_7 : s7.getReg .x5 = c := by rw [hr7, hr6, if_f (by decide), hr5, hx5_4]
  have hx6_7 : s7.getReg .x6 = m := by rw [hr7, hr6, if_f (by decide), hr5, hx6_4]
  have hx7_7 : s7.getReg .x7 = p := by rw [hr7, hr6, if_f (by decide), hr5, hx7_4]
  have hx28_7 : s7.getReg .x28 = clW := by rw [hr7, hr6, if_f (by decide), hr5, hx28_4]
  have hx31_7 : s7.getReg .x31 = 1#64 := by rw [hr7, hx31_6]
  have hx16_7 : s7.getReg .x16 = OUT_BASE := by rw [hr7, hr6, if_f (by decide), hr5, hx16_4]
  -- 55: BNE x28, x31, reject (84)
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hr8⟩ :=
    mk_step_pc (step_BNE s7 .x28 .x31 (BitVec.ofNat 13 ((84 - 55) * 4))
      (fetch_at s7 55 _ hcode7 hp7 rfl (by decide)) rfl (by intro _; rw [hp7]; rfl))
  have hcode8 : s8.code = loadWords CODE_BASE candidateWords := hc8.trans hcode7
  have hpre8 : stepN 8 (initStab [c, m, p, clW] 1#64) = some s8 :=
    stepN_trans hpre7 (by rw [stepN_one]; exact hs8)
  cases cl with
  | false =>
    -- clean == 0 -> taken to reject (84..91)
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by
      rw [hp8', hx28_7, hx31_7]; simp [clW, hp7]; rfl
    obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
      step_emit4_ret s8 84 .x5 .x6 .x7 .x28 .x0 1#12 0#12 hcode8 hp8
        (by rw [hr8, hx1_7]) (by rw [hr8, hx16_7]) (by decide)
        rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
    refine ⟨8 + 8, sf, stepN_trans hpre8 hsf, hpcf, ?_, hx12f, ?_⟩
    · rw [hkf, hk8, hk7Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hx10f, by rw [hx11f, MachineState.getReg_x0],
             by rw [houtf, hr8, hr8, hr8, hr8, hx5_7, hx6_7, hx7_7, hx28_7]⟩
  | true =>
    obtain ⟨hcm, hpar⟩ := hclInv rfl
    have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 56) := by
      rw [hp8', hx28_7, hx31_7]; simp [clW, hp7]; rfl
    -- 56: ADDI x30, x0, 1000
    obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
      mk_step_reg (by decide) (step_ADDI s8 .x30 .x0 1000#12 (fetch_at s8 56 _ hcode8 hp8 rfl (by decide)))
    have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) := by rw [hp9', hp8]; rfl
    have hx30_9 : s9.getReg .x30 = 1000#64 := by rw [hr9, if_t rfl, MachineState.getReg_x0]; rfl
    have hx5_9 : s9.getReg .x5 = c := by rw [hr9, if_f (by decide), hr8, hx5_7]
    -- 57: BGEU x5, x30, reject (84)
    obtain ⟨s10, hs10, hp10', hc10, _, hk10, hr10⟩ :=
      mk_step_pc (step_BGEU s9 .x5 .x30 (BitVec.ofNat 13 ((84 - 57) * 4))
        (fetch_at s9 57 _ (hc9.trans hcode8) hp9 rfl (by decide)) rfl (by intro _; rw [hp9]; rfl))
    have hcode10 : s10.code = loadWords CODE_BASE candidateWords := hc10.trans (hc9.trans hcode8)
    have hpre10 : stepN 10 (initStab [c, m, p, clW] 1#64) = some s10 :=
      stepN_trans hpre8 (by rw [stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero])
    have hk10Eq : s10.cost = {{ alu := 2, mem := 4, branch := 4, mulDiv := 0 }} := by
      rw [hk10, hk9, hk8, hk7Eq]; rfl
    have hx1_10 : s10.getReg .x1 = HALT_ADDR := by rw [hr10, hr9, if_f (by decide), hr8, hx1_7]
    have hx5_10 : s10.getReg .x5 = c := by rw [hr10, hx5_9]
    have hx6_10 : s10.getReg .x6 = m := by rw [hr10, hr9, if_f (by decide), hr8, hx6_7]
    have hx7_10 : s10.getReg .x7 = p := by rw [hr10, hr9, if_f (by decide), hr8, hx7_7]
    have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10, hr9, if_f (by decide), hr8, hx28_7]; rfl
    have hx16_10 : s10.getReg .x16 = OUT_BASE := by rw [hr10, hr9, if_f (by decide), hr8, hx16_7]
    by_cases hlt : c.toNat < 1000
    · have hult : BitVec.ult c 1000#64 = true := by
        unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1000, hlt]
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 58) := by
        rw [hp10', hx5_9, hx30_9, hult]; simp [hp9]; rfl
      -- 58: BNE x5, x6, reject (not taken since c == m)
      obtain ⟨s11, hs11, hp11', hc11, _, hk11, hr11⟩ :=
        mk_step_pc (step_BNE s10 .x5 .x6 (BitVec.ofNat 13 ((84 - 58) * 4))
          (fetch_at s10 58 _ hcode10 hp10 rfl (by decide)) rfl (by intro _; rw [hp10]; rfl))
      have hp11 : s11.pc = CODE_BASE + BitVec.ofNat 64 (4 * 59) := by
        rw [hp11', hx5_10, hx6_10, hcm]; simp [hp10]; rfl
      -- 59: ADDI x29, x5, 0
      obtain ⟨s12, hs12, hp12', hc12, _, hk12, hr12⟩ :=
        mk_step_reg (by decide) (step_ADDI s11 .x29 .x5 0#12 (fetch_at s11 59 _ (hc11.trans hcode10) hp11 rfl (by decide)))
      have hp12 : s12.pc = CODE_BASE + BitVec.ofNat 64 (4 * 60) := by rw [hp12', hp11]; rfl
      -- 60: JAL x3, calc_parity (92)
      obtain ⟨s13, hs13, hp13', hc13, _, hk13, hr13⟩ :=
        mk_step_reg (by decide) (step_JAL s12 .x3 (BitVec.ofNat 21 ((92 - 60) * 4))
          (fetch_at s12 60 _ (hc12.trans (hc11.trans hcode10)) hp12 rfl (by decide)) rfl (by rw [hp12]; rfl))
      have hp13 : s13.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp13', hp12]; rfl
      have hx3_13 : s13.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hr13, if_t rfl, hp12]; rfl
      have hcode13 : s13.code = loadWords CODE_BASE candidateWords := hc13.trans (hc12.trans (hc11.trans hcode10))
      -- calc_parity (14 steps) -> 61
      obtain ⟨s14, hs14, hp14', hc14, _, hk14, hx29_14', hpr14⟩ :=
        step_calc_parity s13 (CODE_BASE + BitVec.ofNat 64 (4 * 61)) hcode13 hp13 hx3_13 rfl
      have hp14 : s14.pc = CODE_BASE + BitVec.ofNat 64 (4 * 61) := by rw [hp14']; rfl
      have hx29_14 : s14.getReg .x29 = bitParity64 c := by
        rw [hx29_14', hr13, if_f (by decide), hr12, if_t rfl, hr11, hx5_10, add_imm_zero]
      have hx7_14 : s14.getReg .x7 = p := by
        rw [hpr14 .x7 (by decide) (by decide), hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx7_10]
      have hx5_14 : s14.getReg .x5 = c := by
        rw [hpr14 .x5 (by decide) (by decide), hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx5_10]
      -- 61: BNE x7, x29, reject (not taken since p == bitParity64 c)
      obtain ⟨s15, hs15, hp15', hc15, _, hk15, hr15⟩ :=
        mk_step_pc (step_BNE s14 .x7 .x29 (BitVec.ofNat 13 ((84 - 61) * 4))
          (fetch_at s14 61 _ (hc14.trans hcode13) hp14 rfl (by decide)) rfl (by intro _; rw [hp14]; rfl))
      have hp15 : s15.pc = CODE_BASE + BitVec.ofNat 64 (4 * 62) := by
        rw [hp15', hx7_14, hx29_14, hpar]; simp [hp14]; rfl
      -- 62: ADDI x5, x5, 1
      obtain ⟨s16, hs16, hp16', hc16, _, hk16, hr16⟩ :=
        mk_step_reg (by decide) (step_ADDI s15 .x5 .x5 1#12 (fetch_at s15 62 _ (hc15.trans (hc14.trans hcode13)) hp15 rfl (by decide)))
      have hp16 : s16.pc = CODE_BASE + BitVec.ofNat 64 (4 * 63) := by rw [hp16', hp15]; rfl
      have hx5_16 : s16.getReg .x5 = c + 1#64 := by
        rw [hr16, if_t rfl, hr15, hx5_14]; rfl
      -- 63: ADDI x29, x5, 0
      obtain ⟨s17, hs17, hp17', hc17, _, hk17, hr17⟩ :=
        mk_step_reg (by decide) (step_ADDI s16 .x29 .x5 0#12 (fetch_at s16 63 _ (hc16.trans (hc15.trans (hc14.trans hcode13))) hp16 rfl (by decide)))
      have hp17 : s17.pc = CODE_BASE + BitVec.ofNat 64 (4 * 64) := by rw [hp17', hp16]; rfl
      -- 64: JAL x3, calc_parity (92)
      obtain ⟨s18, hs18, hp18', hc18, _, hk18, hr18⟩ :=
        mk_step_reg (by decide) (step_JAL s17 .x3 (BitVec.ofNat 21 ((92 - 64) * 4))
          (fetch_at s17 64 _ (hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13)))) hp17 rfl (by decide)) rfl (by rw [hp17]; rfl))
      have hp18 : s18.pc = CODE_BASE + BitVec.ofNat 64 (4 * 92) := by rw [hp18', hp17]; rfl
      have hx3_18 : s18.getReg .x3 = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hr18, if_t rfl, hp17]; rfl
      have hcode18 : s18.code = loadWords CODE_BASE candidateWords :=
        hc18.trans (hc17.trans (hc16.trans (hc15.trans (hc14.trans hcode13))))
      -- calc_parity (14 steps) -> 65
      obtain ⟨s19, hs19, hp19', hc19, _, hk19, hx29_19', hpr19⟩ :=
        step_calc_parity s18 (CODE_BASE + BitVec.ofNat 64 (4 * 65)) hcode18 hp18 hx3_18 rfl
      have hp19 : s19.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65) := by rw [hp19']; rfl
      have hx29_19 : s19.getReg .x29 = bitParity64 (c + 1#64) := by
        rw [hx29_19', hr18, if_f (by decide), hr17, if_t rfl, hx5_16, add_imm_zero]
      have hx5_19 : s19.getReg .x5 = c + 1#64 := by
        rw [hpr19 .x5 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide), hx5_16]
      have hx28_19 : s19.getReg .x28 = 1#64 := by
        rw [hpr19 .x28 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide),
            hr16, if_f (by decide), hr15, hpr14 .x28 (by decide) (by decide),
            hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx28_10]
      have hx1_19 : s19.getReg .x1 = HALT_ADDR := by
        rw [hpr19 .x1 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide),
            hr16, if_f (by decide), hr15, hpr14 .x1 (by decide) (by decide),
            hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx1_10]
      have hx16_19 : s19.getReg .x16 = OUT_BASE := by
        rw [hpr19 .x16 (by decide) (by decide), hr18, if_f (by decide), hr17, if_f (by decide),
            hr16, if_f (by decide), hr15, hpr14 .x16 (by decide) (by decide),
            hr13, if_f (by decide), hr12, if_f (by decide), hr11, hx16_10]
      obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
        step_emit4_ret s19 65 .x5 .x5 .x29 .x28 .x5 0#12 0#12 (hc19.trans hcode18) hp19
          hx1_19 hx16_19 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      have hmid1 : stepN 3 s10 = some s13 := by
        rw [stepN_cons 2 s10 s11 hs11, stepN_cons 1 s11 s12 hs12, stepN_cons 0 s12 s13 hs13, stepN_zero]
      have hmid2 : stepN 4 s14 = some s18 := by
        rw [stepN_cons 3 s14 s15 hs15, stepN_cons 2 s15 s16 hs16, stepN_cons 1 s16 s17 hs17,
            stepN_cons 0 s17 s18 hs18, stepN_zero]
      refine ⟨10 + 3 + 14 + 4 + 14 + 8, sf,
        stepN_trans (stepN_trans (stepN_trans (stepN_trans (stepN_trans hpre10 hmid1) hs14) hmid2) hs19) hsf,
        hpcf, ?_, hx12f, ?_⟩
      · rw [hkf, hk19, hk18, hk17, hk16, hk15, hk14, hk13, hk12, hk11, hk10Eq]
        exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [Bool.true_and, hlt, decide_true, ↓reduceIte]
        exact ⟨hx10f, by rw [hx11f, hx5_19], by rw [houtf, hx5_19, hx29_19, hx28_19]⟩
    · -- counter == 1000 -> taken to reject (84..91)
      have hult : BitVec.ult c 1000#64 = false := by
        unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl; simp [h1000, hlt]
      have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by
        rw [hp10', hx5_9, hx30_9, hult]; simp [hp9]; rfl
      obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
        step_emit4_ret s10 84 .x5 .x6 .x7 .x28 .x0 1#12 0#12 hcode10 hp10
          hx1_10 hx16_10 (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
      refine ⟨10 + 8, sf, stepN_trans hpre10 hsf, hpcf, ?_, hx12f, ?_⟩
      · rw [hkf, hk10Eq]; exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [Bool.true_and, hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hx10f, by rw [hx11f, MachineState.getReg_x0],
               by rw [houtf, hx5_10, hx6_10, hx7_10, hx28_10]; rfl⟩

private theorem rv64_reset_exec (c m p cl : Word) :
    ∃ steps s',
      stepN steps (initStab [c, m, p, cl] 2#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x10 = 0#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = [0#64, 0#64, 0#64, 1#64] := by
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, _, _, _, _, hx12_4, hx16_4, _⟩ :=
    step_load4 c m p cl 2#64
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp5', hx12_4, MachineState.getReg_x0]; simp [hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at s5 53 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = 2#64 := by rw [hr6, if_f (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 (BitVec.ofNat 13 ((73 - 54) * 4))
      (fetch_at s6 54 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 73) := by
    rw [hp7', hx12_6, hx31_6]; simp [hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at s7 73 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 74) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = 2#64 := by rw [hr8, if_f (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 (BitVec.ofNat 13 ((84 - 74) * 4))
      (fetch_at s8 74 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 75) := by
    rw [hp9', hx12_8, hx31_8]; simp [hp8]; rfl
  obtain ⟨s10, hs10, hp10', hc10, _, hk10, hr10⟩ :=
    mk_step_reg (by decide) (step_ADDI s9 .x28 .x0 1#12
      (fetch_at s9 75 _ (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9 rfl (by decide)))
  have hp10 : s10.pc = CODE_BASE + BitVec.ofNat 64 (4 * 76) := by rw [hp10', hp9]; rfl
  have hx28_10 : s10.getReg .x28 = 1#64 := by rw [hr10, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s10 76 .x0 .x0 .x0 .x28 .x0 0#12 0#12
      (hc10.trans (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))))) hp10
      (by rw [hr10, if_f (by decide), hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx1_4])
      (by rw [hr10, if_f (by decide), hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 6 s4 = some s10 := by
    rw [stepN_cons 5 s4 s5 hs5, stepN_cons 4 s5 s6 hs6, stepN_cons 3 s6 s7 hs7,
        stepN_cons 2 s7 s8 hs8, stepN_cons 1 s8 s9 hs9, stepN_cons 0 s9 s10 hs10, stepN_zero]
  refine ⟨4 + 6 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hsf, hpcf, ?_, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f, ?_⟩
  · rw [hkf, hk10, hk9, hk8, hk7, hk6, hk5, hk4]; exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [houtf, hx28_10, MachineState.getReg_x0]

private theorem rv64_unknown_exec (c m p cl cmd : Word)
    (h0 : cmd ≠ 0#64) (h1 : cmd ≠ 1#64) (h2 : cmd ≠ 2#64) :
    ∃ steps s',
      stepN steps (initStab [c, m, p, cl] cmd) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval 4) ∧
      s'.getReg .x10 = 1#64 ∧
      s'.getReg .x11 = 0#64 ∧
      s'.getReg .x12 = 0#64 ∧
      readOutWords s'.mem 4 = [c, m, p, cl] := by
  obtain ⟨s4, hs4, hcode4, hp4, hk4, hx1_4, hx5_4, hx6_4, hx7_4, hx28_4, hx12_4, hx16_4, _⟩ :=
    step_load4 c m p cl cmd
  have bne0 : (cmd != 0#64) = true := by simp [bne, beq_false_of_ne h0]
  have bne1 : (cmd != 1#64) = true := by simp [bne, beq_false_of_ne h1]
  have bne2 : (cmd != 2#64) = true := by simp [bne, beq_false_of_ne h2]
  obtain ⟨s5, hs5, hp5', hc5, _, hk5, hr5⟩ :=
    mk_step_pc (step_BNE s4 .x12 .x0 (BitVec.ofNat 13 ((53 - 4) * 4))
      (fetch_at s4 4 _ hcode4 hp4 rfl (by decide)) rfl (by intro _; rw [hp4]; rfl))
  have hp5 : s5.pc = CODE_BASE + BitVec.ofNat 64 (4 * 53) := by
    rw [hp5', hx12_4, MachineState.getReg_x0, bne0, if_t rfl, hp4]; rfl
  obtain ⟨s6, hs6, hp6', hc6, _, hk6, hr6⟩ :=
    mk_step_reg (by decide) (step_ADDI s5 .x31 .x0 1#12 (fetch_at s5 53 _ (hc5.trans hcode4) hp5 rfl (by decide)))
  have hp6 : s6.pc = CODE_BASE + BitVec.ofNat 64 (4 * 54) := by rw [hp6', hp5]; rfl
  have hx12_6 : s6.getReg .x12 = cmd := by rw [hr6, if_f (by decide), hr5, hx12_4]
  have hx31_6 : s6.getReg .x31 = 1#64 := by rw [hr6, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s7, hs7, hp7', hc7, _, hk7, hr7⟩ :=
    mk_step_pc (step_BNE s6 .x12 .x31 (BitVec.ofNat 13 ((73 - 54) * 4))
      (fetch_at s6 54 _ (hc6.trans (hc5.trans hcode4)) hp6 rfl (by decide)) rfl (by intro _; rw [hp6]; rfl))
  have hp7 : s7.pc = CODE_BASE + BitVec.ofNat 64 (4 * 73) := by
    rw [hp7', hx12_6, hx31_6, bne1, if_t rfl, hp6]; rfl
  obtain ⟨s8, hs8, hp8', hc8, _, hk8, hr8⟩ :=
    mk_step_reg (by decide) (step_ADDI s7 .x31 .x0 2#12 (fetch_at s7 73 _ (hc7.trans (hc6.trans (hc5.trans hcode4))) hp7 rfl (by decide)))
  have hp8 : s8.pc = CODE_BASE + BitVec.ofNat 64 (4 * 74) := by rw [hp8', hp7]; rfl
  have hx12_8 : s8.getReg .x12 = cmd := by rw [hr8, if_f (by decide), hr7, hx12_6]
  have hx31_8 : s8.getReg .x31 = 2#64 := by rw [hr8, if_t rfl, MachineState.getReg_x0]; rfl
  obtain ⟨s9, hs9, hp9', hc9, _, hk9, hr9⟩ :=
    mk_step_pc (step_BNE s8 .x12 .x31 (BitVec.ofNat 13 ((84 - 74) * 4))
      (fetch_at s8 74 _ (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4)))) hp8 rfl (by decide)) rfl (by intro _; rw [hp8]; rfl))
  have hp9 : s9.pc = CODE_BASE + BitVec.ofNat 64 (4 * 84) := by
    rw [hp9', hx12_8, hx31_8, bne2, if_t rfl, hp8]; rfl
  obtain ⟨sf, hsf, hpcf, hkf, hx10f, hx11f, hx12f, houtf, _⟩ :=
    step_emit4_ret s9 84 .x5 .x6 .x7 .x28 .x0 1#12 0#12
      (hc9.trans (hc8.trans (hc7.trans (hc6.trans (hc5.trans hcode4))))) hp9
      (by rw [hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx1_4])
      (by rw [hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5, hx16_4])
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl (by decide)
  have hmid : stepN 5 s4 = some s9 := by
    rw [stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6, stepN_cons 2 s6 s7 hs7,
        stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]
  refine ⟨4 + 5 + 8, sf, stepN_trans (stepN_trans hs4 hmid) hsf, hpcf, ?_, hx10f,
    by rw [hx11f, MachineState.getReg_x0], hx12f, ?_⟩
  · rw [hkf, hk9, hk8, hk7, hk6, hk5, hk4]; exact ⟨by decide, by decide, by decide, by decide⟩
  · rw [houtf, hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hr9, hr8, if_f (by decide), hr7, hr6, if_f (by decide), hr5,
        hx5_4, hx6_4, hx7_4, hx28_4]

/-! ## 6. Operational Semantics (`denoteExtMachineValid`) Lemmas for All 3 Handlers -/

private theorem extractV3StateVals_selfStab (vars : List (String × ExtVal))
    (c m p : Word) (cl : Bool)
    (hc : lookupStr vars "counter" = some (.u64 c))
    (hm : lookupStr vars "mirror" = some (.u64 m))
    (hp : lookupStr vars "parity" = some (.u64 p))
    (hcl : lookupStr vars "clean" = some (.bool cl)) :
    extractExtStateVals selfStabMachine.structs selfStabMachine.enums selfStabMachine.states vars =
      some [.u64 c, .u64 m, .u64 p, .bool cl] := by
  change (match lookupStr vars "counter" with
    | none => none
    | some v0 =>
      if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v0 .u64) .u64 then
        (match lookupStr vars "mirror" with
         | none => none
         | some v1 =>
           if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v1 .u64) .u64 then
             (match lookupStr vars "parity" with
              | none => none
              | some v2 =>
                if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v2 .u64) .u64 then
                  (match lookupStr vars "clean" with
                   | none => none
                   | some v3 =>
                     if ExtVal.hasTypeBool [] [] EXT_TYPE_FUEL (coerceExtValToType [] [] EXT_TYPE_FUEL v3 .bool) .bool then
                       some [coerceExtValToType [] [] EXT_TYPE_FUEL v3 .bool]
                     else none).map (coerceExtValToType [] [] EXT_TYPE_FUEL v2 .u64 :: ·)
                else none).map (coerceExtValToType [] [] EXT_TYPE_FUEL v1 .u64 :: ·)
           else none).map (coerceExtValToType [] [] EXT_TYPE_FUEL v0 .u64 :: ·)
      else none) = _
  rw [hc, hm, hp, hcl]; rfl

private theorem decVal_u64 (w : Word) (rest : List Word) :
    decodeExtVal [] [] .u64 (w :: rest) = some (.u64 w, rest) := rfl

private theorem decVal_bool (w : Word) (rest : List Word) :
    decodeExtVal [] [] .bool (w :: rest) =
      (if w == 0#64 then some (.bool false, rest)
       else if w == 1#64 then some (.bool true, rest)
       else none) := rfl

private theorem decodeV3MachineOut_selfStab_ok_u64_noeff (s' : MachineState) (cmd c m p rep : Word) (cl : Bool)
    (hokTy : extCmdOkTy selfStabMachine cmd = .u64)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = rep) (hx12 : s'.getReg .x12 = 0#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64]) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' =
      some {{ status := 0#64, reply := some (.u64 rep),
              postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }} := by
  unfold decodeExtMachineOut
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  rw [hokTy, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl, hs0, he0]
  rfl

private theorem decodeV3MachineOut_selfStab_ok_u64_eff0 (s' : MachineState) (c m p rep ec em0 : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = rep) (hx12 : s'.getReg .x12 = 1#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64])
    (heff : readEffectAt EFFECT_BASE s'.mem 0 = {{ tag := 0#64, arg0 := ec, arg1 := em0, arg2 := 0#64 }}) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine 0#64) s' =
      some {{ status := 0#64, reply := some (.u64 rep),
              postState := [.u64 c, .u64 m, .u64 p, .bool cl],
              effects := [{{ name := "fault_detected", tag := 0, args := [.u64 ec, .u64 em0] }}] }} := by
  unfold decodeExtMachineOut
  have hok : extCmdOkTy selfStabMachine 0#64 = .u64 := rfl
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  have heffs : selfStabMachine.effects =
      [{{ name := "fault_detected", tag := 0, params := [{{ name := "raw_count", ty := .u64 }}, {{ name := "raw_mirror", ty := .u64 }}] }},
       {{ name := "fault_repaired", tag := 1, params := [{{ name := "repaired_count", ty := .u64 }}] }}] := rfl
  have hreFun : readEffects s'.mem =
      fun n => if n = 1 then [{{ tag := 0#64, arg0 := ec, arg1 := em0, arg2 := 0#64 }}]
               else readEffects s'.mem n := by
    funext n; split
    · next hn => subst hn; change [readEffectAt EFFECT_BASE s'.mem 0] = _; rw [heff]
    · rfl
  rw [hok, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl,
      hs0, he0, heffs, hreFun]
  rfl

private theorem decodeV3MachineOut_selfStab_ok_u64_eff1 (s' : MachineState) (c m p rep ec : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = rep) (hx12 : s'.getReg .x12 = 1#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64])
    (heff : readEffectAt EFFECT_BASE s'.mem 0 = {{ tag := 1#64, arg0 := ec, arg1 := 0#64, arg2 := 0#64 }}) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine 0#64) s' =
      some {{ status := 0#64, reply := some (.u64 rep),
              postState := [.u64 c, .u64 m, .u64 p, .bool cl],
              effects := [{{ name := "fault_repaired", tag := 1, args := [.u64 ec] }}] }} := by
  unfold decodeExtMachineOut
  have hok : extCmdOkTy selfStabMachine 0#64 = .u64 := rfl
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  have heffs : selfStabMachine.effects =
      [{{ name := "fault_detected", tag := 0, params := [{{ name := "raw_count", ty := .u64 }}, {{ name := "raw_mirror", ty := .u64 }}] }},
       {{ name := "fault_repaired", tag := 1, params := [{{ name := "repaired_count", ty := .u64 }}] }}] := rfl
  have hreFun : readEffects s'.mem =
      fun n => if n = 1 then [{{ tag := 1#64, arg0 := ec, arg1 := 0#64, arg2 := 0#64 }}]
               else readEffects s'.mem n := by
    funext n; split
    · next hn => subst hn; change [readEffectAt EFFECT_BASE s'.mem 0] = _; rw [heff]
    · rfl
  rw [hok, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl,
      hs0, he0, heffs, hreFun]
  rfl

private theorem decodeV3MachineOut_selfStab_ok_unit_noeff (s' : MachineState) (c m p : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 0#64) (hx11 : s'.getReg .x11 = 0#64) (hx12 : s'.getReg .x12 = 0#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64]) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine 2#64) s' =
      some {{ status := 0#64, reply := some .unit,
              postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }} := by
  unfold decodeExtMachineOut
  have hok : extCmdOkTy selfStabMachine 2#64 = .unit := rfl
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  rw [hok, hx10, hx11, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl, hs0, he0]
  rfl

private theorem decodeV3MachineOut_selfStab_reject (s' : MachineState) (cmd c m p : Word) (cl : Bool)
    (hx10 : s'.getReg .x10 = 1#64) (hx12 : s'.getReg .x12 = 0#64)
    (hout : readOutWords s'.mem 4 = [c, m, p, if cl then 1#64 else 0#64]) :
    decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' =
      some {{ status := 1#64, reply := none,
              postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }} := by
  unfold decodeExtMachineOut
  have hs0 : selfStabMachine.structs = [] := rfl
  have he0 : selfStabMachine.enums = [] := rfl
  rw [hx10, hx12, decodeV3StateFromMem_selfStab s'.mem c m p _ cl hout rfl, hs0, he0]
  rfl

private theorem lookup_scrub : lookupExtHandler selfStabMachine.handlers 0 = some selfStabMachine.handlers[0] := rfl
private theorem lookup_inc : lookupExtHandler selfStabMachine.handlers 1 = some selfStabMachine.handlers[1] := rfl
private theorem lookup_reset : lookupExtHandler selfStabMachine.handlers 2 = some selfStabMachine.handlers[2] := rfl

private theorem exec_scrub_prefix (env0 : ExtEnv) (c : Word) (validNow : Bool) (res : ExtStmtResult)
    (hclamped : evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter")) = .u64 c)
    (hvalidE : evalExtExpr EXT_EVAL_FUEL (env0.bind "clamped" (.u64 c))
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"]))) = .bool validNow)
    (hrest : ExecExtStmtsAux 126 ((env0.bind "clamped" (.u64 c)).bind "valid_now" (.bool validNow))
      [] [] false selfStabMachine.handlers[0].stmts.tail.tail res) :
    ExecExtStmts env0 selfStabMachine.handlers[0].stmts res := by
  change evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter")) ≠ .err ∧
    ExecExtStmtsAux 127 (env0.bind "clamped" (evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter"))))
      [] [] false selfStabMachine.handlers[0].stmts.tail res
  rw [hclamped]
  refine ⟨ExtVal.noConfusion, ?_⟩
  change evalExtExpr EXT_EVAL_FUEL (env0.bind "clamped" (.u64 c))
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"]))) ≠ .err ∧
    ExecExtStmtsAux 126 ((env0.bind "clamped" (.u64 c)).bind "valid_now" (evalExtExpr EXT_EVAL_FUEL (env0.bind "clamped" (.u64 c))
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])))))
      [] [] false selfStabMachine.handlers[0].stmts.tail.tail res
  rw [hvalidE]
  exact ⟨ExtVal.noConfusion, hrest⟩

private theorem exec_ifElse_true (f : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (cond : ExtExpr) (t e rest : List ExtStmt) (res : ExtStmtResult)
    (hc : evalExtPred env cond)
    (hnext : ExecExtStmtsAux f env em dec pers (t ++ rest) res) :
    ExecExtStmtsAux (f + 1) env em dec pers (.ifElse cond t e :: rest) res :=
  Or.inl ⟨hc, hnext⟩

private theorem exec_ifElse_false (f : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (cond : ExtExpr) (t e rest : List ExtStmt) (res : ExtStmtResult)
    (hc : evalExtPredFalse env cond)
    (hnext : ExecExtStmtsAux f env em dec pers (e ++ rest) res) :
    ExecExtStmtsAux (f + 1) env em dec pers (.ifElse cond t e :: rest) res :=
  Or.inr ⟨hc, hnext⟩

private theorem exec_nextAssign_var (f : Nat) (env : ExtEnv) (em : List ExtEffectEvent)
    (dec : List ExtVal) (pers : Bool) (nm : String) (e : ExtExpr) (v : ExtVal)
    (rest : List ExtStmt) (res : ExtStmtResult)
    (hv : evalExtExpr EXT_EVAL_FUEL env e = v) (hne : v ≠ .err)
    (hnext : ExecExtStmtsAux f {{ env with vars := updateStr env.vars nm v }} em dec pers rest res) :
    ExecExtStmtsAux (f + 1) env em dec pers (.nextAssign (.var nm) e :: rest) res := by
  unfold ExecExtStmtsAux; dsimp only; rw [hv]
  refine ⟨hne, ?_⟩
  cases hv' : v with
  | err => exact absurd hv' hne
  | _ => subst hv'; exact hnext

private theorem denote_scrub_valid (c m p : Word) (cl : Bool) (hle : c.toNat ≤ 1000)
    (hclInv : cl = true → c = m ∧ p = bitParity64 c) :
    let validNow := (c == m) && (p == bitParity64 c)
    let out : ExtMachineOut :=
      if validNow && cl then
        {{ status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }}
      else if !validNow then
        {{ status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool false],
           effects := [{{ name := "fault_detected", tag := 0, args := [.u64 c, .u64 m] }}] }}
      else
        {{ status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool true],
           effects := [{{ name := "fault_repaired", tag := 1, args := [.u64 c] }}] }}
    denoteExtMachineValid selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] 0#64 [] out none := by
  intro validNow out
  unfold denoteExtMachineValid
  have h0 : (0#64 : Word).toNat = 0 := rfl
  rw [h0, lookup_scrub]
  dsimp only
  let env0 : ExtEnv :=
    {{ locals := [],
       vars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                ("MAX_COUNT", .u64 1000#64)],
       oldVars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                   ("MAX_COUNT", .u64 1000#64)],
       defs := selfStabMachine.defs,
       structs := [],
       enums := [] }}
  have h1000 : (1000#64 : Word).toNat = 1000 := rfl
  have hclamped : evalExtExpr EXT_EVAL_FUEL env0
      (.ite (.binOp .gt (.var "counter") (.var "MAX_COUNT")) (.var "MAX_COUNT") (.var "counter")) = .u64 c := by
    have hgtF : evalExtExpr 255 env0 (.binOp .gt (.var "counter") (.var "MAX_COUNT")) = .bool false := by
      rw [evalV3Expr_gt_u64 254 env0 _ _ c 1000#64 rfl rfl]
      congr 1; exact decide_eq_false (by omega)
    exact evalV3Expr_ite_false 255 env0 _ _ _ hgtF
  let env1 := env0.bind "clamped" (.u64 c)
  have hbp1 : evalExtExpr 253 env1 (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
    eval_bit_parity_u64_rfl c
  have hvalidE : evalExtExpr EXT_EVAL_FUEL env1
      (.binOp .and
        (.binOp .and
          (.binOp .le (.var "counter") (.var "MAX_COUNT"))
          (.binOp .eq (.var "counter") (.var "mirror")))
        (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"]))) = .bool validNow := by
    have hleE : evalExtExpr 254 env1 (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true := by
      rw [evalV3Expr_le_u64 253 env1 _ _ c 1000#64 rfl rfl]
      congr 1; exact decide_eq_true (by omega)
    have hcmE : evalExtExpr 254 env1 (.binOp .eq (.var "counter") (.var "mirror")) = .bool (c == m) :=
      evalV3Expr_eq_u64 253 env1 _ _ c m rfl rfl
    have hpeE : evalExtExpr 254 env1 (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) =
        .bool (p == bitParity64 c) :=
      evalV3Expr_eq_u64 253 env1 _ _ p (bitParity64 c) rfl hbp1
    have hand1 := evalV3Expr_and 254 env1 _ _ true (c == m) hleE hcmE
    rw [Bool.true_and] at hand1
    exact evalV3Expr_and 255 env1 _ _ (c == m) (p == bitParity64 c) hand1 hpeE
  let env2 := env1.bind "valid_now" (.bool validNow)
  cases hvn : validNow with
  | true =>
    have hcmEq : c = m := by
      have h1 : (c == m && p == bitParity64 c) = true := hvn
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
    have hparEq : p = bitParity64 c := by
      have h1 : (c == m && p == bitParity64 c) = true := hvn
      simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2
    cases cl with
    | true =>
      refine ⟨rfl, .ok env2 (.u64 c) [] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
      · apply exec_scrub_prefix env0 c validNow _ hclamped hvalidE
        have hcond : evalExtPred env2 (.binOp .and (.var "valid_now") (.var "clean")) :=
          evalV3Expr_and 255 env2 (.var "valid_now") (.var "clean") true true
            (evalV3Expr_var_some 254 env2 "valid_now" (.bool true) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn])) rfl
        exact exec_ifElse_true 125 env2 [] [] false _ _ _ [] _ hcond ⟨ExtVal.noConfusion, rfl⟩
      · simp [out, hvn]
      · simp only [out, hvn, Bool.and_self, ↓reduceIte]; rfl
      · simp only [out, hvn, Bool.and_self, ↓reduceIte]
        exact extractV3StateVals_selfStab env2.vars c m p true rfl rfl rfl rfl
      · simp [out, hvn]
    | false =>
      let env3 := {{ env2 with vars := updateStr env2.vars "clean" (.bool true) }}
      let ev : ExtEffectEvent := {{ name := "fault_repaired", tag := 1, args := [.u64 c] }}
      let env4 := {{ env3 with traceEffects := env3.traceEffects ++ [ev] }}
      refine ⟨rfl, .ok env4 (.u64 c) [ev] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
      · apply exec_scrub_prefix env0 c validNow _ hclamped hvalidE
        have hcond1 : evalExtPredFalse env2 (.binOp .and (.var "valid_now") (.var "clean")) :=
          evalV3Expr_and 255 env2 (.var "valid_now") (.var "clean") true false
            (evalV3Expr_var_some 254 env2 "valid_now" (.bool true) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn])) rfl
        have hcond2 : evalExtPredFalse env2 (.unOp .not (.var "valid_now")) :=
          evalV3Expr_not 255 env2 (.var "valid_now") true
            (evalV3Expr_var_some 254 env2 "valid_now" (.bool true) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn]))
        apply exec_ifElse_false 125 env2 [] [] false _ _ _ [] _ hcond1
        apply exec_ifElse_false 124 env2 [] [] false _ _ _ [] _ hcond2
        refine ⟨ExtVal.noConfusion, ?_⟩
        simp only [applyExtLValueUpdate]
        refine ⟨fun a ha => by simp only [List.map, List.mem_singleton] at ha; subst ha; exact ExtVal.noConfusion, ?_⟩
        exact ⟨ExtVal.noConfusion, rfl⟩
      · simp [out, hvn]
      · simp only [out, hvn, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [out, hvn, Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        subst hcmEq; subst hparEq
        exact extractV3StateVals_selfStab env4.vars c c (bitParity64 c) true rfl rfl rfl rfl
      · simp [out, hvn, ev]
  | false =>
    let env3 := {{ env2 with vars := updateStr env2.vars "counter" (.u64 c) }}
    let env4 := {{ env3 with vars := updateStr env3.vars "mirror" (.u64 c) }}
    let env5 := {{ env4 with vars := updateStr env4.vars "parity" (.u64 (bitParity64 c)) }}
    let env6 := {{ env5 with vars := updateStr env5.vars "clean" (.bool false) }}
    let ev : ExtEffectEvent := {{ name := "fault_detected", tag := 0, args := [.u64 c, .u64 m] }}
    let env7 := {{ env6 with traceEffects := env6.traceEffects ++ [ev] }}
    have hbp4 : evalExtExpr EXT_EVAL_FUEL env4 (.call "bit_parity" [.var "clamped"]) = .u64 (bitParity64 c) :=
      eval_bit_parity_u64_rfl c
    refine ⟨rfl, .ok env7 (.u64 c) [ev] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
    · apply exec_scrub_prefix env0 c validNow _ hclamped hvalidE
      have hcond1 : evalExtPredFalse env2 (.binOp .and (.var "valid_now") (.var "clean")) :=
        evalV3Expr_and 255 env2 (.var "valid_now") (.var "clean") false cl
          (evalV3Expr_var_some 254 env2 "valid_now" (.bool false) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn])) rfl
      have hcond2 : evalExtPred env2 (.unOp .not (.var "valid_now")) :=
        evalV3Expr_not 255 env2 (.var "valid_now") false
          (evalV3Expr_var_some 254 env2 "valid_now" (.bool false) (by simp [env2, ExtEnv.bind, ExtEnv.lookup, lookupStr, hvn]))
      apply exec_ifElse_false 125 env2 [] [] false _ _ _ [] _ hcond1
      apply exec_ifElse_true 124 env2 [] [] false _ _ _ [] _ hcond2
      apply exec_nextAssign_var 123 env2 [] [] false "counter" (.var "clamped") (.u64 c) _ _ rfl ExtVal.noConfusion
      apply exec_nextAssign_var 122 env3 [] [] false "mirror" (.var "clamped") (.u64 c) _ _ rfl ExtVal.noConfusion
      apply exec_nextAssign_var 121 env4 [] [] false "parity" (.call "bit_parity" [.var "clamped"]) (.u64 (bitParity64 c)) _ _ hbp4 ExtVal.noConfusion
      apply exec_nextAssign_var 120 env5 [] [] false "clean" (.boolLit false) (.bool false) _ _ rfl ExtVal.noConfusion
      refine ⟨fun a ha => by simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> exact ExtVal.noConfusion, ?_⟩
      exact ⟨ExtVal.noConfusion, rfl⟩
    · simp [out, hvn]
    · simp only [out, hvn, Bool.false_and, Bool.not_false, ↓reduceIte]; rfl
    · simp only [out, hvn, Bool.false_and, Bool.not_false, ↓reduceIte]
      exact extractV3StateVals_selfStab env7.vars c c (bitParity64 c) false rfl rfl rfl rfl
    · simp [out, hvn, ev]

private theorem denote_increment_valid (c m p : Word) (cl : Bool)
    (hle : c.toNat ≤ 1000) (hclInv : cl = true → c = m ∧ p = bitParity64 c) :
    let out : ExtMachineOut :=
      if cl && decide (c.toNat < 1000) then
        {{ status := 0#64, reply := some (.u64 (c + 1#64)),
           postState := [.u64 (c + 1#64), .u64 (c + 1#64), .u64 (bitParity64 (c + 1#64)), .bool true],
           effects := [] }}
      else
        {{ status := 1#64, reply := none,
           postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }}
    denoteExtMachineValid selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] 1#64 [] out none := by
  intro out
  unfold denoteExtMachineValid
  have h1 : (1#64 : Word).toNat = 1 := rfl
  rw [h1, lookup_inc]
  dsimp only
  let env0 : ExtEnv :=
    {{ locals := [],
       vars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                ("MAX_COUNT", .u64 1000#64)],
       oldVars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                   ("MAX_COUNT", .u64 1000#64)],
       defs := selfStabMachine.defs,
       structs := [],
       enums := [] }}
  have h1000 : (1000#64 : Word).toNat = 1000 := rfl
  cases cl with
  | false =>
    refine ⟨rfl, .reject [] true, ?_, ?_⟩
    · unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux
      right
      exact ⟨rfl, rfl⟩
    · simp [out]
  | true =>
    obtain ⟨hcm, hpar⟩ := hclInv rfl
    have hr1 : evalExtPred env0 (.var "clean") := rfl
    have hr2 : evalExtPred env0 (.binOp .le (.var "counter") (.var "MAX_COUNT")) := by
      change evalExtExpr 256 env0 (.binOp .le (.var "counter") (.var "MAX_COUNT")) = .bool true
      rw [evalV3Expr_le_u64 255 env0 _ _ c 1000#64 rfl rfl]
      congr 1; exact decide_eq_true (by omega)
    have hr3 : evalExtPred env0 (.binOp .eq (.var "counter") (.var "mirror")) := by
      change evalExtExpr 256 env0 (.binOp .eq (.var "counter") (.var "mirror")) = .bool true
      rw [evalV3Expr_eq_u64 255 env0 _ _ c m rfl rfl, hcm, beq_self_eq_true]
    have hr4 : evalExtPred env0 (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) := by
      change evalExtExpr 256 env0 (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) = .bool true
      have hbp : evalExtExpr 255 env0 (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
        eval_bit_parity_u64_rfl c
      rw [evalV3Expr_eq_u64 255 env0 _ _ p (bitParity64 c) rfl hbp, hpar, beq_self_eq_true]
    by_cases hlt : c.toNat < 1000
    · have hr5 : evalExtPred env0 (.binOp .lt (.var "counter") (.var "MAX_COUNT")) := by
        change evalExtExpr 256 env0 (.binOp .lt (.var "counter") (.var "MAX_COUNT")) = .bool true
        rw [evalV3Expr_lt_u64 255 env0 _ _ c 1000#64 rfl rfl]
        congr 1; exact decide_eq_true (by omega)
      let env1 := env0.bind "next_val" (.u64 (c + 1#64))
      let env2 := {{ env1 with vars := updateStr env1.vars "counter" (.u64 (c + 1#64)) }}
      let env3 := {{ env2 with vars := updateStr env2.vars "mirror" (.u64 (c + 1#64)) }}
      let env4 := {{ env3 with vars := updateStr env3.vars "parity" (.u64 (bitParity64 (c + 1#64))) }}
      have hbpNext : evalExtExpr EXT_EVAL_FUEL env3 (.call "bit_parity" [.var "next_val"]) =
          .u64 (bitParity64 (c + 1#64)) :=
        eval_bit_parity_u64_rfl (c + 1#64)
      refine ⟨rfl, .ok env4 (.u64 (c + 1#64)) [] [] false, ?_, ?_, ?_, rfl, ?_, ?_, fun h => by cases h⟩
      · change ExecExtStmts env0 selfStabMachine.handlers[1].stmts (.ok env4 (.u64 (c + 1#64)) [] [] false)
        unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only [selfStabMachine]
        left; refine ⟨hr1, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr2, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr3, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr4, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr5, ?_⟩
        unfold ExecExtStmtsAux; dsimp only
        have hadd : evalExtExpr EXT_EVAL_FUEL env0 (.binOp .add (.var "counter") (.u64Lit 1#64)) = .u64 (c + 1#64) := rfl
        rw [hadd]
        refine ⟨ExtVal.noConfusion, ?_⟩
        apply exec_nextAssign_var 121 env1 [] [] false "counter" (.var "next_val") (.u64 (c + 1#64)) _ _ rfl ExtVal.noConfusion
        apply exec_nextAssign_var 120 env2 [] [] false "mirror" (.var "next_val") (.u64 (c + 1#64)) _ _ rfl ExtVal.noConfusion
        apply exec_nextAssign_var 119 env3 [] [] false "parity" (.call "bit_parity" [.var "next_val"]) (.u64 (bitParity64 (c + 1#64))) _ _ hbpNext ExtVal.noConfusion
        exact ⟨ExtVal.noConfusion, rfl⟩
      · simp [out, hlt]
      · simp only [out, Bool.true_and, hlt, decide_true, ↓reduceIte]; rfl
      · simp only [out, Bool.true_and, hlt, decide_true, ↓reduceIte]
        exact extractV3StateVals_selfStab env4.vars (c + 1#64) (c + 1#64) (bitParity64 (c + 1#64)) true rfl rfl rfl rfl
      · simp [out, hlt]
    · refine ⟨rfl, .reject [] true, ?_, ?_⟩
      · unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only
        left; refine ⟨hr1, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr2, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr3, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨hr4, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; right
        refine ⟨?_, rfl⟩
        change evalExtExpr 256 env0 (.binOp .lt (.var "counter") (.var "MAX_COUNT")) = .bool false
        rw [evalV3Expr_lt_u64 255 env0 _ _ c 1000#64 rfl rfl]
        congr 1; exact decide_eq_false (by omega)
      · simp [out, hlt]

private theorem denote_reset_valid (c m p : Word) (cl : Bool) :
    denoteExtMachineValid selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl] 2#64 []
      {{ status := 0#64, reply := some .unit,
         postState := [.u64 0#64, .u64 0#64, .u64 0#64, .bool true], effects := [] }} none := by
  unfold denoteExtMachineValid
  have h2 : (2#64 : Word).toNat = 2 := rfl
  rw [h2, lookup_reset]
  dsimp only
  let env0 : ExtEnv :=
    {{ locals := [],
       vars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                ("MAX_COUNT", .u64 1000#64)],
       oldVars := [("counter", .u64 c), ("mirror", .u64 m), ("parity", .u64 p), ("clean", .bool cl),
                   ("MAX_COUNT", .u64 1000#64)],
       defs := selfStabMachine.defs,
       structs := [],
       enums := [] }}
  let env1 := {{ env0 with vars := updateStr env0.vars "counter" (.u64 0#64) }}
  let env2 := {{ env1 with vars := updateStr env1.vars "mirror" (.u64 0#64) }}
  let env3 := {{ env2 with vars := updateStr env2.vars "parity" (.u64 0#64) }}
  let env4 := {{ env3 with vars := updateStr env3.vars "clean" (.bool true) }}
  refine ⟨rfl, .ok env4 .unit [] [] false, ?_, rfl, rfl, rfl, ?_, rfl, fun h => by cases h⟩
  · unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only
    refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; refine ⟨ExtVal.noConfusion, ?_⟩; simp only [applyExtLValueUpdate]
    unfold ExecExtStmtsAux; dsimp only; exact ⟨ExtVal.noConfusion, rfl⟩
  · exact extractV3StateVals_selfStab env4.vars 0#64 0#64 0#64 true rfl rfl rfl rfl

private theorem decodeExt_ne_seed (w : InstWord) (rd : Reg)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    decodeExt w ≠ some (.seed rd) := by
  unfold decodeExt
  have h7 : (w.extractLsb' 0 7).toNat = w.toNat % 128 := by simp [BitVec.extractLsb'_toNat]
  dsimp only; rw [h7]
  intro h
  simp only [h57, h07, h27, h2f, h0f, h73, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
      · cases h
    · cases h

private theorem isSeedWord_of_base_op (w : InstWord)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    isSeedWord w = false := by
  unfold isSeedWord
  cases decode w with
  | some _ => rfl
  | none =>
    cases hx : decodeExt w with
    | none => rfl
    | some e =>
      cases e with
      | seed rd => exact absurd hx (decodeExt_ne_seed w rd h57 h07 h27 h2f h0f h73)
      | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  have hall : candidateWords.all (fun w =>
      !(w.toNat % 128 == 0x57) && !(w.toNat % 128 == 0x07) && !(w.toNat % 128 == 0x27) &&
      !(w.toNat % 128 == 0x2f) && !(w.toNat % 128 == 0x0f) && !(w.toNat % 128 == 0x73)) = true := by decide
  intro w hw
  have h1 := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact isSeedWord_of_base_op w h1.1.1.1.1.1 h1.1.1.1.1.2 h1.1.1.1.2 h1.1.1.2 h1.1.2 h1.2

/-! ## 7. Core #4 Self-Stabilization (`recover within 2 steps via scrub()`) -/

private theorem selfStab_recover_obligation :
    extMachineRecoverObligation selfStabMachine candidateWords candidateCostBound := by
  apply extMachineRecoverObligation_of_noSeed candidateWords_noSeed
  intro rc hrc
  simp only [selfStabMachine, List.mem_singleton] at hrc
  subst hrc
  refine ⟨0#64, scrubWords, ⟨_, List.Mem.head _, rfl, rfl⟩, ?_, ?_, ?_⟩
  · apply selfStabilizing_of_entry_and_closed
    · intro ws hlen
      match ws with
      | [c, m, p, cl] =>
        have hstep2 : ∃ c', c'.toNat ≤ 1000 ∧
            scrubWords (scrubWords [c, m, p, cl]) = [c', c', bitParity64 c', 1#64] := by
          unfold scrubWords
          by_cases hgt : BitVec.ult 1000#64 c = true
          · simp only [hgt, ↓reduceIte]
            have h1000 : BitVec.ult 1000#64 1000#64 = false := rfl
            have hp1000 : bitParity64 1000#64 = 0#64 := rfl
            simp only [h1000, hp1000, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            have h01 : (0#64 != 1#64) = true := rfl
            simp only [h01, ↓reduceIte]
            exact ⟨1000#64, by decide, rfl⟩
          · have hgtF : BitVec.ult 1000#64 c = false := Bool.eq_false_iff.mpr hgt
            have hle : c.toNat ≤ 1000 := by
              unfold BitVec.ult at hgtF
              have h1000 : (1000#64 : Word).toNat = 1000 := rfl
              simp only [h1000, decide_eq_false_iff_not] at hgtF
              omega
            simp only [hgtF, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (c != m || p != bitParity64 c) = true
            · simp only [hbad, ↓reduceIte, hgtF, bne_self_eq_false, Bool.or_self, Bool.false_eq_true]
              have h01 : (0#64 != 1#64) = true := rfl
              simp only [h01, ↓reduceIte]
              exact ⟨c, hle, rfl⟩
            · have hbadF : (c != m || p != bitParity64 c) = false := Bool.eq_false_iff.mpr hbad
              simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hbadF
              obtain ⟨hcm, hpar⟩ := hbadF
              by_cases hcl : (cl != 1#64) = true
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte, hcl, hgtF, bne_self_eq_false, Bool.or_self]
                exact ⟨c, hle, rfl⟩
              · have hcl1 : cl = 1#64 := by
                  have hf : (cl != 1#64) = false := Bool.eq_false_iff.mpr hcl
                  exact bne_eq_false_iff_eq.mp hf
                rw [← hcm, hpar, hcl1]
                simp only [hgtF, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact ⟨c, hle, rfl⟩
        obtain ⟨c', hle', heq'⟩ := hstep2
        change ∃ st rem, decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
          (scrubWords (scrubWords [c, m, p, cl])) = some (st, rem) ∧
          rem.all (· == 0#64) = true ∧ extMachineDomain selfStabMachine st
        rw [heq']
        refine ⟨[.u64 c', .u64 c', .u64 (bitParity64 c'), .bool true], [],
                decodeV3State_selfStab c' c' (bitParity64 c') true, rfl,
                (v3MachineDomain_selfStab_iff _).mpr ⟨c', c', bitParity64 c', true, rfl, hle', fun _ => ⟨rfl, rfl⟩⟩⟩
      | [] => change ([] : List Word).length = 4 at hlen; simp at hlen
      | [a] => change ([a] : List Word).length = 4 at hlen; simp at hlen
      | [a, b] => change ([a, b] : List Word).length = 4 at hlen; simp at hlen
      | [a, b, c] => change ([a, b, c] : List Word).length = 4 at hlen; simp at hlen
      | a :: b :: c :: d :: e :: rest =>
        change (a :: b :: c :: d :: e :: rest).length = 4 at hlen; simp at hlen
    · intro ws hP hlen
      have hlen4 : ws.length = 4 := by
        cases ws with
        | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
        | cons a tl =>
          cases tl with
          | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
          | cons b tl2 =>
            cases tl2 with
            | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
            | cons c tl3 =>
              cases tl3 with
              | nil => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
              | cons d tl4 =>
                cases tl4 with
                | nil => rfl
                | cons e tl5 => simp [scrubWords, extMachineStateWordLen, selfStabMachine, extTypeWordWidth, EXT_TYPE_FUEL] at hlen
      obtain ⟨st, rem, hdec, _, hdom⟩ := hP hlen4
      obtain ⟨c, m, p, cl, rfl, hle, hclInv⟩ := (v3MachineDomain_selfStab_iff st).mp hdom
      match ws with
      | [w0, w1, w2, w3] =>
        have hws : w0 = c ∧ w1 = m ∧ w2 = p ∧ w3 = (if cl then 1#64 else 0#64) := by
          by_cases hw3z : w3 == 0#64
          · have h0 : w3 = 0#64 := beq_iff_eq.mp hw3z
            subst h0
            have hd := decodeV3State_selfStab w0 w1 w2 false
            simp only [Bool.false_eq_true, ↓reduceIte] at hd
            rw [hd] at hdec
            simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true,
              ExtVal.u64.injEq, ExtVal.bool.injEq] at hdec
            obtain ⟨⟨e0, e1, e2, e3⟩, _⟩ := hdec
            exact ⟨e0, e1, e2, by rw [← e3]; rfl⟩
          · by_cases hw3o : w3 == 1#64
            · have h1 : w3 = 1#64 := beq_iff_eq.mp hw3o
              subst h1
              have hd := decodeV3State_selfStab w0 w1 w2 true
              simp only [↓reduceIte] at hd
              rw [hd] at hdec
              simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true,
                ExtVal.u64.injEq, ExtVal.bool.injEq] at hdec
              obtain ⟨⟨e0, e1, e2, e3⟩, _⟩ := hdec
              exact ⟨e0, e1, e2, by rw [← e3]; rfl⟩
            · have hnone : decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
                  [w0, w1, w2, w3] = none := by
                have hst0 : selfStabMachine.states =
                  [{{ name := "counter", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }},
                   {{ name := "mirror", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }},
                   {{ name := "parity", durability := .durable, ty := .u64, init := some (.u64Lit 0#64) }},
                   {{ name := "clean", durability := .durable, ty := .bool, init := some (.boolLit true) }}] := rfl
                have hs0 : selfStabMachine.structs = [] := rfl
                have he0 : selfStabMachine.enums = [] := rfl
                unfold decodeExtState
                rw [hst0, hs0, he0]
                unfold decodeExtState.go; rw [decVal_u64]; dsimp only
                unfold decodeExtState.go; rw [decVal_u64]; dsimp only
                unfold decodeExtState.go; rw [decVal_u64]; dsimp only
                unfold decodeExtState.go; rw [decVal_bool]; simp [hw3z, hw3o]
              rw [hnone] at hdec; cases hdec
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hws
        have hnotgt : BitVec.ult 1000#64 w0 = false := by
          unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl
          simp only [h1000, decide_eq_false_iff_not]; omega
        unfold scrubWords
        simp only [hnotgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hbad : (w0 != w1 || w2 != bitParity64 w0) = true
        · simp only [hbad, ↓reduceIte]
          exact ⟨[.u64 w0, .u64 w0, .u64 (bitParity64 w0), .bool false], [],
                 decodeV3State_selfStab w0 w0 (bitParity64 w0) false, rfl,
                 (v3MachineDomain_selfStab_iff _).mpr ⟨w0, w0, bitParity64 w0, false, rfl, hle, fun h => by cases h⟩⟩
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hgood : w0 = w1 ∧ w2 = bitParity64 w0 := by
            have hf : (w0 != w1 || w2 != bitParity64 w0) = false := Bool.eq_false_iff.mpr hbad
            simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf; exact hf
          cases cl with
          | false =>
            have h01 : (0#64 != 1#64) = true := rfl
            simp only [Bool.false_eq_true, ↓reduceIte, h01]
            exact ⟨[.u64 w0, .u64 w0, .u64 (bitParity64 w0), .bool true], [],
                   decodeV3State_selfStab w0 w0 (bitParity64 w0) true, rfl,
                   (v3MachineDomain_selfStab_iff _).mpr ⟨w0, w0, bitParity64 w0, true, rfl, hle, fun _ => ⟨rfl, rfl⟩⟩⟩
          | true =>
            simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
            exact ⟨[.u64 w0, .u64 w1, .u64 w2, .bool true], [],
                   decodeV3State_selfStab w0 w1 w2 true, rfl,
                   (v3MachineDomain_selfStab_iff _).mpr ⟨w0, w1, w2, true, rfl, hle, fun _ => hgood⟩⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp at hlen4
  · intro ws hlen
    have hwlen : extMachineStateWordLen selfStabMachine = 4 := rfl
    rw [hwlen] at hlen ⊢
    match ws with
    | [c, m, p, cl] =>
      unfold scrubWords
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  · intro ws hlen
    have hwlen : extMachineStateWordLen selfStabMachine = 4 := rfl
    have hsz : extMachineStateSize selfStabMachine = 4 := rfl
    rw [hwlen] at hlen ⊢
    change ∃ steps s',
      stepN steps (initStab ws 0#64) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize selfStabMachine)) ∧
      readOutWords s'.mem 4 = scrubWords ws
    rw [hsz]
    match ws with
    | [c, m, p, cl] =>
      obtain ⟨steps, s', hrun, hpc, hcost, _, _, hout, _⟩ := rv64_scrub_exec c m p cl
      exact ⟨steps, s', hrun, hpc, hcost, hout⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen

/-! ## 8. Main Constitutional Theorems (`TotalCorrectExtSpec`, `WithinBudgetExtSpec`, `NonVacuousExt`) -/

private theorem selfStab_step_def (st : List ExtVal) (cmd : Word) (args : List ExtVal)
    (hdom : extMachineDomain selfStabMachine st) (hargs : extCmdArgsValid selfStabMachine cmd args) :
    ∃ steps s' out,
      stepN steps (initExtMachineState selfStabMachine candidateWords st cmd args none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize selfStabMachine)) ∧
      (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
      decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' = some out ∧
      extMachineDomain selfStabMachine out.postState ∧
      denoteExtMachineValid selfStabMachine st cmd args out none := by
  obtain ⟨c, m, p, cl, rfl, hle, hclInv⟩ := (v3MachineDomain_selfStab_iff st).mp hdom
  let clW : Word := if cl then 1#64 else 0#64
  have hstEnc : encodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
      [.u64 c, .u64 m, .u64 p, .bool cl] = [c, m, p, clW] := by
    cases cl <;> rfl
  have hinitEq : initExtMachineState selfStabMachine candidateWords
      [.u64 c, .u64 m, .u64 p, .bool cl] cmd args none =
      initStab [c, m, p, clW] cmd := by
    unfold initExtMachineState initStab
    rw [hstEnc]
    have hparamsEmpty : ((lookupExtHandler selfStabMachine.handlers cmd.toNat).map (·.params)).getD [] = [] := by
      unfold lookupExtHandler
      by_cases h0 : (0 == cmd.toNat) = true
      · simp [selfStabMachine, h0]
      · by_cases h1 : (1 == cmd.toNat) = true
        · simp [selfStabMachine, h0, h1]
        · by_cases h2 : (2 == cmd.toNat) = true
          · simp [selfStabMachine, h0, h1, h2]
          · simp [selfStabMachine, h0, h1, h2]
    rw [hparamsEmpty]
    simp [encodeExtHandlerArgs]
  rw [hinitEq]
  by_cases hc0 : cmd = 0#64
  · subst hc0
    have hargsNil : args = [] := by
      unfold extCmdArgsValid lookupExtHandler at hargs
      have h0 : (0#64 : Word).toNat = 0 := rfl
      rw [h0] at hargs
      simp only [selfStabMachine, List.find?_cons, beq_self_eq_true, extDeclsMatchVals, List.length_nil] at hargs
      exact List.eq_nil_of_length_eq_zero hargs.1.symm
    subst hargsNil
    obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hout, heff⟩ := rv64_scrub_exec c m p clW
    have hnotgt : BitVec.ult 1000#64 c = false := by
      unfold BitVec.ult; have h1000 : (1000#64 : Word).toNat = 1000 := rfl
      simp only [h1000, decide_eq_false_iff_not]; omega
    simp only [hnotgt, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hx11 heff
    have hden := denote_scrub_valid c m p cl hle hclInv
    dsimp only at hden
    by_cases hvn : ((c == m) && (p == bitParity64 c)) = true
    · have hbadF : (c != m || p != bitParity64 c) = false := by
        have hvn' := hvn
        simp only [Bool.and_eq_true, beq_iff_eq] at hvn'
        rw [hvn'.2, hvn'.1]; simp
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at heff
      cases cl with
      | true =>
        have hclF : (clW != 1#64) = false := rfl
        simp only [hclF, Bool.false_eq_true, ↓reduceIte] at heff
        have houtEq : readOutWords s'.mem 4 = [c, m, p, 1#64] := by
          rw [hout]; unfold scrubWords
          simp only [hnotgt, hbadF, hclF, Bool.false_eq_true, ↓reduceIte]; rfl
        refine ⟨steps, s',
          {{ status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 m, .u64 p, .bool true], effects := [] }},
          hrun, hpc, hcost, ?_, ?_, hdom, ?_⟩
        · rw [heff]; decide
        · exact decodeV3MachineOut_selfStab_ok_u64_noeff s' 0#64 c m p c true rfl hx10 hx11 heff houtEq
        · rw [hvn] at hden; simpa using hden
      | false =>
        have hclT : (clW != 1#64) = true := rfl
        simp only [hclT, ↓reduceIte] at heff
        obtain ⟨hx12, heff0⟩ := heff
        have houtEq : readOutWords s'.mem 4 = [c, c, bitParity64 c, 1#64] := by
          rw [hout]; unfold scrubWords
          simp only [hnotgt, hbadF, hclT, Bool.false_eq_true, ↓reduceIte]
        refine ⟨steps, s',
          {{ status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool true],
             effects := [{{ name := "fault_repaired", tag := 1, args := [.u64 c] }}] }},
          hrun, hpc, hcost, ?_, ?_, ?_, ?_⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_ok_u64_eff1 s' c c (bitParity64 c) c c true hx10 hx11 hx12 houtEq heff0
        · exact (v3MachineDomain_selfStab_iff _).mpr ⟨c, c, bitParity64 c, true, rfl, hle, fun _ => ⟨rfl, rfl⟩⟩
        · rw [hvn] at hden; simpa using hden
    · have hvnF : ((c == m) && (p == bitParity64 c)) = false := Bool.eq_false_iff.mpr hvn
      have hbadT : (c != m || p != bitParity64 c) = true := by
        cases hcm : (c == m) <;> cases hpr : (p == bitParity64 c) <;>
          simp [hcm, hpr, bne] at hvnF ⊢
      simp only [hbadT, ↓reduceIte] at heff
      obtain ⟨hx12, heff0⟩ := heff
      have houtEq : readOutWords s'.mem 4 = [c, c, bitParity64 c, 0#64] := by
        rw [hout]; unfold scrubWords
        simp only [hnotgt, hbadT, Bool.false_eq_true, ↓reduceIte]
      refine ⟨steps, s',
        {{ status := 0#64, reply := some (.u64 c), postState := [.u64 c, .u64 c, .u64 (bitParity64 c), .bool false],
           effects := [{{ name := "fault_detected", tag := 0, args := [.u64 c, .u64 m] }}] }},
        hrun, hpc, hcost, ?_, ?_, ?_, ?_⟩
      · rw [hx12]; decide
      · exact decodeV3MachineOut_selfStab_ok_u64_eff0 s' c c (bitParity64 c) c c m false hx10 hx11 hx12 houtEq heff0
      · exact (v3MachineDomain_selfStab_iff _).mpr ⟨c, c, bitParity64 c, false, rfl, hle, fun h => by cases h⟩
      · simpa [hvnF] using hden
  · by_cases hc1 : cmd = 1#64
    · subst hc1
      have hargsNil : args = [] := by
        unfold extCmdArgsValid lookupExtHandler at hargs
        have h1 : (1#64 : Word).toNat = 1 := rfl
        rw [h1] at hargs
        simp only [selfStabMachine, List.find?_cons, beq_self_eq_true, extDeclsMatchVals] at hargs
        exact List.eq_nil_of_length_eq_zero hargs.1.symm
      subst hargsNil
      obtain ⟨steps, s', hrun, hpc, hcost, hx12, hres⟩ := rv64_increment_exec c m p cl hle hclInv
      have hden := denote_increment_valid c m p cl hle hclInv
      dsimp only at hden
      by_cases hok : (cl && decide (c.toNat < 1000)) = true
      · simp only [hok, ↓reduceIte] at hres hden
        obtain ⟨hx10, hx11, hout⟩ := hres
        have hclT : cl = true := by simp only [Bool.and_eq_true] at hok; exact hok.1
        have hlt : c.toNat < 1000 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
        have hleNext : (c + 1#64).toNat ≤ 1000 := by
          rw [BitVec.toNat_add]; have h1 : (1#64 : Word).toNat = 1 := rfl; rw [h1]; omega
        refine ⟨steps, s',
          {{ status := 0#64, reply := some (.u64 (c + 1#64)),
             postState := [.u64 (c + 1#64), .u64 (c + 1#64), .u64 (bitParity64 (c + 1#64)), .bool true],
             effects := [] }},
          hrun, hpc, hcost, ?_, ?_, ?_, hden⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_ok_u64_noeff s' 1#64 (c + 1#64) (c + 1#64) (bitParity64 (c + 1#64)) (c + 1#64) true rfl hx10 hx11 hx12 hout
        · exact (v3MachineDomain_selfStab_iff _).mpr ⟨c + 1#64, c + 1#64, bitParity64 (c + 1#64), true, rfl, hleNext, fun _ => ⟨rfl, rfl⟩⟩
      · have hokF : (cl && decide (c.toNat < 1000)) = false := Bool.eq_false_iff.mpr hok
        simp only [hokF, Bool.false_eq_true, ↓reduceIte] at hres hden
        obtain ⟨hx10, hx11, hout⟩ := hres
        refine ⟨steps, s',
          {{ status := 1#64, reply := none, postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }},
          hrun, hpc, hcost, ?_, ?_, hdom, hden⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_reject s' 1#64 c m p cl hx10 hx12 hout
    · by_cases hc2 : cmd = 2#64
      · subst hc2
        have hargsNil : args = [] := by
          unfold extCmdArgsValid lookupExtHandler at hargs
          have h2 : (2#64 : Word).toNat = 2 := rfl
          rw [h2] at hargs
          simp only [selfStabMachine, List.find?_cons, beq_self_eq_true, extDeclsMatchVals] at hargs
          exact List.eq_nil_of_length_eq_zero hargs.1.symm
        subst hargsNil
        obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hx12, hout⟩ := rv64_reset_exec c m p clW
        refine ⟨steps, s',
          {{ status := 0#64, reply := some .unit,
             postState := [.u64 0#64, .u64 0#64, .u64 0#64, .bool true], effects := [] }},
          hrun, hpc, hcost, ?_, ?_, ?_, denote_reset_valid c m p cl⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_ok_unit_noeff s' 0#64 0#64 0#64 true hx10 hx11 hx12 hout
        · exact (v3MachineDomain_selfStab_iff _).mpr ⟨0#64, 0#64, 0#64, true, rfl, by decide, fun _ => ⟨rfl, bitParity64_0.symm⟩⟩
      · -- Unknown cmd >= 3 -> atomic reject
        obtain ⟨steps, s', hrun, hpc, hcost, hx10, hx11, hx12, hout⟩ := rv64_unknown_exec c m p clW cmd hc0 hc1 hc2
        have hluNone : lookupExtHandler selfStabMachine.handlers cmd.toNat = none := by
          have hn0 : cmd.toNat ≠ 0 := fun h => hc0 (BitVec.eq_of_toNat_eq h)
          have hn1 : cmd.toNat ≠ 1 := fun h => hc1 (BitVec.eq_of_toNat_eq h)
          have hn2 : cmd.toNat ≠ 2 := fun h => hc2 (BitVec.eq_of_toNat_eq h)
          unfold lookupExtHandler
          simp only [selfStabMachine, List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hn0 h.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hn1 h.symm)
          have b2 : (2 == cmd.toNat) = false := beq_false_of_ne (fun h => hn2 h.symm)
          simp [b0, b1, b2]
        refine ⟨steps, s',
          {{ status := 1#64, reply := none, postState := [.u64 c, .u64 m, .u64 p, .bool cl], effects := [] }},
          hrun, hpc, hcost, ?_, ?_, hdom, ?_⟩
        · rw [hx12]; decide
        · exact decodeV3MachineOut_selfStab_reject s' cmd c m p cl hx10 hx12 hout
        · unfold denoteExtMachineValid; rw [hluNone]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem selfStab_total_correct :
    TotalCorrectExtSpec (.machine selfStabMachine) candidateWords candidateCostBound := by
  have hhyp : extMachineHyperObligation selfStabMachine candidateWords := by
    refine ⟨?_, fun _ h => by cases h⟩
    change (if !extMachineHasSecret selfStabMachine && selfStabMachine.hypers.isEmpty then True else _)
    have hns : (!extMachineHasSecret selfStabMachine && selfStabMachine.hypers.isEmpty) = true := by decide
    rw [hns]; trivial
  apply totalCorrectExtMachine_of_noSeed (d := selfStabMachine) (by decide) (by decide) rfl candidateWords_noSeed
    hhyp selfStab_recover_obligation (fun _ h => by cases h)
  · intro st tr cmd args steps s' out hreach hargs
    change stepN steps (initExtMachineState selfStabMachine candidateWords st cmd args none) = some s' →
      s'.pc = HALT_ADDR →
      decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' = some out →
      extMachineDomainTrace selfStabMachine out.postState (tr ++ out.effects)
    intro hr hh hdec
    have hdomTr : extMachineDomainTrace selfStabMachine st tr := by
      cases hreach with
      | init _ hd => exact hd
      | step _ _ _ _ _ _ hd => exact hd
    have hdom : extMachineDomain selfStabMachine st :=
      (v3MachineDomain_selfStab_iff st).mpr ((v3MachineDomainTrace_selfStab_iff st tr).mp hdomTr)
    obtain ⟨steps0, s0', out0, hr0, hh0, _, _, hdec0, hpostDom0, _⟩ := selfStab_step_def st cmd args hdom hargs
    have hcodeNone : (initExtMachineState selfStabMachine candidateWords st cmd args none).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hr hh hr0 hh0
    rw [hsEq, hdec0, Option.some.injEq] at hdec
    subst hdec
    exact (v3MachineDomainTrace_selfStab_iff out0.postState (tr ++ out0.effects)).mpr
      ((v3MachineDomain_selfStab_iff out0.postState).mp hpostDom0)
  · intro st cmd args hdom hargs
    change ∃ steps s' out,
      stepN steps (initExtMachineState selfStabMachine candidateWords st cmd args none) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extMachineStateSize selfStabMachine)) ∧
      (s'.getReg .x12).toNat ≤ MAX_EFFECTS ∧
      decodeExtMachineOut selfStabMachine (extCmdOkTy selfStabMachine cmd) s' = some out ∧
      extMachineDomain selfStabMachine out.postState ∧
      denoteExtMachineValid selfStabMachine st cmd args out none
    exact selfStab_step_def st cmd args hdom hargs

private def maxEmitStmts : List ExtStmt → Nat
  | [] => 0
  | .req _ :: rest => maxEmitStmts rest
  | .ens _ :: rest => maxEmitStmts rest
  | .letBind _ _ :: rest => maxEmitStmts rest
  | .pick _ _ _ _ _ :: rest => maxEmitStmts rest
  | .nextAssign _ _ :: rest => maxEmitStmts rest
  | .emitEff _ _ _ :: rest => 1 + maxEmitStmts rest
  | .declassify _ _ _ :: rest => maxEmitStmts rest
  | .persistBarrier :: rest => maxEmitStmts rest
  | .ifElse _ t e :: rest => max (maxEmitStmts t) (maxEmitStmts e) + maxEmitStmts rest
  | .replyOk _ :: rest => maxEmitStmts rest
  | .replyReject :: rest => maxEmitStmts rest

private theorem maxEmitStmts_append (xs ys : List ExtStmt) :
    maxEmitStmts (xs ++ ys) = maxEmitStmts xs + maxEmitStmts ys := by
  induction xs with
  | nil => simp [maxEmitStmts]
  | cons s rest ih =>
    cases s <;> simp only [List.cons_append, maxEmitStmts, ih, Nat.add_assoc]

private theorem execV3StmtsAux_effects_le (fuel : Nat) :
    ∀ (env : ExtEnv) (em : List ExtEffectEvent) (dec : List ExtVal) (pers : Bool)
      (stmts : List ExtStmt) (res : ExtStmtResult),
      ExecExtStmtsAux fuel env em dec pers stmts res →
      (match res with
       | .ok _ _ em' _ _ => em'.length ≤ em.length + maxEmitStmts stmts
       | .cont _ em' _ _ => em'.length ≤ em.length + maxEmitStmts stmts
       | .reject _ _     => True) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro env em dec pers stmts res h
    cases stmts with
    | nil =>
      subst h; simp [maxEmitStmts]
    | cons s rest =>
      cases s with
      | req cond =>
        simp only [maxEmitStmts]
        rcases h with ⟨_, hr⟩ | ⟨_, rfl⟩
        · exact ih env em dec pers rest res hr
        · trivial
      | ens cond =>
        simp only [maxEmitStmts]
        exact ih env em dec pers rest res h.2
      | letBind nm val =>
        simp only [maxEmitStmts]
        exact ih (env.bind nm (evalExtExpr EXT_EVAL_FUEL env val)) em dec pers rest res h.2
      | pick vn lo hi pred tie =>
        simp only [maxEmitStmts]
        rcases h with ⟨k, _, hr⟩ | ⟨_, _, _, _, _, rfl⟩
        · exact ih (env.bind vn (.u64 (BitVec.ofNat 64 k))) em dec pers rest res hr
        · trivial
      | nextAssign target val =>
        simp only [maxEmitStmts]
        dsimp only [ExecExtStmtsAux] at h
        obtain ⟨_, hr⟩ := h
        cases hu : applyExtLValueUpdate env target (evalExtExpr EXT_EVAL_FUEL env val) with
        | none => rw [hu] at hr; subst hr; trivial
        | some vars' => rw [hu] at hr; exact ih {{ env with vars := vars' }} em dec pers rest res hr
      | emitEff effName tag args =>
        dsimp only [ExecExtStmtsAux] at h
        have hstep := ih _ (em ++ [{{ name := effName, tag := tag, args := args.map (evalExtExpr EXT_EVAL_FUEL env) }}])
          dec pers rest res h.2
        cases res with
        | ok _ _ em' _ _ =>
          simp only [List.length_append, List.length_singleton] at hstep
          simp only [maxEmitStmts]; omega
        | cont _ em' _ _ =>
          simp only [List.length_append, List.length_singleton] at hstep
          simp only [maxEmitStmts]; omega
        | reject _ _ => trivial
      | declassify expr whenCond _ =>
        simp only [maxEmitStmts]
        dsimp only [ExecExtStmtsAux] at h
        cases whenCond with
        | none => exact ih env em (dec ++ [evalExtExpr EXT_EVAL_FUEL env expr]) pers rest res h.2
        | some wc =>
          rcases h with ⟨_, _, hr⟩ | ⟨_, hr⟩
          · exact ih env em (dec ++ [evalExtExpr EXT_EVAL_FUEL env expr]) pers rest res hr
          · exact ih env em dec pers rest res hr
      | persistBarrier =>
        simp only [maxEmitStmts]
        exact ih env em dec true rest res h
      | ifElse cond t e =>
        rcases h with ⟨_, hr⟩ | ⟨_, hr⟩
        · have hstep := ih env em dec pers (t ++ rest) res hr
          rw [maxEmitStmts_append] at hstep
          cases res with
          | ok _ _ em' _ _ => simp only [maxEmitStmts]; omega
          | cont _ em' _ _ => simp only [maxEmitStmts]; omega
          | reject _ _ => trivial
        · have hstep := ih env em dec pers (e ++ rest) res hr
          rw [maxEmitStmts_append] at hstep
          cases res with
          | ok _ _ em' _ _ => simp only [maxEmitStmts]; omega
          | cont _ em' _ _ => simp only [maxEmitStmts]; omega
          | reject _ _ => trivial
      | replyOk val =>
        dsimp only [ExecExtStmtsAux] at h
        rw [h.2]; simp [maxEmitStmts]
      | replyReject =>
        dsimp only [ExecExtStmtsAux] at h
        rw [h]; trivial

private theorem selfStab_budget_ok :
    WithinBudgetExtSpec (.machine selfStabMachine) selfStabDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
  · intro n _ _
    have hceil0 : ceilDiv 0 1 = 0 := rfl
    simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
      BudgetExpr.eval, candidateCostBound, selfStabDeploy, Nat.zero_mul, hceil0, Nat.zero_add]
    omega
  · intro st cmd args out _ _ hval
    unfold denoteExtMachineValid at hval
    cases hlu : lookupExtHandler selfStabMachine.handlers cmd.toNat with
    | none =>
      rw [hlu] at hval
      rw [hval.2.2.2]
      decide
    | some h =>
      rw [hlu] at hval
      obtain ⟨_, res, hexec, hres⟩ := hval
      have hmax : maxEmitStmts h.stmts ≤ 1 := by
        unfold lookupExtHandler at hlu
        simp only [selfStabMachine, List.find?_cons, List.find?_nil] at hlu
        by_cases h0 : (0 == cmd.toNat) = true
        · simp [h0] at hlu; subst hlu; simp only [maxEmitStmts]; decide
        · by_cases h1 : (1 == cmd.toNat) = true
          · simp [h0, h1] at hlu; subst hlu; simp only [maxEmitStmts]; decide
          · by_cases h2 : (2 == cmd.toNat) = true
            · simp [h0, h1, h2] at hlu; subst hlu; simp only [maxEmitStmts]; decide
            · simp [h0, h1, h2] at hlu
      have hle := execV3StmtsAux_effects_le EXT_STMT_FUEL _ [] [] false h.stmts res hexec
      cases res with
      | ok env' repVal em _ pers =>
        dsimp only at hres hle
        rw [hres.2.2.2.2.1]
        have h1 : selfStabDeploy.maxEffects = 1 := rfl
        rw [h1]; simp only [List.length_nil, Nat.zero_add] at hle; omega
      | cont env' em _ pers =>
        dsimp only at hres hle
        rw [hres.2.2.2.2.1]
        have h1 : selfStabDeploy.maxEffects = 1 := rfl
        rw [h1]; simp only [List.length_nil, Nat.zero_add] at hle; omega
      | reject _ _ =>
        dsimp only at hres
        rw [hres.2.2.2]; decide

private theorem reachable_counter (n : Nat) (hn : n ≤ 1000) :
    ReachableFromInitExt selfStabMachine
      [.u64 (BitVec.ofNat 64 n), .u64 (BitVec.ofNat 64 n),
       .u64 (bitParity64 (BitVec.ofNat 64 n)), .bool true] := by
  induction n with
  | zero =>
    apply ReachableFromInitExt.init
    · rfl
    · exact (v3MachineDomain_selfStab_iff _).mpr ⟨0#64, 0#64, 0#64, true, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    have hkReach := ih (by omega)
    let w : Word := BitVec.ofNat 64 k
    have hwn : w.toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hsucc : w + 1#64 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hwn]
      simp only [BitVec.toNat_ofNat]
    have hden := denote_increment_valid w w (bitParity64 w) true (by omega) (fun _ => ⟨rfl, rfl⟩)
    dsimp only at hden
    have hok : (true && decide (w.toNat < 1000)) = true := by simp [hwn]; omega
    simp only [hok, ↓reduceIte, hsucc] at hden
    have hdom' : extMachineDomain selfStabMachine
        [.u64 (BitVec.ofNat 64 (k + 1)), .u64 (BitVec.ofNat 64 (k + 1)),
         .u64 (bitParity64 (BitVec.ofNat 64 (k + 1))), .bool true] :=
      (v3MachineDomain_selfStab_iff _).mpr
        ⟨BitVec.ofNat 64 (k + 1), BitVec.ofNat 64 (k + 1), bitParity64 (BitVec.ofNat 64 (k + 1)),
         true, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun _ => ⟨rfl, rfl⟩⟩
    exact ReachableFromInitExt.step (cmd := 1#64) (args := []) (tape := none) rfl hkReach
      (by unfold extCmdArgsValid lookupExtHandler; simp [selfStabMachine, extDeclsMatchVals])
      hden rfl rfl hdom'

private theorem selfStab_states_typed (c m p : Word) (cl : Bool) :
    extStatesMatchVals selfStabMachine.structs selfStabMachine.enums selfStabMachine.states
      [.u64 c, .u64 m, .u64 p, .bool cl] := by
  refine ⟨rfl, fun i hi _ => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i + 4 => have hi4 : i + 4 < 4 := hi; omega

private theorem selfStab_invariants_total :
    ∀ st, extStatesMatchVals selfStabMachine.structs selfStabMachine.enums selfStabMachine.states st →
      ∀ inv ∈ selfStabMachine.invariants, evalExtPredTotal (extMachineStateEnv selfStabMachine st) inv := by
  intro st ⟨hlen, hty⟩ inv hinv
  match st with
  | [v0, v1, v2, v3] =>
    have ht0 := hty 0 (by decide) (by simp)
    have ht1 := hty 1 (by decide) (by simp)
    have ht2 := hty 2 (by decide) (by simp)
    have ht3 := hty 3 (by decide) (by simp)
    cases v0 with
    | u64 c =>
      cases v1 with
      | u64 m =>
        cases v2 with
        | u64 p =>
          cases v3 with
          | bool cl =>
            simp only [selfStabMachine, List.mem_cons, List.not_mem_nil, or_false] at hinv
            let envS := extMachineStateEnv selfStabMachine [.u64 c, .u64 m, .u64 p, .bool cl]
            rcases hinv with rfl | rfl
            · have hev : evalExtExpr 256 envS (.binOp .le (.var "counter") (.var "MAX_COUNT")) =
                  .bool (decide (c.toNat ≤ (1000#64 : Word).toNat)) :=
                evalV3Expr_le_u64 255 envS (.var "counter") (.var "MAX_COUNT") c 1000#64 rfl rfl
              cases hb : decide (c.toNat ≤ (1000#64 : Word).toNat)
              · exact Or.inr (by change evalExtExpr 256 envS _ = .bool false; rw [hev, hb])
              · exact Or.inl (by change evalExtExpr 256 envS _ = .bool true; rw [hev, hb])
            · have hbp : evalExtExpr 253 envS (.call "bit_parity" [.var "counter"]) = .u64 (bitParity64 c) :=
                eval_bit_parity_u64_rfl c
              have hcmE : evalExtExpr 254 envS (.binOp .eq (.var "counter") (.var "mirror")) = .bool (c == m) :=
                evalV3Expr_eq_u64 253 envS (.var "counter") (.var "mirror") c m rfl rfl
              have hpeE : evalExtExpr 254 envS (.binOp .eq (.var "parity") (.call "bit_parity" [.var "counter"])) =
                  .bool (p == bitParity64 c) :=
                evalV3Expr_eq_u64 253 envS (.var "parity") (.call "bit_parity" [.var "counter"]) p (bitParity64 c) rfl hbp
              have handE := evalV3Expr_and 254 envS _ _ (c == m) (p == bitParity64 c) hcmE hpeE
              have himpE := evalV3Expr_implies 255 envS (.var "clean") _ cl ((c == m) && (p == bitParity64 c)) rfl handE
              cases hb : (!cl || (c == m && p == bitParity64 c))
              · exact Or.inr (by change evalExtExpr 256 envS _ = .bool false; rw [himpE, hb])
              · exact Or.inl (by change evalExtExpr 256 envS _ = .bool true; rw [himpE, hb])
          | _ => cases ht3
        | _ => cases ht2
      | _ => cases ht1
    | _ => cases ht0
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    simp [selfStabMachine] at hlen

private theorem selfStab_non_vacuous :
    NonVacuousExt (.machine selfStabMachine) := by
  have hinitDom : extMachineDomain selfStabMachine [.u64 0#64, .u64 0#64, .u64 0#64, .bool true] :=
    (v3MachineDomain_selfStab_iff _).mpr ⟨0#64, 0#64, 0#64, true, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
  have hinitReach : ReachableFromInitExt selfStabMachine [.u64 0#64, .u64 0#64, .u64 0#64, .bool true] :=
    ReachableFromInitExt.init rfl hinitDom
  refine ⟨by decide, selfStab_invariants_total,
          ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], rfl, hinitDom⟩, ?_⟩
  intro h hh
  simp only [selfStabMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · -- scrub (unguarded)
    refine ⟨?_, fun hg => by simp [extHandlerHasGuards, extStmtsHaveGuards] at hg⟩
    have hden := denote_scrub_valid 0#64 0#64 0#64 true (by decide) (fun _ => ⟨rfl, rfl⟩)
    dsimp only at hden
    have hvn : ((0#64 == 0#64) && (0#64 == bitParity64 0#64)) = true := rfl
    simp only [hvn, Bool.and_self, ↓reduceIte] at hden
    exact ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], [], none, _, rfl, hinitReach,
           ⟨rfl, fun _ hi => by cases hi⟩, hden, rfl, hinitDom⟩
  · -- increment (guarded: accepts at 0, rejects via guard at reachable state 1000, all 5 guards non-dead)
    constructor
    · have hden := denote_increment_valid 0#64 0#64 0#64 true (by decide) (fun _ => ⟨rfl, rfl⟩)
      dsimp only at hden
      have hok : (true && decide ((0#64 : Word).toNat < 1000)) = true := by decide
      simp only [hok, ↓reduceIte] at hden
      have hdom1 : extMachineDomain selfStabMachine [.u64 1#64, .u64 1#64, .u64 1#64, .bool true] :=
        (v3MachineDomain_selfStab_iff _).mpr ⟨1#64, 1#64, 1#64, true, rfl, by decide, fun _ => ⟨rfl, rfl⟩⟩
      exact ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], [], none, _, rfl, hinitReach,
             ⟨rfl, fun _ hi => by cases hi⟩, hden, rfl, hdom1⟩
    · intro _
      refine ⟨?_, ?_⟩
      · have hreach1000 : ReachableFromInitExt selfStabMachine [.u64 1000#64, .u64 1000#64, .u64 0#64, .bool true] :=
          reachable_counter 1000 (Nat.le_refl 1000)
        refine ⟨[.u64 1000#64, .u64 1000#64, .u64 0#64, .bool true], [], none, rfl, hreach1000,
                ⟨rfl, fun _ hi => by cases hi⟩, [], ?_⟩
        unfold ExecExtStmts EXT_STMT_FUEL ExecExtStmtsAux; dsimp only
        left; refine ⟨rfl, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left; refine ⟨rfl, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left
        refine ⟨evalV3Expr_eq_u64 255 _ _ _ 1000#64 1000#64 rfl rfl, ?_⟩
        unfold ExecExtStmtsAux; dsimp only; left
        refine ⟨evalV3Expr_eq_u64 255 _ _ _ 0#64 (bitParity64 1000#64) rfl (eval_bit_parity_u64_rfl 1000#64), ?_⟩
        unfold ExecExtStmtsAux; dsimp only; right; exact ⟨rfl, rfl⟩
      · -- extStmtsGuardsNonDead across all 5 `.req` guards of `increment`
        unfold extStmtsGuardsNonDead; dsimp only [selfStabMachine]
        refine ⟨⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool false], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 0#64 0#64 0#64 false, ⟨rfl, fun _ hi => by cases hi⟩, rfl, rfl⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 1001#64, .u64 1001#64, .u64 0#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 1001#64 1001#64 0#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, rfl⟩, rfl⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 0#64, .u64 1#64, .u64 0#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 0#64 1#64 0#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
                 evalV3Expr_eq_u64 255 _ _ _ 0#64 1#64 rfl rfl⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 0#64, .u64 0#64, .u64 1#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 0#64 0#64 1#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨evalV3Expr_eq_u64 255 _ _ _ 0#64 0#64 rfl rfl, rfl⟩⟩⟩,
                 evalV3Expr_eq_u64 255 _ _ _ 1#64 (bitParity64 0#64) rfl (eval_bit_parity_u64_rfl 0#64)⟩, ?_⟩
        unfold extStmtsGuardsNonDead; dsimp only
        refine ⟨⟨[.u64 1000#64, .u64 1000#64, .u64 0#64, .bool true], [], none, _, [], [], false,
                 rfl, selfStab_states_typed 1000#64 1000#64 0#64 true, ⟨rfl, fun _ hi => by cases hi⟩,
                 Or.inl ⟨rfl, Or.inl ⟨rfl, Or.inl ⟨evalV3Expr_eq_u64 255 _ _ _ 1000#64 1000#64 rfl rfl,
                   Or.inl ⟨evalV3Expr_eq_u64 255 _ _ _ 0#64 (bitParity64 1000#64) rfl (eval_bit_parity_u64_rfl 1000#64), rfl⟩⟩⟩⟩, rfl⟩, ?_⟩
        simp only [extStmtsGuardsNonDead]
  · -- reset (unguarded)
    refine ⟨?_, fun hg => by simp [extHandlerHasGuards, extStmtsHaveGuards] at hg⟩
    exact ⟨[.u64 0#64, .u64 0#64, .u64 0#64, .bool true], [], none, _, rfl, hinitReach,
           ⟨rfl, fun _ hi => by cases hi⟩, denote_reset_valid 0#64 0#64 0#64 true, rfl, hinitDom⟩

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) candidateWords candidateCostBound :=
  selfStab_total_correct

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ({spec_term}) ({deploy_term}) candidateCostBound :=
  selfStab_budget_ok

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ({spec_term}) :=
  selfStab_non_vacuous
"""


def verify_self_stab_qemu(words: Sequence[int]) -> str:
    def parity(v: int) -> int:
        return bin(v & MASK64).count("1") & 1

    # 1. Clean scrub -> unchanged, 0 effects
    st, rep, neff, post, _ = run_machine_qemu(words, [42, 42, parity(42), 1], cmd=0, out_words=4, max_effects=1)
    assert (st, rep, neff, post) == (0, 42, 0, [42, 42, parity(42), 1])

    # 2. Corrupted states -> 2-step scrub recovery with fault_detected (tag=0) then fault_repaired (tag=1)
    corrupted = [
        [999999, 42, 7, 99],
        [500, 123, 0, 1],
        [7, 7, 0, 1],
        [0xFFFF_FFFF_FFFF_FFFF, 0, 1, 0],
    ]
    for c0 in corrupted:
        s1, r1, e1, p1, effs1 = run_machine_qemu(words, c0, cmd=0, out_words=4, max_effects=1)
        clamped = min(c0[0], 1000)
        assert s1 == 0 and r1 == clamped and e1 == 1
        assert p1 == [clamped, clamped, parity(clamped), 0]
        assert effs1 == [(0, c0[0], c0[1], 0)]
        s2, r2, e2, p2, effs2 = run_machine_qemu(words, p1, cmd=0, out_words=4, max_effects=1)
        assert s2 == 0 and r2 == clamped and e2 == 1
        assert p2 == [clamped, clamped, parity(clamped), 1]
        assert effs2 == [(1, clamped, 0, 0)]

    # 3. Corrupted clean >= 2 with valid fields -> 1-step promote with fault_repaired
    s3, r3, e3, p3, effs3 = run_machine_qemu(words, [7, 7, 1, 77], cmd=0, out_words=4, max_effects=1)
    assert (s3, r3, e3, p3, effs3) == (0, 7, 1, [7, 7, 1, 1], [(1, 7, 0, 0)])

    # 4. increment accept & reject (clean=0, counter=1000)
    assert run_machine_qemu(words, [0, 0, 0, 1], cmd=1, out_words=4, max_effects=1)[:4] == (0, 1, 0, [1, 1, 1, 1])
    assert run_machine_qemu(words, [1000, 1000, 0, 1], cmd=1, out_words=4, max_effects=1)[:4] == (1, 0, 0, [1000, 1000, 0, 1])
    assert run_machine_qemu(words, [5, 5, 0, 0], cmd=1, out_words=4, max_effects=1)[:4] == (1, 0, 0, [5, 5, 0, 0])

    # 5. reset & unknown cmd reject
    assert run_machine_qemu(words, [999, 123, 7, 0], cmd=2, out_words=4, max_effects=1)[:4] == (0, 0, 0, [0, 0, 0, 1])
    assert run_machine_qemu(words, [5, 5, 0, 1], cmd=99, out_words=4, max_effects=1)[:4] == (1, 0, 0, [5, 5, 0, 1])
    return "11 live QEMU checks (4 two-step recoveries + fault_detected/fault_repaired effects + inc/reset/reject)"


# ---------------------------------------------------------------------------
# Target 2: `rle_codec` (`specs/algorithms/rle_codec.wrela`)
# ---------------------------------------------------------------------------


def build_rle_codec_words() -> List[int]:
    """70-word unified bidirectional RV64IM binary for `cas_seed/e2e_proofs/domains/rle_codec_exact.wrela`.

    ABI (`initExtRelateState` / `decodeExtRelateOut`):
      - cmd = 0 (x12 == 0): encode `raw : Bytes[0..511]` -> `encoded : Array<RleRun>[0..511]`
                            with maximal run merging up to 255-byte run cap (indices 0..33).
      - cmd = 1 (x12 != 0): decode `encoded : Array<RleRun>[0..511]` -> `raw : Bytes[0..511]`
                            Two-pass: Pass 1 (indices 40..54) strictly validates
                            `canonical_runs(encoded) && expanded_len(encoded) <= 511` (rejecting
                            any non-canonical or overflowing run list with status=1 at PC 68..69),
                            then Pass 2 (indices 55..67) expands raw bytes at `OUT_BASE + 8` and
                            length at `OUT_BASE` with status=0.
    """
    words: List[int] = []
    labels: Dict[str, int] = {}
    fixups: List[Tuple[int, str, int, int, str]] = []

    def lbl(name: str) -> None: labels[name] = len(words)
    def emit(w: int) -> None: words.append(w)
    def br(kind: str, r1: int, r2: int, target: str) -> None:
        fixups.append((len(words), kind, r1, r2, target))
        words.append(0)
    def jal(rd: int, target: str) -> None:
        fixups.append((len(words), "JAL", rd, 0, target))
        words.append(0)

    # 0: dispatch encode vs decode
    br("BNE", 12, 0, "decode_entry")  # 0

    # Encode (cmd == 0): 1..33
    emit(LD(5, 10, 0))                # 1:  n = len(raw)
    br("BNE", 5, 0, "enc_nonempty")   # 2:  if n != 0 goto enc_nonempty
    emit(SD(16, 0, 0))                # 3:  OUT[0] = 0 runs
    emit(ADDI(10, 0, 0))              # 4:  status = 0
    emit(JALR(0, 1, 0))               # 5:  return

    lbl("enc_nonempty")               # 6
    emit(ADDI(7, 10, 8))              # 6:  ptr = IN_BASE + 8
    emit(ADD(11, 7, 5))               # 7:  end = IN_BASE + 8 + n
    emit(LBU(6, 7, 0))                # 8:  curVal = raw[0]
    emit(ADDI(28, 0, 1))              # 9:  curCnt = 1
    emit(ADDI(7, 7, 1))               # 10: ptr = IN_BASE + 9
    emit(ADDI(29, 16, 8))             # 11: outPtr = OUT_BASE + 8
    emit(ADDI(30, 0, 0))              # 12: nRuns = 0
    emit(ADDI(31, 0, 255))            # 13: maxRun = 255
    br("BGEU", 7, 11, "enc_flush")    # 14: if ptr >= end goto enc_flush

    lbl("enc_loop")                   # 15
    emit(LBU(13, 7, 0))               # 15: b = raw[idx]
    br("BNE", 13, 6, "enc_emit")      # 16: if b != curVal goto enc_emit
    br("BEQ", 28, 31, "enc_emit")     # 17: if curCnt == 255 goto enc_emit
    emit(ADDI(28, 28, 1))             # 18: curCnt += 1
    jal(0, "enc_next")                # 19: goto enc_next

    lbl("enc_emit")                   # 20
    emit(SD(29, 28, 0))               # 20: out[outPtr] = curCnt
    emit(SD(29, 6, 8))                # 21: out[outPtr + 8] = curVal
    emit(ADDI(29, 29, 16))            # 22: outPtr += 16
    emit(ADDI(30, 30, 1))             # 23: nRuns += 1
    emit(ADDI(6, 13, 0))              # 24: curVal = b
    emit(ADDI(28, 0, 1))              # 25: curCnt = 1

    lbl("enc_next")                   # 26
    emit(ADDI(7, 7, 1))               # 26: ptr += 1
    br("BLTU", 7, 11, "enc_loop")     # 27: if ptr < end goto enc_loop

    lbl("enc_flush")                  # 28
    emit(SD(29, 28, 0))               # 28: out[outPtr] = curCnt
    emit(SD(29, 6, 8))                # 29: out[outPtr + 8] = curVal
    emit(ADDI(30, 30, 1))             # 30: nRuns += 1
    emit(SD(16, 30, 0))               # 31: OUT[0] = nRuns
    emit(ADDI(10, 0, 0))              # 32: status = 0
    emit(JALR(0, 1, 0))               # 33: return

    # Decode (cmd != 0): 34..69
    lbl("decode_entry")               # 34
    emit(LD(5, 10, 0))                # 34: m = len(encoded)
    emit(SLLI(11, 5, 4))              # 35: 16 * m
    emit(ADDI(7, 10, 8))              # 36: ptr = IN_BASE + 8
    emit(ADD(11, 7, 11))              # 37: end = IN_BASE + 8 + 16 * m
    emit(ADDI(30, 0, 0))              # 38: totalOut = 0
    br("BGEU", 7, 11, "dec_done")     # 39: if m == 0 goto dec_done (65, delta=+104)

    # Pass 1: validate canonical_runs(encoded) && expanded_len(encoded) <= 511
    emit(ADDI(12, 0, 256))            # 40: prevVal = 256 (sentinel != any u8)
    emit(ADDI(13, 0, 0))              # 41: prevCnt = 0
    emit(ADDI(14, 0, 255))            # 42: maxRun = 255
    emit(ADDI(15, 0, 511))            # 43: maxBytes = 511

    lbl("dec_val_loop")               # 44
    emit(LD(28, 7, 0))                # 44: cnt = run.run_len
    emit(LD(6, 7, 8))                 # 45: val = run.value
    br("BEQ", 28, 0, "dec_reject")    # 46: if cnt == 0 goto dec_reject (68, delta=+88)
    emit(ADD(30, 30, 28))             # 47: totalOut += cnt
    br("BLTU", 15, 30, "dec_reject")  # 48: if 511 < totalOut goto dec_reject (68, delta=+80)
    br("BNE", 6, 12, "dec_val_ok")    # 49: if val != prevVal goto dec_val_ok (51, delta=+8)
    br("BNE", 13, 14, "dec_reject")   # 50: if prevCnt != 255 goto dec_reject (68, delta=+72)

    lbl("dec_val_ok")                 # 51
    emit(ADDI(13, 28, 0))             # 51: prevCnt = cnt
    emit(ADDI(12, 6, 0))              # 52: prevVal = val
    emit(ADDI(7, 7, 16))              # 53: ptr += 16
    br("BLTU", 7, 11, "dec_val_loop") # 54: if ptr < end goto dec_val_loop (44, delta=-40)

    # Pass 2: expand validated canonical runs (every cnt >= 1, totalOut <= 511)
    emit(ADDI(7, 10, 8))              # 55: ptr = IN_BASE + 8
    emit(ADDI(29, 16, 8))             # 56: outPtr = OUT_BASE + 8

    lbl("dec_outer")                  # 57
    emit(LD(28, 7, 0))                # 57: cnt = run.run_len (>= 1)
    emit(LD(6, 7, 8))                 # 58: val = run.value
    emit(ADDI(7, 7, 16))              # 59: ptr += 16

    lbl("dec_inner")                  # 60
    emit(SB(29, 6, 0))                # 60: out[outPtr] = val
    emit(ADDI(29, 29, 1))             # 61: outPtr += 1
    emit(ADDI(28, 28, -1))            # 62: cnt -= 1
    br("BNE", 28, 0, "dec_inner")     # 63: if cnt != 0 goto dec_inner (60, delta=-12)
    br("BLTU", 7, 11, "dec_outer")    # 64: if ptr < end goto dec_outer (57, delta=-28)

    lbl("dec_done")                   # 65
    emit(SD(16, 30, 0))               # 65: OUT[0] = totalOut
    emit(ADDI(10, 0, 0))              # 66: status = 0
    emit(JALR(0, 1, 0))               # 67: return

    lbl("dec_reject")                 # 68
    emit(ADDI(10, 0, 1))              # 68: status = 1 (reject invalid/non-canonical runs)
    emit(JALR(0, 1, 0))               # 69: return

    for idx, kind, r1, r2, target in fixups:
        delta = (labels[target] - idx) * 4
        if kind == "BEQ": words[idx] = BEQ(r1, r2, delta)
        elif kind == "BNE": words[idx] = BNE(r1, r2, delta)
        elif kind == "BLTU": words[idx] = BLTU(r1, r2, delta)
        elif kind == "BGEU": words[idx] = BGEU(r1, r2, delta)
        elif kind == "JAL": words[idx] = JAL(r1, delta)
        else: raise AssertionError(kind)
    return words


RLE_CODEC_COST = LinearCost(alu_n=7, alu_c=11, mem_n=5, mem_c=2, br_n=7, br_c=4, md_n=0, md_c=0)


def generate_rle_codec_solution(spec_term: str, deploy_term: str, words: Sequence[int]) -> str:
    prefix = "WrelaCore.Constitution.ExtendedSpec.ExtSpec.relate "
    assert spec_term.startswith(prefix), "unexpected spec_term prefix for rle_codec"
    relate_term = spec_term[len(prefix):]
    words_lit = fmt_words_lean(words)
    cost_lit = RLE_CODEC_COST.to_lean_literal()

    return f"""import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.RelationsAndOwnership

def candidateWords : List (BitVec 32) := {words_lit}

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lit}

theorem candidate_words_exact :
    candidateWords = {words_lit} := rfl

theorem candidate_cost_exact :
    candidateCostBound = {cost_lit} := rfl

private def rleRelateSpec : ExtRelateSpec := {relate_term}

private def rleDeploy : DeployBudgetExtSpec := {deploy_term}

private theorem if_t {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem decodeExt_ne_seed (w : InstWord) (rd : Reg)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    decodeExt w ≠ some (.seed rd) := by
  unfold decodeExt
  have h7 : (w.extractLsb' 0 7).toNat = w.toNat % 128 := by simp [BitVec.extractLsb'_toNat]
  dsimp only; rw [h7]
  intro h
  simp only [h57, h07, h27, h2f, h0f, h73, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
      · cases h
    · cases h

private theorem isSeedWord_of_base_op (w : InstWord)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    isSeedWord w = false := by
  unfold isSeedWord
  cases decode w with
  | some _ => rfl
  | none =>
    cases hx : decodeExt w with
    | none => rfl
    | some e =>
      cases e with
      | seed rd => exact absurd hx (decodeExt_ne_seed w rd h57 h07 h27 h2f h0f h73)
      | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  have hall : candidateWords.all (fun w =>
      !(w.toNat % 128 == 0x57) && !(w.toNat % 128 == 0x07) && !(w.toNat % 128 == 0x27) &&
      !(w.toNat % 128 == 0x2f) && !(w.toNat % 128 == 0x0f) && !(w.toNat % 128 == 0x73)) = true := by decide
  intro w hw
  have h1 := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact isSeedWord_of_base_op w h1.1.1.1.1.1 h1.1.1.1.1.2 h1.1.1.1.2 h1.1.1.2 h1.1.2 h1.2

/-! ## 1. Pure Capped-255 RLE Algebra & Uniqueness -/

private def rleRunVal (r : Nat × UInt8) : ExtVal :=
  .structVal "RleRun" [("run_len", .u8 r.1), ("value", .u8 r.2.toNat)]

private def runsToV3Val (runs : List (Nat × UInt8)) : ExtVal :=
  .arr (runs.map rleRunVal)

private def expandedLen : List (Nat × UInt8) → Nat
  | [] => 0
  | (n, _) :: rest => n + expandedLen rest

private def expandRuns : List (Nat × UInt8) → List UInt8
  | [] => []
  | (n, b) :: rest => List.replicate n b ++ expandRuns rest

private def canonicalRuns255 : List (Nat × UInt8) → Prop
  | [] => True
  | [(n, _)] => 1 ≤ n ∧ n ≤ 255
  | (n1, b1) :: (n2, b2) :: rest =>
    (1 ≤ n1 ∧ n1 ≤ 255) ∧ (b1 ≠ b2 ∨ n1 = 255) ∧ canonicalRuns255 ((n2, b2) :: rest)

private def canonicalRuns255Bool : List (Nat × UInt8) → Bool
  | [] => true
  | [(n, _)] => decide (1 ≤ n ∧ n ≤ 255)
  | (n1, b1) :: (n2, b2) :: rest =>
    decide (1 ≤ n1 ∧ n1 ≤ 255) && decide (b1 ≠ b2 ∨ n1 = 255) &&
      canonicalRuns255Bool ((n2, b2) :: rest)

private theorem canonicalRuns255Bool_iff (runs : List (Nat × UInt8)) :
    canonicalRuns255Bool runs = true ↔ canonicalRuns255 runs := by
  match runs with
  | [] => simp [canonicalRuns255Bool, canonicalRuns255]
  | [(_, _)] => simp [canonicalRuns255Bool, canonicalRuns255]
  | (n1, b1) :: (n2, b2) :: rest =>
    simp only [canonicalRuns255Bool, canonicalRuns255, Bool.and_eq_true, decide_eq_true_eq]
    rw [canonicalRuns255Bool_iff ((n2, b2) :: rest)]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

private def rleEncode255Loop (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) :
    List UInt8 → List (Nat × UInt8)
  | [] => acc ++ [(curCnt, curVal)]
  | b :: rest =>
    if b == curVal && curCnt < 255 then
      rleEncode255Loop curVal (curCnt + 1) acc rest
    else
      rleEncode255Loop b 1 (acc ++ [(curCnt, curVal)]) rest

private def rleEncode255 : List UInt8 → List (Nat × UInt8)
  | [] => []
  | b :: rest => rleEncode255Loop b 1 [] rest

private theorem expandRuns_length (runs : List (Nat × UInt8)) :
    (expandRuns runs).length = expandedLen runs := by
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    simp [expandRuns, expandedLen, ih]

private theorem expandedLen_append (xs ys : List (Nat × UInt8)) :
    expandedLen (xs ++ ys) = expandedLen xs + expandedLen ys := by
  induction xs with
  | nil => simp [expandedLen]
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    simp [expandedLen, ih, Nat.add_assoc]

private theorem expandedLen_le_of_lt256 (runs : List (Nat × UInt8))
    (h : ∀ r ∈ runs, r.1 < 256) :
    expandedLen runs ≤ 255 * runs.length := by
  induction runs with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    have hn : n < 256 := h (n, b) (by simp)
    have htl : expandedLen tl ≤ 255 * tl.length := ih (fun r hr => h r (by simp [hr]))
    simp only [expandedLen, List.length_cons]
    omega

private theorem canonicalRuns255_length_le_expandedLen (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    runs.length ≤ expandedLen runs := by
  match runs with
  | [] => exact Nat.le_refl 0
  | [(n, b)] =>
    simp only [canonicalRuns255] at hc
    simp only [List.length_singleton, expandedLen]
    omega
  | (n1, b1) :: (n2, b2) :: rest =>
    simp only [canonicalRuns255] at hc
    have ih := canonicalRuns255_length_le_expandedLen ((n2, b2) :: rest) hc.2.2
    simp only [List.length_cons, expandedLen] at ih ⊢
    omega

private theorem canonicalRuns255_all_bounds (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    ∀ i (hi : i < runs.length), 1 ≤ (runs[i]'hi).1 ∧ (runs[i]'hi).1 ≤ 255 := by
  match runs with
  | [] => intro i hi; cases hi
  | [(n, b)] =>
    intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact hc
  | (n1, b1) :: (n2, b2) :: rest =>
    intro i hi
    simp only [canonicalRuns255] at hc
    cases i with
    | zero => exact hc.1
    | succ j => exact canonicalRuns255_all_bounds ((n2, b2) :: rest) hc.2.2 j (by simp at hi ⊢; omega)

private theorem canonicalRuns255_adj (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    ∀ i (hi : i + 1 < runs.length),
      (runs[i]'(by omega)).2 ≠ (runs[i + 1]'hi).2 ∨ (runs[i]'(by omega)).1 = 255 := by
  match runs with
  | [] => intro i hi; simp at hi
  | [(_, _)] => intro i hi; simp at hi
  | (n1, b1) :: (n2, b2) :: rest =>
    intro i hi
    simp only [canonicalRuns255] at hc
    cases i with
    | zero => exact hc.2.1
    | succ j => exact canonicalRuns255_adj ((n2, b2) :: rest) hc.2.2 j (by simp at hi ⊢; omega)

private theorem canonicalRuns255_of_index (runs : List (Nat × UInt8))
    (hb : ∀ i (hi : i < runs.length), 1 ≤ (runs[i]'hi).1 ∧ (runs[i]'hi).1 ≤ 255)
    (ha : ∀ i (hi : i + 1 < runs.length),
      (runs[i]'(by omega)).2 ≠ (runs[i + 1]'hi).2 ∨ (runs[i]'(by omega)).1 = 255) :
    canonicalRuns255 runs := by
  match runs with
  | [] => trivial
  | [(n, b)] => exact hb 0 (by simp)
  | (n1, b1) :: (n2, b2) :: rest =>
    refine ⟨hb 0 (by simp), ha 0 (by simp), ?_⟩
    apply canonicalRuns255_of_index ((n2, b2) :: rest)
    · intro i hi; exact hb (i + 1) (by simp at hi ⊢; omega)
    · intro i hi; exact ha (i + 1) (by simp at hi ⊢; omega)

private theorem rleEncode255Loop_replicate (curVal : UInt8) (curCnt m : Nat)
    (acc : List (Nat × UInt8)) (xs : List UInt8)
    (hle : curCnt + m ≤ 255) :
    rleEncode255Loop curVal curCnt acc (List.replicate m curVal ++ xs) =
      rleEncode255Loop curVal (curCnt + m) acc xs := by
  induction m generalizing curCnt with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change (if (curVal == curVal && decide (curCnt < 255)) = true then
      rleEncode255Loop curVal (curCnt + 1) acc (List.replicate k curVal ++ xs)
    else
      rleEncode255Loop curVal 1 (acc ++ [(curCnt, curVal)]) (List.replicate k curVal ++ xs)) = _
    have hlt : curCnt < 255 := by omega
    simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
    rw [ih (curCnt + 1) (by omega)]
    have heq : curCnt + 1 + k = curCnt + (k + 1) := by omega
    rw [heq]

private theorem rleEncode255Loop_expandRuns (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    ∀ (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)),
      1 ≤ curCnt → curCnt ≤ 255 →
      (∀ n0 b0 rest, runs = (n0, b0) :: rest → curVal ≠ b0 ∨ curCnt = 255) →
      rleEncode255Loop curVal curCnt acc (expandRuns runs) =
        acc ++ [(curCnt, curVal)] ++ runs := by
  match runs with
  | [] =>
    intro curVal curCnt acc _ _ _
    simp [expandRuns, rleEncode255Loop]
  | (n1, b1) :: rest =>
    intro curVal curCnt acc h1 h255 hsep
    have hn1 : 1 ≤ n1 ∧ n1 ≤ 255 := canonicalRuns255_all_bounds ((n1, b1) :: rest) hc 0 (by simp)
    have hne : curVal ≠ b1 ∨ curCnt = 255 := hsep n1 b1 rest rfl
    have hcond : (b1 == curVal && decide (curCnt < 255)) = false := by
      rcases hne with hvb | h255'
      · have hbq : (b1 == curVal) = false := beq_false_of_ne (fun h => hvb h.symm)
        simp [hbq]
      · simp [h255']
    have hexp : expandRuns ((n1, b1) :: rest) =
        b1 :: (List.replicate (n1 - 1) b1 ++ expandRuns rest) := by
      change List.replicate n1 b1 ++ expandRuns rest = _
      have hrep : List.replicate n1 b1 = b1 :: List.replicate (n1 - 1) b1 := by
        cases n1 with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [hrep, List.cons_append]
    rw [hexp]
    change (if (b1 == curVal && decide (curCnt < 255)) = true then
      rleEncode255Loop curVal (curCnt + 1) acc (List.replicate (n1 - 1) b1 ++ expandRuns rest)
    else
      rleEncode255Loop b1 1 (acc ++ [(curCnt, curVal)]) (List.replicate (n1 - 1) b1 ++ expandRuns rest)) = _
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [rleEncode255Loop_replicate b1 1 (n1 - 1) (acc ++ [(curCnt, curVal)]) (expandRuns rest) (by omega)]
    have h1n : 1 + (n1 - 1) = n1 := by omega
    rw [h1n]
    have hcrest : canonicalRuns255 rest := by
      cases rest with
      | nil => trivial
      | cons hd tl => exact hc.2.2
    have hsepRest : ∀ n0 b0 rest', rest = (n0, b0) :: rest' → b1 ≠ b0 ∨ n1 = 255 := by
      intro n0 b0 rest' hrest
      subst hrest
      exact hc.2.1
    rw [rleEncode255Loop_expandRuns rest hcrest b1 n1 (acc ++ [(curCnt, curVal)]) hn1.1 hn1.2 hsepRest]
    simp [List.append_assoc]

private theorem rleEncode255_expandRuns (runs : List (Nat × UInt8))
    (hc : canonicalRuns255 runs) :
    rleEncode255 (expandRuns runs) = runs := by
  match runs with
  | [] => rfl
  | (n1, b1) :: rest =>
    have hn1 : 1 ≤ n1 ∧ n1 ≤ 255 := canonicalRuns255_all_bounds ((n1, b1) :: rest) hc 0 (by simp)
    have hexp : expandRuns ((n1, b1) :: rest) =
        b1 :: (List.replicate (n1 - 1) b1 ++ expandRuns rest) := by
      change List.replicate n1 b1 ++ expandRuns rest = _
      have hrep : List.replicate n1 b1 = b1 :: List.replicate (n1 - 1) b1 := by
        cases n1 with
        | zero => omega
        | succ k => simp [List.replicate_succ]
      rw [hrep, List.cons_append]
    rw [hexp]
    change rleEncode255Loop b1 1 [] (List.replicate (n1 - 1) b1 ++ expandRuns rest) = _
    rw [rleEncode255Loop_replicate b1 1 (n1 - 1) [] (expandRuns rest) (by omega)]
    have h1n : 1 + (n1 - 1) = n1 := by omega
    rw [h1n]
    have hcrest : canonicalRuns255 rest := by
      cases rest with
      | nil => trivial
      | cons hd tl => exact hc.2.2
    have hsepRest : ∀ n0 b0 rest', rest = (n0, b0) :: rest' → b1 ≠ b0 ∨ n1 = 255 := by
      intro n0 b0 rest' hrest
      subst hrest
      exact hc.2.1
    rw [rleEncode255Loop_expandRuns rest hcrest b1 n1 [] hn1.1 hn1.2 hsepRest]
    simp

private theorem expandRuns_getElem? (runs : List (Nat × UInt8)) :
    ∀ i (hi : i < runs.length) k (_hk : k < (runs[i]'hi).1),
      (expandRuns runs)[expandedLen (runs.take i) + k]? = some (runs[i]'hi).2 := by
  induction runs with
  | nil => intro i hi; cases hi
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    intro i hi k hk
    cases i with
    | zero =>
      simp only [List.take_zero, expandedLen, Nat.zero_add, List.getElem_cons_zero] at hk ⊢
      unfold expandRuns
      rw [List.getElem?_append_left (by simp [hk]), List.getElem?_replicate]
      simp [hk]
    | succ j =>
      simp only [List.take_succ_cons, expandedLen, List.getElem_cons_succ] at hk ⊢
      unfold expandRuns
      have hlen : (List.replicate n b).length = n := List.length_replicate
      rw [Nat.add_assoc, List.getElem?_append_right (by omega), hlen]
      have hsub : n + (expandedLen (tl.take j) + k) - n = expandedLen (tl.take j) + k := by omega
      rw [hsub]
      exact ih j (by simp at hi; omega) k hk

private theorem expandRuns_eq_of_spans (runs : List (Nat × UInt8)) :
    ∀ (bs : List UInt8),
      bs.length = expandedLen runs →
      (∀ i (hi : i < runs.length) k (_hk : k < (runs[i]'hi).1),
        bs[expandedLen (runs.take i) + k]? = some (runs[i]'hi).2) →
      expandRuns runs = bs := by
  induction runs with
  | nil =>
    intro bs hlen _
    exact (List.eq_nil_of_length_eq_zero hlen).symm
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    intro bs hlen hspan
    simp only [expandedLen] at hlen
    have hsplit : bs = bs.take n ++ bs.drop n := (List.take_append_drop n bs).symm
    have htake : List.replicate n b = bs.take n := by
      apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        have hkn : k < n := by simp at hk1; exact hk1
        have hsp := hspan 0 (by simp) k hkn
        simp only [List.take_zero, expandedLen, Nat.zero_add, List.getElem_cons_zero] at hsp
        have hget : (bs.take n)[k]? = some b := by
          rw [List.getElem?_take_of_lt hkn]; exact hsp
        rw [List.getElem?_eq_getElem hk2, Option.some.injEq] at hget
        simp [hget]
    have hdrop : expandRuns tl = bs.drop n := by
      apply ih (bs.drop n)
      · simp [hlen]
      · intro j hj k hk
        have hsp := hspan (j + 1) (by simp; omega) k hk
        simp only [List.take_succ_cons, expandedLen, List.getElem_cons_succ] at hsp
        rw [List.getElem?_drop, ← Nat.add_assoc]
        exact hsp
    unfold expandRuns
    rw [htake, hdrop, ← hsplit]

private theorem expandRuns_append (xs ys : List (Nat × UInt8)) :
    expandRuns (xs ++ ys) = expandRuns xs ++ expandRuns ys := by
  induction xs with
  | nil => simp [expandRuns]
  | cons hd tl ih => rcases hd with ⟨n, b⟩; simp [expandRuns, ih, List.append_assoc]

private theorem canonicalRuns255_append_inc (acc : List (Nat × UInt8)) (c : Nat) (v : UInt8)
    (hc : canonicalRuns255 (acc ++ [(c, v)])) (hlt : c < 255) :
    canonicalRuns255 (acc ++ [(c + 1, v)]) := by
  apply canonicalRuns255_of_index
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hltA : i < acc.length
    · have hb := canonicalRuns255_all_bounds (acc ++ [(c, v)]) hc i (by simp; omega)
      simpa [List.getElem_append_left hltA] using hb
    · have hieq : i = acc.length := by omega
      subst hieq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    have ha := canonicalRuns255_adj (acc ++ [(c, v)]) hc i (by simp; omega)
    by_cases hltA : i + 1 < acc.length
    · simpa [List.getElem_append_left (by omega : i < acc.length), List.getElem_append_left hltA] using ha
    · have hieq : i + 1 = acc.length := by omega
      have hiA : i < acc.length := by omega
      simp only [List.getElem_append_left hiA, List.getElem_append_right (by omega : acc.length ≤ i + 1)] at ha ⊢
      have hsub : i + 1 - acc.length = 0 := by omega
      simpa [hsub] using ha

private theorem canonicalRuns255_append_new (xs : List (Nat × UInt8)) (c : Nat) (v b : UInt8)
    (hc : canonicalRuns255 (xs ++ [(c, v)])) (hsep : b ≠ v ∨ c = 255) :
    canonicalRuns255 ((xs ++ [(c, v)]) ++ [(1, b)]) := by
  apply canonicalRuns255_of_index
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < (xs ++ [(c, v)]).length
    · have hb := canonicalRuns255_all_bounds (xs ++ [(c, v)]) hc i hlt
      rw [List.getElem_append_left hlt]; exact hb
    · have hieq : i = (xs ++ [(c, v)]).length := by simp at hlt ⊢; omega
      subst hieq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < (xs ++ [(c, v)]).length
    · have ha := canonicalRuns255_adj (xs ++ [(c, v)]) hc i hlt
      rw [List.getElem_append_left (by omega : i < (xs ++ [(c, v)]).length), List.getElem_append_left hlt]; exact ha
    · have hieq : i = xs.length := by simp at hlt ⊢; omega
      subst hieq
      have h1 : ((xs ++ [(c, v)]) ++ [(1, b)])[xs.length]'(by simp) = (c, v) := by
        rw [List.getElem_append_left (by simp)]; simp
      have h2 : ((xs ++ [(c, v)]) ++ [(1, b)])[xs.length + 1]'(by simp) = (1, b) := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [h1, h2]
      rcases hsep with hne | h255
      · exact Or.inl hne.symm
      · exact Or.inr h255

private theorem rleEncode255Loop_canonical_and_expand (rem : List UInt8) :
    ∀ (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)),
      1 ≤ curCnt → curCnt ≤ 255 →
      canonicalRuns255 (acc ++ [(curCnt, curVal)]) →
      canonicalRuns255 (rleEncode255Loop curVal curCnt acc rem) ∧
      expandRuns (rleEncode255Loop curVal curCnt acc rem) =
        expandRuns (acc ++ [(curCnt, curVal)]) ++ rem := by
  induction rem with
  | nil =>
    intro curVal curCnt acc _ _ hc
    exact ⟨hc, by simp [rleEncode255Loop]⟩
  | cons b rest ih =>
    intro curVal curCnt acc hc1 hc255 hc
    unfold rleEncode255Loop
    by_cases hcond : (b == curVal && decide (curCnt < 255)) = true
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      obtain ⟨rfl, hlt⟩ := hcond
      have hc' := canonicalRuns255_append_inc acc curCnt b hc hlt
      obtain ⟨hcan, hexp⟩ := ih b (curCnt + 1) acc (by omega) (by omega) hc'
      refine ⟨hcan, ?_⟩
      rw [hexp, expandRuns_append, expandRuns_append]
      simp only [expandRuns, List.append_nil, List.replicate_succ', List.append_assoc, List.singleton_append]
    · have hcondF : (b == curVal && decide (curCnt < 255)) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      have hsep : b ≠ curVal ∨ curCnt = 255 := by
        by_cases hbc : b = curVal
        · subst hbc
          simp only [beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not] at hcondF
          exact Or.inr (by omega)
        · exact Or.inl hbc
      have hc' := canonicalRuns255_append_new acc curCnt curVal b hc hsep
      obtain ⟨hcan, hexp⟩ := ih b 1 (acc ++ [(curCnt, curVal)]) (by decide) (by decide) hc'
      refine ⟨hcan, ?_⟩
      rw [hexp, expandRuns_append]
      simp only [expandRuns, List.replicate_one, List.append_nil, List.append_assoc, List.singleton_append]

private theorem rleEncode255_canonical_and_expand (bs : List UInt8) :
    canonicalRuns255 (rleEncode255 bs) ∧
    expandRuns (rleEncode255 bs) = bs ∧
    (rleEncode255 bs).length ≤ bs.length := by
  cases bs with
  | nil => exact ⟨trivial, rfl, Nat.le_refl 0⟩
  | cons b rest =>
    obtain ⟨hcan, hexp⟩ := rleEncode255Loop_canonical_and_expand rest b 1 [] (by decide) (by decide) (by simp [canonicalRuns255])
    have hexp' : expandRuns (rleEncode255 (b :: rest)) = b :: rest := by
      simpa [rleEncode255, expandRuns] using hexp
    have hlen : (rleEncode255 (b :: rest)).length ≤ (b :: rest).length := by
      have h1 : (rleEncode255 (b :: rest)).length ≤ (expandRuns (rleEncode255 (b :: rest))).length := by
        rw [expandRuns_length]; exact canonicalRuns255_length_le_expandedLen _ hcan
      rw [hexp'] at h1; exact h1
    exact ⟨hcan, hexp', hlen⟩

private def validTail (prevVal prevCnt totalOut : Nat) : List (Nat × UInt8) → Bool
  | [] => true
  | (cnt, val) :: rest =>
    decide (1 ≤ cnt) &&
    decide (totalOut + cnt ≤ 511) &&
    decide (val.toNat ≠ prevVal ∨ prevCnt = 255) &&
    validTail val.toNat cnt (totalOut + cnt) rest

private theorem validTail_iff (runs : List (Nat × UInt8)) (hrb : ∀ r ∈ runs, r.1 < 256) :
    ∀ (prevVal prevCnt totalOut : Nat), totalOut ≤ 511 →
      (validTail prevVal prevCnt totalOut runs = true ↔
        canonicalRuns255 runs ∧ totalOut + expandedLen runs ≤ 511 ∧
        ∀ n0 b0 rest, runs = (n0, b0) :: rest → b0.toNat ≠ prevVal ∨ prevCnt = 255) := by
  induction runs with
  | nil =>
    intro prevVal prevCnt totalOut htot
    simp [validTail, canonicalRuns255, expandedLen, htot]
  | cons hd tl ih =>
    rcases hd with ⟨cnt, val⟩
    intro prevVal prevCnt totalOut _
    have hcnt256 : cnt < 256 := hrb (cnt, val) (by simp)
    have htlRb : ∀ r ∈ tl, r.1 < 256 := fun r hr => hrb r (by simp [hr])
    unfold validTail
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hc1, hsum⟩, hsep⟩, hrec⟩
      obtain ⟨hcanTl, hsumTl, hsepTl⟩ := (ih htlRb val.toNat cnt (totalOut + cnt) hsum).mp hrec
      refine ⟨?_, ?_, ?_⟩
      · cases tl with
        | nil => exact ⟨hc1, by omega⟩
        | cons hd2 tl2 =>
          rcases hd2 with ⟨cnt2, val2⟩
          have hs := hsepTl cnt2 val2 tl2 rfl
          refine ⟨⟨hc1, by omega⟩, ?_, hcanTl⟩
          rcases hs with hne | h255
          · exact Or.inl (fun h => hne (by rw [h]))
          · exact Or.inr h255
      · unfold expandedLen; omega
      · intro n0 b0 rest heq
        obtain ⟨_, hb⟩ := Prod.mk.inj (List.cons.inj heq).1
        subst hb; exact hsep
    · rintro ⟨hcan, hsumAll, hsepAll⟩
      have hcB : 1 ≤ cnt ∧ cnt ≤ 255 := canonicalRuns255_all_bounds ((cnt, val) :: tl) hcan 0 (by simp)
      have hsum : totalOut + cnt ≤ 511 := by unfold expandedLen at hsumAll; omega
      have hsep : val.toNat ≠ prevVal ∨ prevCnt = 255 := hsepAll cnt val tl rfl
      have hcanTl : canonicalRuns255 tl := by
        cases tl with | nil => trivial | cons _ _ => exact hcan.2.2
      have hsepTl : ∀ n0 b0 rest, tl = (n0, b0) :: rest → b0.toNat ≠ val.toNat ∨ cnt = 255 := by
        intro n0 b0 rest htlEq
        subst htlEq
        rcases hcan.2.1 with hne | h255
        · exact Or.inl (fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm)))
        · exact Or.inr h255
      have hrec := (ih htlRb val.toNat cnt (totalOut + cnt) hsum).mpr
        ⟨hcanTl, by unfold expandedLen at hsumAll; omega, hsepTl⟩
      exact ⟨⟨⟨hcB.1, hsum⟩, hsep⟩, hrec⟩

private theorem validTail_init_iff (runs : List (Nat × UInt8)) (hrb : ∀ r ∈ runs, r.1 < 256) :
    validTail 256 0 0 runs = true ↔ canonicalRuns255 runs ∧ expandedLen runs ≤ 511 := by
  rw [validTail_iff runs hrb 256 0 0 (by decide)]
  constructor
  · rintro ⟨hcan, hsum, _⟩; exact ⟨hcan, by omega⟩
  · rintro ⟨hcan, hsum⟩
    refine ⟨hcan, by omega, fun _ b0 _ _ => Or.inl (by have := b0.toNat_lt; omega)⟩

/-! ## 2. Exact Characterization of `extRelateHolds rleRelateSpec` & `RoundTripSound` -/

private def v3ValToRunsAux : List ExtVal → Option (List (Nat × UInt8))
  | [] => some []
  | .structVal "RleRun" [("run_len", .u8 n), ("value", .u8 v)] :: rest =>
    if n < 256 && v < 256 then
      (v3ValToRunsAux rest).map ((n, UInt8.ofNat v) :: ·)
    else none
  | _ => none

private def v3ValToRuns? : ExtVal → Option (List (Nat × UInt8))
  | .arr xs => v3ValToRunsAux xs
  | _ => none

private theorem v3ValToRunsAux_runs (runs : List (Nat × UInt8))
    (h : ∀ r ∈ runs, r.1 < 256) :
    v3ValToRunsAux (runs.map rleRunVal) = some runs := by
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    have hn : n < 256 := h (n, b) (by simp)
    have hb : b.toNat < 256 := b.toNat_lt
    have htl := ih (fun r hr => h r (by simp [hr]))
    simp only [List.map_cons, rleRunVal, v3ValToRunsAux, hn, hb, decide_true, Bool.and_self,
               ↓reduceIte, htl, Option.map_some]
    congr 1; congr 1; congr 1
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

private theorem v3ValToRunsAux_sound (xs : List ExtVal) (runs : List (Nat × UInt8))
    (h : v3ValToRunsAux xs = some runs) :
    xs = runs.map rleRunVal ∧ ∀ r ∈ runs, r.1 < 256 := by
  induction xs generalizing runs with
  | nil =>
    simp only [v3ValToRunsAux, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hr => by cases hr⟩
  | cons x rest ih =>
    unfold v3ValToRunsAux at h
    split at h
    · rename_i heq; cases heq
    · rename_i n v rest' heq
      have hx := (List.cons.inj heq).1
      have hr := (List.cons.inj heq).2
      subst hx; subst hr
      by_cases hlt : (decide (n < 256) && decide (v < 256)) = true
      · simp only [hlt, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        cases hrec : v3ValToRunsAux rest with
        | none => rw [hrec] at h; cases h
        | some tl =>
          rw [hrec, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hxs, htl⟩ := ih tl hrec
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, rleRunVal, hxs]
            congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
            simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt.2]
          · intro r hr
            simp only [List.mem_cons] at hr
            rcases hr with rfl | hmem
            · exact hlt.1
            · exact htl r hmem
      · have hltF : (decide (n < 256) && decide (v < 256)) = false := Bool.eq_false_iff.mpr hlt
        simp only [hltF, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · cases h

private theorem hasType_rleRun_iff (v : ExtVal) :
    ExtVal.hasTypeBool rleRelateSpec.structs [] 31 v (.named "RleRun") = true ↔
      ∃ n b, n < 256 ∧ v = rleRunVal (n, b) := by
  constructor
  · intro ht
    cases v with
    | structVal nm fs =>
      unfold ExtVal.hasTypeBool at ht
      have hfind : rleRelateSpec.structs.find? (fun s => s.name == "RleRun") =
          some {{ name := "RleRun", isLinear := false, fields := [("run_len", .u8), ("value", .u8)] }} := rfl
      rw [hfind] at ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      obtain ⟨rfl, haz⟩ := ht
      match fs with
      | [(k1, v1), (k2, v2)] =>
        simp only [allZip2, Bool.and_eq_true, beq_iff_eq, and_true] at haz
        obtain ⟨⟨hk1, hv1⟩, ⟨hk2, hv2⟩⟩ := haz
        subst hk1; subst hk2
        cases v1 <;> try (simp [ExtVal.hasTypeBool] at hv1)
        cases v2 <;> try (simp [ExtVal.hasTypeBool] at hv2)
        rename_i n w
        refine ⟨n, UInt8.ofNat w, hv1, ?_⟩
        unfold rleRunVal
        have hw : (UInt8.ofNat w).toNat = w := by simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hv2]
        rw [hw]
      | [] | [_] | _ :: _ :: _ :: _ => simp [allZip2] at haz
    | _ => simp [ExtVal.hasTypeBool] at ht
  · rintro ⟨n, b, hn, rfl⟩
    have hb : b.toNat < 256 := b.toNat_lt
    unfold rleRunVal ExtVal.hasTypeBool
    have hfind : rleRelateSpec.structs.find? (fun s => s.name == "RleRun") =
        some {{ name := "RleRun", isLinear := false, fields := [("run_len", .u8), ("value", .u8)] }} := rfl
    rw [hfind]
    simp [allZip2, ExtVal.hasTypeBool, hn, hb]

private theorem hasType_rleRuns_iff (b : ExtVal) :
    ExtVal.hasType rleRelateSpec.structs [] b (.array (.named "RleRun") 0 511) ↔
      ∃ runs : List (Nat × UInt8),
        b = runsToV3Val runs ∧ runs.length ≤ 511 ∧ ∀ r ∈ runs, r.1 < 256 := by
  constructor
  · intro ht
    unfold ExtVal.hasType EXT_TYPE_FUEL at ht
    cases b with
    | arr xs =>
      unfold ExtVal.hasTypeBool at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
      obtain ⟨⟨_, hle⟩, hall⟩ := ht
      have hconv : ∀ ys : List ExtVal,
          (∀ y ∈ ys, ExtVal.hasTypeBool rleRelateSpec.structs [] 31 y (.named "RleRun") = true) →
          ∃ runs : List (Nat × UInt8), ys = runs.map rleRunVal ∧ ∀ r ∈ runs, r.1 < 256 := by
        intro ys hys
        induction ys with
        | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
        | cons y rest ih =>
          obtain ⟨n, byte, hn, rfl⟩ := (hasType_rleRun_iff y).mp (hys y (by simp))
          obtain ⟨tl, htl, htlb⟩ := ih (fun z hz => hys z (by simp [hz]))
          refine ⟨(n, byte) :: tl, by simp [htl], ?_⟩
          intro r hr; simp only [List.mem_cons] at hr
          rcases hr with rfl | hm
          · exact hn
          · exact htlb r hm
      obtain ⟨runs, hxs, hrb⟩ := hconv xs hall
      refine ⟨runs, by simp [runsToV3Val, hxs], ?_, hrb⟩
      rw [hxs, List.length_map] at hle; exact hle
    | _ => simp [ExtVal.hasTypeBool] at ht
  · rintro ⟨runs, rfl, hle, hrb⟩
    unfold ExtVal.hasType EXT_TYPE_FUEL runsToV3Val ExtVal.hasTypeBool
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true,
               List.mem_map, Nat.zero_le, true_and]
    refine ⟨hle, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (hasType_rleRun_iff _).mpr ⟨r.1, r.2, hrb r hr, rfl⟩

private theorem hasType_rleBytes_iff (a : ExtVal) :
    ExtVal.hasType rleRelateSpec.structs [] a (.bytes 0 511) ↔
      ∃ bs : List UInt8, a = .bytes bs ∧ bs.length ≤ 511 := by
  constructor
  · intro ht
    unfold ExtVal.hasType EXT_TYPE_FUEL at ht
    cases a with
    | bytes bs =>
      unfold ExtVal.hasTypeBool at ht
      simp only [decide_eq_true_eq] at ht
      exact ⟨bs, rfl, ht.2⟩
    | _ => simp [ExtVal.hasTypeBool] at ht
  · rintro ⟨bs, rfl, hle⟩
    unfold ExtVal.hasType EXT_TYPE_FUEL ExtVal.hasTypeBool
    simp [hle]

private theorem coerce_runsToV3Val (runs : List (Nat × UInt8)) :
    coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511) =
      runsToV3Val runs := by
  unfold runsToV3Val EXT_TYPE_FUEL coerceExtValToType
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  rfl

private def allRange (cur : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, P => P cur && allRange (cur + 1) m P

private theorem allRange_eq_true_iff (cur m : Nat) (P : Nat → Bool) :
    allRange cur m P = true ↔ ∀ j, cur ≤ j → j < cur + m → P j = true := by
  induction m generalizing cur with
  | zero =>
    simp only [allRange, true_iff]
    intro j h1 h2; omega
  | succ m' ih =>
    simp only [allRange, Bool.and_eq_true, ih (cur + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ j h1 h2
      by_cases hj : j = cur
      · subst hj; exact h0
      · exact hrest j (by omega) (by omega)
    · intro hall
      exact ⟨hall cur (Nat.le_refl cur) (by omega), fun j h1 h2 => hall j (by omega) (by omega)⟩

private theorem eval_forallRange_bool (fuel : Nat) (env : ExtEnv)
    (varName : String) (lo hi body : ExtExpr) (cur m : Nat) (P : Nat → Bool)
    (hlo : extValToNat? (evalExtExpr fuel env lo) = some cur)
    (hhi : extValToNat? (evalExtExpr fuel env hi) = some (cur + m))
    (hbody : ∀ j, cur ≤ j → j < cur + m →
      evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body = .bool (P j)) :
    evalExtExpr (fuel + 1) env (.forallRange varName lo hi body) =
      .bool (allRange cur m P) := by
  unfold evalExtExpr
  rw [hlo, hhi]; dsimp only
  have hsub : cur + m - cur = m := by omega
  rw [hsub]
  clear hlo hhi hsub lo hi
  induction m generalizing cur with
  | zero => rfl
  | succ k ih =>
    conv => lhs; whnf
    dsimp only
    rw [hbody cur (Nat.le_refl cur) (by omega)]
    cases hP : P cur with
    | false =>
      simp only [allRange, hP, Bool.false_and]
    | true =>
      simp only [allRange, hP, Bool.true_and]
      exact ih (cur + 1) (fun j h1 h2 => hbody j (by omega) (by omega))

private def natSum (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | cur, m + 1 => f cur + natSum f (cur + 1) m

private theorem natSum_take_runs (runs : List (Nat × UInt8)) :
    ∀ (cur m : Nat), cur + m ≤ runs.length →
      natSum (fun j => (runs.getD j (0, 0)).1) cur m = expandedLen ((runs.drop cur).take m) := by
  intro cur m
  induction m generalizing cur with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hlt : cur < runs.length := by omega
    have hdrop : runs.drop cur = (runs[cur]'hlt) :: runs.drop (cur + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
    rw [hdrop, List.take_succ_cons]
    unfold natSum expandedLen
    have hgetD : (runs.getD cur (0, 0)).1 = (runs[cur]'hlt).1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hgetD, ih (cur + 1) (by omega)]

private theorem eval_sumRange_u8 (fuel : Nat) (env : ExtEnv)
    (varName : String) (lo hi body : ExtExpr) (k : Nat) (f : Nat → Nat)
    (hlo : extValToNat? (evalExtExpr fuel env lo) = some 0)
    (hhi : extValToNat? (evalExtExpr fuel env hi) = some k)
    (hf256 : ∀ j, j < k → f j < 256)
    (hsumLt : natSum f 0 k < 2 ^ 64)
    (hbody : ∀ j, j < k →
      evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body = .u8 (f j)) :
    evalExtExpr (fuel + 1) env (.sumRange varName lo hi body) =
      .u64 (BitVec.ofNat 64 (natSum f 0 k)) := by
  unfold evalExtExpr
  rw [hlo, hhi]; dsimp only
  rw [Nat.sub_zero]
  clear hlo hhi lo hi
  cases k with
  | zero => rfl
  | succ m =>
    conv => lhs; whnf
    dsimp only
    rw [hbody 0 (by omega)]
    have hf0 : f 0 < 256 := hf256 0 (by omega)
    simp only [hf0, ↓reduceIte]
    unfold natSum at hsumLt ⊢
    have hbd : ∀ j, 1 ≤ j → j < 1 + m →
        evalExtExpr fuel (env.bind varName (.u64 (BitVec.ofNat 64 j))) body = .u8 (f j) :=
      fun j _ hj => hbody j (by omega)
    have hf' : ∀ j, 1 ≤ j → j < 1 + m → f j < 256 :=
      fun j _ hj => hf256 j (by omega)
    clear hbody hf256
    have h01 : (0 : Nat) + 1 = 1 := rfl
    rw [h01] at hsumLt ⊢
    clear h01
    generalize (1 : Nat) = cur at hbd hf' hsumLt ⊢
    generalize f 0 = acc at hsumLt ⊢
    revert hbd hf' hsumLt
    induction m generalizing cur acc with
    | zero =>
      intro _ _ _
      simp only [natSum, Nat.add_zero]
      rfl
    | succ m' ih =>
      intro hbd hf' hsumLt
      conv => lhs; whnf
      dsimp only
      rw [hbd cur (Nat.le_refl cur) (by omega)]
      have hfc : f cur < 256 := hf' cur (Nat.le_refl cur) (by omega)
      simp only [hfc, ↓reduceIte]
      have hadd : extEvalArithBit .add (.u64 (BitVec.ofNat 64 acc)) (.u64 (BitVec.ofNat 64 (f cur))) =
          .u64 (BitVec.ofNat 64 (acc + f cur)) := by
        simp only [extEvalArithBit, evalArith]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold natSum at hsumLt
        omega
      rw [hadd]
      unfold natSum at hsumLt ⊢
      have heq : acc + (f cur + natSum f (cur + 1) m') = (acc + f cur) + natSum f (cur + 1) m' := by omega
      rw [heq]
      exact ih (cur + 1) (acc + f cur)
        (fun j h1 h2 => hbd j (by omega) (by omega))
        (fun j h1 h2 => hf' j (by omega) (by omega))
        (by omega)

private theorem eval_rle_field_run_len (fuel : Nat) (env : ExtEnv)
    (varName : String) (hne : varName ≠ "runs") (runs : List (Nat × UInt8))
    (hbind : env.lookup "runs" = some (runsToV3Val runs))
    (j : Nat) (hj : j < runs.length) (h2 : runs.length < 2 ^ 64) :
    evalExtExpr (fuel + 3) (env.bind varName (.u64 (BitVec.ofNat 64 j)))
      (.field (.index (.var "runs") (.var varName)) "run_len") =
      .u8 (runs[j]'hj).1 := by
  have hvar : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup varName =
      some (.u64 (BitVec.ofNat 64 j)) := by simp [ExtEnv.bind, ExtEnv.lookup, lookupStr]
  have hruns : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup "runs" =
      some (runsToV3Val runs) := by
    have hb : (varName == "runs") = false := beq_false_of_ne hne
    simpa [ExtEnv.bind, ExtEnv.lookup, lookupStr, List.find?_cons, hb] using hbind
  have hjN : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hget : (runs.map rleRunVal)[j]? = some (rleRunVal (runs[j]'hj)) := by
    rw [List.getElem?_eq_getElem (by simp [hj])]; simp
  change evalExtExpr ((fuel + 2) + 1) _ _ = _
  unfold evalExtExpr
  change (match evalExtExpr ((fuel + 1) + 1) _ _ with | .structVal _ fs => (lookupStr fs "run_len").getD .err | _ => .err) = _
  unfold evalExtExpr
  have heRuns : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var "runs") =
      runsToV3Val runs := by unfold evalExtExpr; rw [hruns]
  have heVar : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var varName) =
      .u64 (BitVec.ofNat 64 j) := by unfold evalExtExpr; rw [hvar]
  rw [heRuns, heVar]
  simp only [runsToV3Val, extValToNat?, hjN, hget, rleRunVal, lookupStr, List.find?_cons,
             beq_self_eq_true, Option.map_some, Option.getD_some]

private theorem eval_rle_field_value (fuel : Nat) (env : ExtEnv)
    (varName : String) (hne : varName ≠ "runs") (runs : List (Nat × UInt8))
    (hbind : env.lookup "runs" = some (runsToV3Val runs))
    (j : Nat) (hj : j < runs.length) (h2 : runs.length < 2 ^ 64) :
    evalExtExpr (fuel + 3) (env.bind varName (.u64 (BitVec.ofNat 64 j)))
      (.field (.index (.var "runs") (.var varName)) "value") =
      .u8 (runs[j]'hj).2.toNat := by
  have hvar : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup varName =
      some (.u64 (BitVec.ofNat 64 j)) := by simp [ExtEnv.bind, ExtEnv.lookup, lookupStr]
  have hruns : (env.bind varName (.u64 (BitVec.ofNat 64 j))).lookup "runs" =
      some (runsToV3Val runs) := by
    have hb : (varName == "runs") = false := beq_false_of_ne hne
    simpa [ExtEnv.bind, ExtEnv.lookup, lookupStr, List.find?_cons, hb] using hbind
  have hjN : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hget : (runs.map rleRunVal)[j]? = some (rleRunVal (runs[j]'hj)) := by
    rw [List.getElem?_eq_getElem (by simp [hj])]; simp
  change evalExtExpr ((fuel + 2) + 1) _ _ = _
  unfold evalExtExpr
  change (match evalExtExpr ((fuel + 1) + 1) _ _ with | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
  unfold evalExtExpr
  have heRuns : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var "runs") =
      runsToV3Val runs := by unfold evalExtExpr; rw [hruns]
  have heVar : evalExtExpr (fuel + 1) (env.bind varName (.u64 (BitVec.ofNat 64 j))) (.var varName) =
      .u64 (BitVec.ofNat 64 j) := by unfold evalExtExpr; rw [hvar]
  rw [heRuns, heVar]
  simp only [runsToV3Val, extValToNat?, hjN, hget, rleRunVal, lookupStr, List.find?_cons]
  rfl

private theorem eval_expanded_len_call (fuel : Nat) (env : ExtEnv)
    (runs : List (Nat × UInt8)) (argE : ExtExpr)
    (hdefs : env.defs = rleRelateSpec.defs)
    (hstructs : env.structs = rleRelateSpec.structs)
    (henums : env.enums = [])
    (harg : evalExtExpr (fuel + 5) env argE = runsToV3Val runs)
    (hrlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256) :
    evalExtExpr (fuel + 6) env (.call "expanded_len" [argE]) =
      .u64 (BitVec.ofNat 64 (expandedLen runs)) := by
  rcases env with ⟨elocs, evs, eovs, eds, ess, ees, ete, ecr, erf, eri, ehk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  let env : ExtEnv := {{ locals := elocs, vars := evs, oldVars := eovs, defs := rleRelateSpec.defs,
                        structs := rleRelateSpec.structs, enums := [], traceEffects := ete,
                        crnRules := ecr, relateFwd := erf, relateInv := eri, hooks := ehk }}
  change evalExtExpr ((fuel + 5) + 1) env (.call "expanded_len" [argE]) = _
  have hfind : rleRelateSpec.defs.find? (fun d => d.name == "expanded_len") =
      some {{ name := "expanded_len",
              params := [("runs", .array (.named "RleRun") 0 511)],
              retTy := .u64,
              body := .sumRange "i" (.u64Lit 0#64) (.len (.var "runs"))
                        (.field (.index (.var "runs") (.var "i")) "run_len") }} := rfl
  have hres :
      evalExtExpr (fuel + 5) {{ env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511))] }}
        (.sumRange "i" (.u64Lit 0#64) (.len (.var "runs")) (.field (.index (.var "runs") (.var "i")) "run_len")) =
      .u64 (BitVec.ofNat 64 (expandedLen runs)) := by
    rw [coerce_runsToV3Val]
    let env' := {{ env with locals := [("runs", runsToV3Val runs)] }}
    have hbind : env'.lookup "runs" = some (runsToV3Val runs) := by
      simp [env', ExtEnv.lookup, lookupStr]
    have hlo : extValToNat? (evalExtExpr (fuel + 4) env' (.u64Lit 0#64)) = some 0 := rfl
    have hhi : extValToNat? (evalExtExpr (fuel + 4) env' (.len (.var "runs"))) = some runs.length := by
      change extValToNat? (evalExtExpr ((fuel + 3) + 1) env' (.len (.var "runs"))) = _
      unfold evalExtExpr
      have hv : evalExtExpr (fuel + 3) env' (.var "runs") = runsToV3Val runs := by
        unfold evalExtExpr; rw [hbind]
      rw [hv]
      simp only [runsToV3Val, List.length_map, extValToNat?, BitVec.toNat_ofNat]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have hsumEq : natSum (fun j => (runs.getD j (0, 0)).1) 0 runs.length = expandedLen runs := by
      rw [natSum_take_runs runs 0 runs.length (by omega)]
      simp
    have hsumLt : natSum (fun j => (runs.getD j (0, 0)).1) 0 runs.length < 2 ^ 64 := by
      rw [hsumEq]
      have hle := expandedLen_le_of_lt256 runs hrb
      omega
    have hf256 : ∀ j, j < runs.length → (runs.getD j (0, 0)).1 < 256 := by
      intro j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact hrb (runs[j]'hj) (List.getElem_mem hj)
    have hbody : ∀ j, j < runs.length →
        evalExtExpr (fuel + 4) (env'.bind "i" (.u64 (BitVec.ofNat 64 j)))
          (.field (.index (.var "runs") (.var "i")) "run_len") = .u8 (runs.getD j (0, 0)).1 := by
      intro j hj
      have h1 := eval_rle_field_run_len (fuel + 1) env' "i" (by decide) runs hbind j hj (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact h1
    have hs := eval_sumRange_u8 (fuel + 4) env' "i" (.u64Lit 0#64) (.len (.var "runs"))
      (.field (.index (.var "runs") (.var "i")) "run_len") runs.length
      (fun j => (runs.getD j (0, 0)).1) hlo hhi hf256 hsumLt hbody
    rw [hsumEq] at hs
    exact hs
  conv => lhs; whnf
  conv => lhs; arg 2; whnf
  dsimp only
  rw [harg]
  dsimp only [runsToV3Val]
  conv => lhs; arg 2; whnf
  dsimp only
  dsimp only [env]
  rw [hfind]
  simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte,
             List.zipWith_cons_cons, List.zipWith_nil_left]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (fuel + 5) {{ env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511))] }} _) .u64 = _
  rw [hres]
  rfl

private theorem eval_run_offset_call (fuel : Nat) (env : ExtEnv)
    (runs : List (Nat × UInt8)) (runsE idxE : ExtExpr) (idx : Nat)
    (hdefs : env.defs = rleRelateSpec.defs)
    (hstructs : env.structs = rleRelateSpec.structs)
    (henums : env.enums = [])
    (hrunsE : evalExtExpr (fuel + 5) env runsE = runsToV3Val runs)
    (hidxE : evalExtExpr (fuel + 5) env idxE = .u64 (BitVec.ofNat 64 idx))
    (hrlen : runs.length ≤ 511) (hidx : idx ≤ runs.length) (hrb : ∀ r ∈ runs, r.1 < 256) :
    evalExtExpr (fuel + 6) env (.call "run_offset" [runsE, idxE]) =
      .u64 (BitVec.ofNat 64 (expandedLen (runs.take idx))) := by
  rcases env with ⟨elocs, evs, eovs, eds, ess, ees, ete, ecr, erf, eri, ehk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  let env : ExtEnv := {{ locals := elocs, vars := evs, oldVars := eovs, defs := rleRelateSpec.defs,
                        structs := rleRelateSpec.structs, enums := [], traceEffects := ete,
                        crnRules := ecr, relateFwd := erf, relateInv := eri, hooks := ehk }}
  change evalExtExpr ((fuel + 5) + 1) env (.call "run_offset" [runsE, idxE]) = _
  have hfind : rleRelateSpec.defs.find? (fun d => d.name == "run_offset") =
      some {{ name := "run_offset",
              params := [("runs", .array (.named "RleRun") 0 511), ("idx", .u64)],
              retTy := .u64,
              body := .sumRange "j" (.u64Lit 0#64) (.var "idx")
                        (.field (.index (.var "runs") (.var "j")) "run_len") }} := rfl
  have hres :
      evalExtExpr (fuel + 5)
        {{ env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511)),
                               ("idx", .u64 (BitVec.ofNat 64 idx))] }}
        (.sumRange "j" (.u64Lit 0#64) (.var "idx") (.field (.index (.var "runs") (.var "j")) "run_len")) =
      .u64 (BitVec.ofNat 64 (expandedLen (runs.take idx))) := by
    rw [coerce_runsToV3Val]
    let env' := {{ env with locals := [("runs", runsToV3Val runs), ("idx", .u64 (BitVec.ofNat 64 idx))] }}
    have hbind : env'.lookup "runs" = some (runsToV3Val runs) := by
      simp [env', ExtEnv.lookup, lookupStr]
    have hidxB : env'.lookup "idx" = some (.u64 (BitVec.ofNat 64 idx)) := by
      simp [env', ExtEnv.lookup, lookupStr]
    have hlo : extValToNat? (evalExtExpr (fuel + 4) env' (.u64Lit 0#64)) = some 0 := rfl
    have hhi : extValToNat? (evalExtExpr (fuel + 4) env' (.var "idx")) = some idx := by
      change extValToNat? (evalExtExpr ((fuel + 3) + 1) env' (.var "idx")) = _
      unfold evalExtExpr; rw [hidxB]
      simp only [extValToNat?, BitVec.toNat_ofNat]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have hsumEq : natSum (fun j => (runs.getD j (0, 0)).1) 0 idx = expandedLen (runs.take idx) := by
      rw [natSum_take_runs runs 0 idx (by omega)]; simp
    have hsumLt : natSum (fun j => (runs.getD j (0, 0)).1) 0 idx < 2 ^ 64 := by
      rw [hsumEq]
      have hrbTake : ∀ r ∈ runs.take idx, r.1 < 256 := fun r hr => hrb r (List.mem_of_mem_take hr)
      have hle := expandedLen_le_of_lt256 (runs.take idx) hrbTake
      have hlenTake : (runs.take idx).length ≤ 511 := by simp; omega
      omega
    have hf256 : ∀ j, j < idx → (runs.getD j (0, 0)).1 < 256 := by
      intro j hj
      have hjr : j < runs.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
      exact hrb (runs[j]'hjr) (List.getElem_mem hjr)
    have hbody : ∀ j, j < idx →
        evalExtExpr (fuel + 4) (env'.bind "j" (.u64 (BitVec.ofNat 64 j)))
          (.field (.index (.var "runs") (.var "j")) "run_len") = .u8 (runs.getD j (0, 0)).1 := by
      intro j hj
      have hjr : j < runs.length := by omega
      have h1 := eval_rle_field_run_len (fuel + 1) env' "j" (by decide) runs hbind j hjr (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
      exact h1
    have hs := eval_sumRange_u8 (fuel + 4) env' "j" (.u64Lit 0#64) (.var "idx")
      (.field (.index (.var "runs") (.var "j")) "run_len") idx
      (fun j => (runs.getD j (0, 0)).1) hlo hhi hf256 hsumLt hbody
    rw [hsumEq] at hs
    exact hs
  conv => lhs; whnf
  conv => lhs; arg 2; whnf
  dsimp only
  rw [hrunsE]
  dsimp only [runsToV3Val]
  conv => lhs; arg 2; arg 2; whnf
  dsimp only
  rw [hidxE]
  dsimp only
  conv => lhs; arg 2; whnf
  dsimp only
  dsimp only [env]
  rw [hfind]
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte,
             List.zipWith_cons_cons, List.zipWith_nil_left]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (fuel + 5) {{ env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511)),
                                                   ("idx", .u64 (BitVec.ofNat 64 idx))] }} _) .u64 = _
  rw [hres]
  rfl

private theorem eval_canonical_runs_call (fuel : Nat) (env : ExtEnv)
    (runs : List (Nat × UInt8)) (argE : ExtExpr)
    (hdefs : env.defs = rleRelateSpec.defs)
    (hstructs : env.structs = rleRelateSpec.structs)
    (henums : env.enums = [])
    (harg : evalExtExpr (fuel + 10) env argE = runsToV3Val runs)
    (hrlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256) :
    evalExtExpr (fuel + 11) env (.call "canonical_runs" [argE]) =
      .bool (canonicalRuns255Bool runs) := by
  rcases env with ⟨elocs, evs, eovs, eds, ess, ees, ete, ecr, erf, eri, ehk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  let env : ExtEnv := {{ locals := elocs, vars := evs, oldVars := eovs, defs := rleRelateSpec.defs,
                        structs := rleRelateSpec.structs, enums := [], traceEffects := ete,
                        crnRules := ecr, relateFwd := erf, relateInv := eri, hooks := ehk }}
  change evalExtExpr ((fuel + 10) + 1) env (.call "canonical_runs" [argE]) = _
  have hfind : rleRelateSpec.defs.find? (fun d => d.name == "canonical_runs") =
      some {{ name := "canonical_runs",
              params := [("runs", .array (.named "RleRun") 0 511)],
              retTy := .bool,
              body := .binOp .and
                (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
                  (.binOp .and
                    (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64))
                    (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))
                (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
                  (.binOp .implies
                    (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs")))
                    (.binOp .or
                      (.binOp .ne
                        (.field (.index (.var "runs") (.var "i")) "value")
                        (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
                      (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))) }} := rfl
  let env' := {{ env with locals := [("runs", runsToV3Val runs)] }}
  have hbind : env'.lookup "runs" = some (runsToV3Val runs) := by
    simp [env', ExtEnv.lookup, lookupStr]
  have hhi : ∀ f', extValToNat? (evalExtExpr (f' + 2) env' (.len (.var "runs"))) = some runs.length := by
    intro f'
    change extValToNat? (evalExtExpr ((f' + 1) + 1) env' (.len (.var "runs"))) = _
    unfold evalExtExpr
    have hv : evalExtExpr (f' + 1) env' (.var "runs") = runsToV3Val runs := by
      unfold evalExtExpr; rw [hbind]
    rw [hv]; simp only [runsToV3Val, List.length_map, extValToNat?, BitVec.toNat_ofNat]
    congr 1; exact Nat.mod_eq_of_lt (by omega)
  -- First forallRange: 1 <= run_len <= 255
  let P1 : Nat → Bool := fun j => decide (1 ≤ (runs.getD j (0, 0)).1 ∧ (runs.getD j (0, 0)).1 ≤ 255)
  have hloop1 :
      evalExtExpr (fuel + 9) env'
        (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
          (.binOp .and
            (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64))
            (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)))) =
      .bool (allRange 0 runs.length P1) := by
    apply eval_forallRange_bool (fuel + 8) env' "i" _ _ _ 0 runs.length P1 rfl
      (by simpa [Nat.zero_add] using hhi (fuel + 6))
    intro j _ hj
    have hjr : j < runs.length := by omega
    have hfld := eval_rle_field_run_len (fuel + 3) env' "i" (by decide) runs hbind j hjr (by omega)
    have hlt256 : (runs[j]'hjr).1 < 256 := hrb (runs[j]'hjr) (List.getElem_mem hjr)
    have hgetD : (runs.getD j (0, 0)).1 = (runs[j]'hjr).1 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
    change evalExtExpr ((fuel + 7) + 1) _ (.binOp .and _ _) = _
    unfold evalExtExpr
    have hge : evalExtExpr (fuel + 7) (env'.bind "i" (.u64 (BitVec.ofNat 64 j)))
        (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64)) =
        .bool (decide (1 ≤ (runs[j]'hjr).1)) := by
      change evalExtExpr ((fuel + 6) + 1) _ _ = _
      unfold evalExtExpr; rw [hfld]
      have h1 : evalExtExpr (fuel + 6) (env'.bind "i" (.u64 (BitVec.ofNat 64 j))) (.u64Lit 1#64) = .u64 1#64 := rfl
      rw [h1]; unfold extValOrd; dsimp only; simp only [hlt256, ↓reduceIte, BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
      apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
    have hle2 : evalExtExpr (fuel + 7) (env'.bind "i" (.u64 (BitVec.ofNat 64 j)))
        (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)) =
        .bool (decide ((runs[j]'hjr).1 ≤ 255)) := by
      change evalExtExpr ((fuel + 6) + 1) _ _ = _
      unfold evalExtExpr; rw [hfld]
      have h255 : evalExtExpr (fuel + 6) (env'.bind "i" (.u64 (BitVec.ofNat 64 j))) (.u64Lit 255#64) = .u64 255#64 := rfl
      rw [h255]; unfold extValOrd; dsimp only; simp only [hlt256, ↓reduceIte, BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
      apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
    rw [hge, hle2]; simp only [P1, hgetD]
    by_cases h1 : 1 ≤ (runs[j]'hjr).1 <;> by_cases h2 : (runs[j]'hjr).1 ≤ 255 <;> simp [h1, h2]
  -- Second forallRange: adjacency
  let P2 : Nat → Bool := fun j =>
    decide (j + 1 < runs.length →
      (runs.getD j (0, 0)).2 ≠ (runs.getD (j + 1) (0, 0)).2 ∨ (runs.getD j (0, 0)).1 = 255)
  have hloop2 :
      evalExtExpr (fuel + 9) env'
        (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
          (.binOp .implies
            (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs")))
            (.binOp .or
              (.binOp .ne
                (.field (.index (.var "runs") (.var "i")) "value")
                (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
              (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))) =
      .bool (allRange 0 runs.length P2) := by
    apply eval_forallRange_bool (fuel + 8) env' "i" _ _ _ 0 runs.length P2 rfl
      (by simpa [Nat.zero_add] using hhi (fuel + 6))
    intro j _ hj
    have hjr : j < runs.length := by omega
    let envJ := env'.bind "i" (.u64 (BitVec.ofNat 64 j))
    have hvarJ : envJ.lookup "i" = some (.u64 (BitVec.ofNat 64 j)) := by simp [envJ, ExtEnv.bind, ExtEnv.lookup, lookupStr]
    have hrunsJ : envJ.lookup "runs" = some (runsToV3Val runs) := by
      simpa [envJ, ExtEnv.bind, ExtEnv.lookup, lookupStr, List.find?_cons] using hbind
    have hj1Add : ∀ f', evalExtExpr (f' + 2) envJ (.binOp .add (.var "i") (.u64Lit 1#64)) =
        .u64 (BitVec.ofNat 64 (j + 1)) := by
      intro f'
      change evalExtExpr ((f' + 1) + 1) envJ _ = _
      unfold evalExtExpr
      have hv : evalExtExpr (f' + 1) envJ (.var "i") = .u64 (BitVec.ofNat 64 j) := by unfold evalExtExpr; rw [hvarJ]
      have h1 : evalExtExpr (f' + 1) envJ (.u64Lit 1#64) = .u64 1#64 := rfl
      rw [hv, h1]; simp only [extEvalArithBit, evalArith]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hlenJ : ∀ f', evalExtExpr (f' + 2) envJ (.len (.var "runs")) = .u64 (BitVec.ofNat 64 runs.length) := by
      intro f'
      change evalExtExpr ((f' + 1) + 1) envJ _ = _
      unfold evalExtExpr
      have hv : evalExtExpr (f' + 1) envJ (.var "runs") = runsToV3Val runs := by unfold evalExtExpr; rw [hrunsJ]
      rw [hv]; simp [runsToV3Val]
    have hltGuard : evalExtExpr (fuel + 7) envJ (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs"))) =
        .bool (decide (j + 1 < runs.length)) := by
      change evalExtExpr ((fuel + 6) + 1) envJ _ = _
      unfold evalExtExpr
      rw [hj1Add (fuel + 4), hlenJ (fuel + 4)]
      unfold extValOrd; dsimp only; simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
    change evalExtExpr ((fuel + 7) + 1) envJ (.binOp .implies _ _) = _
    unfold evalExtExpr
    rw [hltGuard]
    by_cases hnext : j + 1 < runs.length
    · simp only [hnext, decide_true]
      have hvalJ := eval_rle_field_value (fuel + 2) env' "i" (by decide) runs hbind j hjr (by omega)
      have hlenJ_f := eval_rle_field_run_len (fuel + 2) env' "i" (by decide) runs hbind j hjr (by omega)
      have hvalJ1 : evalExtExpr (fuel + 5) envJ
          (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value") =
          .u8 (runs[j + 1]'hnext).2.toNat := by
        change evalExtExpr ((fuel + 4) + 1) envJ _ = _
        unfold evalExtExpr
        change (match evalExtExpr ((fuel + 3) + 1) envJ _ with | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
        unfold evalExtExpr
        have hv : evalExtExpr (fuel + 3) envJ (.var "runs") = runsToV3Val runs := by unfold evalExtExpr; rw [hrunsJ]
        rw [hv, hj1Add (fuel + 1)]
        have hj1N : (BitVec.ofNat 64 (j + 1)).toNat = j + 1 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hget : (runs.map rleRunVal)[j + 1]? = some (rleRunVal (runs[j + 1]'hnext)) := by
          rw [List.getElem?_eq_getElem (by simp [hnext])]; simp
        simp only [runsToV3Val, extValToNat?, hj1N, hget, rleRunVal, lookupStr, List.find?_cons]; rfl
      have hneEval : evalExtExpr (fuel + 6) envJ
          (.binOp .ne (.field (.index (.var "runs") (.var "i")) "value")
                      (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value")) =
          .bool (decide ((runs[j]'hjr).2 ≠ (runs[j + 1]'hnext).2)) := by
        change evalExtExpr ((fuel + 5) + 1) envJ _ = _
        unfold evalExtExpr; rw [hvalJ, hvalJ1]
        have hb0 : (runs[j]'hjr).2.toNat < 256 := (runs[j]'hjr).2.toNat_lt
        have hb1 : (runs[j + 1]'hnext).2.toNat < 256 := (runs[j + 1]'hnext).2.toNat_lt
        unfold extValEqAux; simp only [hb0, hb1, decide_true, Bool.and_self, ↓reduceIte]
        apply congrArg ExtVal.bool
        by_cases heq : (runs[j]'hjr).2 = (runs[j + 1]'hnext).2
        · simp [heq]
        · have hneN : (runs[j]'hjr).2.toNat ≠ (runs[j + 1]'hnext).2.toNat := by
            intro h; apply heq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
          simp [heq, beq_false_of_ne hneN]
      have heq255 : evalExtExpr (fuel + 6) envJ
          (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)) =
          .bool (decide ((runs[j]'hjr).1 = 255)) := by
        change evalExtExpr ((fuel + 5) + 1) envJ _ = _
        unfold evalExtExpr; rw [hlenJ_f]
        have h255 : evalExtExpr (fuel + 5) envJ (.u64Lit 255#64) = .u64 255#64 := rfl
        have hlt256 : (runs[j]'hjr).1 < 256 := hrb (runs[j]'hjr) (List.getElem_mem hjr)
        rw [h255]; unfold extValEqAux; simp only [hlt256, ↓reduceIte, BitVec.toNat_ofNat]
        apply congrArg ExtVal.bool; by_cases h : (runs[j]'hjr).1 = 255 <;> simp [h]
      have horEval : evalExtExpr (fuel + 7) envJ
          (.binOp .or
            (.binOp .ne (.field (.index (.var "runs") (.var "i")) "value")
                        (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
            (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))) =
          .bool (P2 j) := by
        change evalExtExpr ((fuel + 6) + 1) envJ (.binOp .or _ _) = _
        unfold evalExtExpr; rw [hneEval, heq255]
        have hg0 : (runs.getD j (0, 0)) = runs[j]'hjr := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr]
        have hg1 : (runs.getD (j + 1) (0, 0)) = runs[j + 1]'hnext := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnext]
        simp only [P2, hg0, hg1, hnext, true_implies]
        by_cases h1 : (runs[j]'hjr).2 ≠ (runs[j + 1]'hnext).2 <;>
          by_cases h2 : (runs[j]'hjr).1 = 255 <;> simp [h1, h2]
      rw [horEval]
    · simp only [hnext, decide_false]
      simp [P2, hnext]
  have hbodyEval :
      evalExtExpr (fuel + 10) env'
        (.binOp .and
          (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
            (.binOp .and
              (.binOp .ge (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 1#64))
              (.binOp .le (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64))))
          (.forallRange "i" (.u64Lit 0#64) (.len (.var "runs"))
            (.binOp .implies
              (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.len (.var "runs")))
              (.binOp .or
                (.binOp .ne
                  (.field (.index (.var "runs") (.var "i")) "value")
                  (.field (.index (.var "runs") (.binOp .add (.var "i") (.u64Lit 1#64))) "value"))
                (.binOp .eq (.field (.index (.var "runs") (.var "i")) "run_len") (.u64Lit 255#64)))))) =
      .bool (canonicalRuns255Bool runs) := by
    change evalExtExpr ((fuel + 9) + 1) env' (.binOp .and _ _) = _
    unfold evalExtExpr
    rw [hloop1, hloop2]
    have hiff : (allRange 0 runs.length P1 = true ∧
                 allRange 0 runs.length P2 = true) ↔ canonicalRuns255 runs := by
      rw [allRange_eq_true_iff, allRange_eq_true_iff]
      constructor
      · rintro ⟨h1, h2⟩
        apply canonicalRuns255_of_index
        · intro i hi
          have := h1 i (Nat.zero_le i) (by omega)
          simp only [P1, decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
          exact this
        · intro i hi
          have := h2 i (Nat.zero_le i) (by omega)
          simp only [P2, decide_eq_true_eq, List.getD_eq_getElem?_getD,
                     List.getElem?_eq_getElem (by omega : i < runs.length),
                     List.getElem?_eq_getElem hi, Option.getD_some] at this
          exact this hi
      · intro hc
        refine ⟨fun j _ hj => ?_, fun j _ hj => ?_⟩
        · have hjr : j < runs.length := by omega
          simp only [P1, decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some]
          exact canonicalRuns255_all_bounds runs hc j hjr
        · have hjr : j < runs.length := by omega
          simp only [P2, decide_eq_true_eq]
          intro hnext
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr,
                     List.getElem?_eq_getElem hnext, Option.getD_some]
          exact canonicalRuns255_adj runs hc j hnext
    rw [← canonicalRuns255Bool_iff] at hiff
    cases h1 : allRange 0 runs.length P1 <;> cases h2 : allRange 0 runs.length P2
    · have hcb : canonicalRuns255Bool runs = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := (hiff.mpr ht).1; rw [h1] at this; cases this)
      rw [hcb]
    · have hcb : canonicalRuns255Bool runs = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := (hiff.mpr ht).1; rw [h1] at this; cases this)
      rw [hcb]
    · have hcb : canonicalRuns255Bool runs = false :=
        Bool.eq_false_iff.mpr (fun ht => by have := (hiff.mpr ht).2; rw [h2] at this; cases this)
      rw [hcb]
    · have hcb : canonicalRuns255Bool runs = true := hiff.mp ⟨h1, h2⟩
      rw [hcb]
  conv => lhs; whnf
  conv => lhs; arg 2; whnf
  dsimp only
  rw [harg]
  dsimp only [runsToV3Val]
  conv => lhs; arg 2; whnf
  dsimp only
  dsimp only [env]
  rw [hfind]
  simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte,
             List.zipWith_cons_cons, List.zipWith_nil_left]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (fuel + 10) {{ env with locals := [("runs", coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (runsToV3Val runs) (.array (.named "RleRun") 0 511))] }} _) .bool = _
  rw [coerce_runsToV3Val]
  change coerceExtValToType rleRelateSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (fuel + 10) env' _) .bool = _
  rw [hbodyEval]
  rfl

private theorem v3RelateHolds_rle_iff (a b : ExtVal) :
    extRelateHolds rleRelateSpec a b ↔
      ∃ (bs : List UInt8) (runs : List (Nat × UInt8)),
        a = .bytes bs ∧ b = runsToV3Val runs ∧
        bs.length ≤ 511 ∧ runs.length ≤ 511 ∧
        canonicalRuns255 runs ∧ expandRuns runs = bs := by
  constructor
  · intro h
    obtain ⟨_, haT, hbT, _, hens⟩ := h
    obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff a).mp haT
    obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff b).mp hbT
    let env : ExtEnv :=
      {{ vars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         oldVars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         defs := rleRelateSpec.defs, structs := rleRelateSpec.structs, enums := [] }}
    -- Ensure 0: canonical_runs(encoded)
    have he0 : evalExtPred env (rleRelateSpec.ensures[0]) := hens _ (by simp [rleRelateSpec])
    unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux at he0
    simp only [↓reduceIte] at he0
    have hcCall := eval_canonical_runs_call 245 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb
    change evalExtExpr 256 env (.call "canonical_runs" [.var "encoded"]) = .bool true at he0
    rw [hcCall] at he0
    have hcanon : canonicalRuns255 runs := (canonicalRuns255Bool_iff runs).mp (ExtVal.bool.inj he0)
    -- Ensure 1: len(raw) == expanded_len(encoded)
    have he1 : evalExtPred env (rleRelateSpec.ensures[1]) := hens _ (by simp [rleRelateSpec])
    unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux at he1
    simp only [↓reduceIte] at he1
    change evalExtExpr 256 env (.binOp .eq (.len (.var "raw")) (.call "expanded_len" [.var "encoded"])) = .bool true at he1
    unfold evalExtExpr at he1
    have hlenRaw : evalExtExpr 255 env (.len (.var "raw")) = .u64 (BitVec.ofNat 64 bs.length) := rfl
    have hexpCall := eval_expanded_len_call 249 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb
    rw [hlenRaw, hexpCall] at he1
    have hlenEq : bs.length = expandedLen runs := by
      unfold extValEqAux at he1
      simp only [ExtVal.bool.injEq, beq_iff_eq] at he1
      have hnat := congrArg BitVec.toNat he1
      have hexpLe := expandedLen_le_of_lt256 runs hrb
      simp only [BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      exact hnat
    -- Ensure 2: byte spans match
    have he2 : evalExtPred env (rleRelateSpec.ensures[2]) := hens _ (by simp [rleRelateSpec])
    unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux at he2
    simp only [↓reduceIte] at he2
    let Q : Nat → Bool := fun i =>
      allRange 0 (runs.getD i (0, 0)).1 (fun k =>
        decide (bs[expandedLen (runs.take i) + k]? = some (runs.getD i (0, 0)).2))
    have hlo2 : extValToNat? (evalExtExpr 255 env (.u64Lit 0#64)) = some 0 := rfl
    have hhi2 : extValToNat? (evalExtExpr 255 env (.len (.var "encoded"))) = some runs.length := by
      change extValToNat? (.u64 (BitVec.ofNat 64 (runs.map rleRunVal).length)) = _
      simp only [List.length_map, extValToNat?, BitVec.toNat_ofNat]
      congr 1; exact Nat.mod_eq_of_lt (by omega)
    have houter : evalExtExpr 256 env (rleRelateSpec.ensures[2]) =
        .bool (allRange 0 runs.length Q) := by
      apply eval_forallRange_bool 255 env "i" _ _ _ 0 runs.length Q hlo2 (by simpa [Nat.zero_add] using hhi2)
      intro i _ hi
      have hir : i < runs.length := by omega
      let envI := env.bind "i" (.u64 (BitVec.ofNat 64 i))
      have hro := eval_run_offset_call 248 envI runs (.var "encoded") (.var "i") i rfl rfl rfl rfl rfl
        hrunsLen (by omega) hrb
      change evalExtExpr 255 envI (.letIn "base" (.call "run_offset" [.var "encoded", .var "i"]) _) = _
      unfold evalExtExpr
      rw [hro]
      dsimp only
      let envB := envI.bind "base" (.u64 (BitVec.ofNat 64 (expandedLen (runs.take i))))
      have hhiK : extValToNat? (evalExtExpr 253 envB (.field (.index (.var "encoded") (.var "i")) "run_len")) =
          some (runs[i]'hir).1 := by
        have henc : evalExtExpr 251 envB (.var "encoded") = runsToV3Val runs := rfl
        have hiV : evalExtExpr 251 envB (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
        have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
          rw [List.getElem?_eq_getElem (by simp [hir])]; simp
        have hlt256 : (runs[i]'hir).1 < 256 := hrb (runs[i]'hir) (List.getElem_mem hir)
        change extValToNat? (evalExtExpr 253 envB (.field (.index (.var "encoded") (.var "i")) "run_len")) = _
        unfold evalExtExpr; dsimp only
        change extValToNat? (match evalExtExpr 252 envB (.index (.var "encoded") (.var "i")) with
          | .structVal _ fs => (lookupStr fs "run_len").getD .err | _ => .err) = _
        unfold evalExtExpr; rw [henc, hiV]
        simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons,
                   beq_self_eq_true, Option.map_some, Option.getD_some, hlt256, ↓reduceIte]
      have hgetDi : runs.getD i (0, 0) = runs[i]'hir := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
      have hsumBase : expandedLen (runs.take i) + (runs[i]'hir).1 ≤ expandedLen runs := by
        have hsp : expandedLen runs = expandedLen (runs.take i ++ (runs[i]'hir) :: runs.drop (i + 1)) :=
          congrArg expandedLen (by rw [← List.drop_eq_getElem_cons hir, List.take_append_drop])
        rw [hsp, expandedLen_append]; unfold expandedLen; omega
      have hinner : evalExtExpr 254 envB
          (.forallRange "k" (.u64Lit 0#64) (.field (.index (.var "encoded") (.var "i")) "run_len")
            (.binOp .eq
              (.index (.var "raw") (.binOp .add (.var "base") (.var "k")))
              (.field (.index (.var "encoded") (.var "i")) "value"))) =
          .bool (allRange 0 (runs[i]'hir).1
            (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))) := by
        apply eval_forallRange_bool 253 envB "k" _ _ _ 0 (runs[i]'hir).1
          (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))
          rfl (by simpa [Nat.zero_add] using hhiK)
        intro k _ hk
        let envK := envB.bind "k" (.u64 (BitVec.ofNat 64 k))
        have hidxK : expandedLen (runs.take i) + k < bs.length := by omega
        have haddK : evalExtExpr 251 envK (.binOp .add (.var "base") (.var "k")) =
            .u64 (BitVec.ofNat 64 (expandedLen (runs.take i) + k)) := by
          change evalExtExpr 251 envK _ = _
          unfold evalExtExpr
          have h1 : evalExtExpr 250 envK (.var "base") = .u64 (BitVec.ofNat 64 (expandedLen (runs.take i))) := rfl
          have h2 : evalExtExpr 250 envK (.var "k") = .u64 (BitVec.ofNat 64 k) := rfl
          rw [h1, h2]; simp only [extEvalArithBit, evalArith]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hlhsK : evalExtExpr 252 envK (.index (.var "raw") (.binOp .add (.var "base") (.var "k"))) =
            .u8 (bs[expandedLen (runs.take i) + k]'hidxK).toNat := by
          unfold evalExtExpr; rw [haddK]
          have hraw : evalExtExpr 251 envK (.var "raw") = .bytes bs := rfl
          rw [hraw]
          have htoN : (BitVec.ofNat 64 (expandedLen (runs.take i) + k)).toNat = expandedLen (runs.take i) + k := by
            rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [extValToNat?, htoN, List.getElem?_eq_getElem hidxK]
        have hrhsK : evalExtExpr 252 envK (.field (.index (.var "encoded") (.var "i")) "value") =
            .u8 (runs[i]'hir).2.toNat := by
          unfold evalExtExpr; dsimp only
          change (match evalExtExpr 251 envK (.index (.var "encoded") (.var "i")) with
            | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
          unfold evalExtExpr
          have henc : evalExtExpr 250 envK (.var "encoded") = runsToV3Val runs := rfl
          have hiV : evalExtExpr 250 envK (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
          have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
            rw [List.getElem?_eq_getElem (by simp [hir])]; simp
          rw [henc, hiV]
          simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons]; rfl
        unfold evalExtExpr; rw [hlhsK, hrhsK]
        have hb0 : (bs[expandedLen (runs.take i) + k]'hidxK).toNat < 256 := (bs[expandedLen (runs.take i) + k]'hidxK).toNat_lt
        have hb1 : (runs[i]'hir).2.toNat < 256 := (runs[i]'hir).2.toNat_lt
        unfold extValEqAux; simp only [hb0, hb1, decide_true, Bool.and_self, ↓reduceIte]
        congr 1
        rw [List.getElem?_eq_getElem hidxK]
        by_cases heq : bs[expandedLen (runs.take i) + k]'hidxK = (runs[i]'hir).2
        · simp [heq]
        · have hneN : (bs[expandedLen (runs.take i) + k]'hidxK).toNat ≠ (runs[i]'hir).2.toNat := by
            intro h; apply heq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
          simp [heq, beq_false_of_ne hneN]
      rw [hinner]
      simp only [Q, hgetDi]
    change evalExtExpr 256 env (rleRelateSpec.ensures[2]) = .bool true at he2
    rw [houter] at he2
    have hspans := (allRange_eq_true_iff 0 runs.length Q).mp (ExtVal.bool.inj he2)
    have hexpEq : expandRuns runs = bs := by
      apply expandRuns_eq_of_spans runs bs hlenEq
      intro i hi k hk
      have hqi := hspans i (Nat.zero_le i) (by omega)
      simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hqi
      have hqk := (allRange_eq_true_iff 0 (runs[i]'hi).1 _).mp hqi k (Nat.zero_le k) (by omega)
      exact of_decide_eq_true hqk
    exact ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexpEq⟩
  · rintro ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexpEq⟩
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have hb := canonicalRuns255_all_bounds runs hcanon i hi
      omega
    have hlenEq : bs.length = expandedLen runs := by
      rw [← hexpEq, expandRuns_length]
    refine ⟨fun _ hp => by simp [rleRelateSpec] at hp,
            (hasType_rleBytes_iff _).mpr ⟨bs, rfl, hbsLen⟩,
            (hasType_rleRuns_iff _).mpr ⟨runs, rfl, hrunsLen, hrb⟩,
            fun _ hr => by simp [rleRelateSpec] at hr, ?_⟩
    intro ens hens
    let env : ExtEnv :=
      {{ vars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         oldVars := [("raw", .bytes bs), ("encoded", runsToV3Val runs)],
         defs := rleRelateSpec.defs, structs := rleRelateSpec.structs, enums := [] }}
    change evalExtPred env ens
    simp only [rleRelateSpec, List.mem_cons, List.not_mem_nil, or_false] at hens
    rcases hens with rfl | rfl | rfl
    · unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      simp only [↓reduceIte]
      change evalExtExpr 256 env (.call "canonical_runs" [.var "encoded"]) = .bool true
      rw [eval_canonical_runs_call 245 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb]
      rw [(canonicalRuns255Bool_iff runs).mpr hcanon]
    · unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      change evalExtExpr 256 env (.binOp .eq (.len (.var "raw")) (.call "expanded_len" [.var "encoded"])) = .bool true
      unfold evalExtExpr
      have hlenRaw : evalExtExpr 255 env (.len (.var "raw")) = .u64 (BitVec.ofNat 64 bs.length) := rfl
      rw [hlenRaw, eval_expanded_len_call 249 env runs (.var "encoded") rfl rfl rfl rfl hrunsLen hrb, hlenEq]
      unfold extValEqAux; simp
    · unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      have hnq : extExprHasTypedQuantIn rleRelateSpec.defs EXT_QUANT_SCAN_FUEL (rleRelateSpec.ensures[2]) = false := rfl
      change (if !extExprHasTypedQuantIn rleRelateSpec.defs EXT_QUANT_SCAN_FUEL (rleRelateSpec.ensures[2]) then evalExtExpr 256 env (rleRelateSpec.ensures[2]) = .bool true else _)
      simp only [hnq, Bool.not_false, ↓reduceIte]
      let Q : Nat → Bool := fun i =>
        allRange 0 (runs.getD i (0, 0)).1 (fun k =>
          decide (bs[expandedLen (runs.take i) + k]? = some (runs.getD i (0, 0)).2))
      have hlo2 : extValToNat? (evalExtExpr 255 env (.u64Lit 0#64)) = some 0 := rfl
      have hhi2 : extValToNat? (evalExtExpr 255 env (.len (.var "encoded"))) = some runs.length := by
        change extValToNat? (.u64 (BitVec.ofNat 64 (runs.map rleRunVal).length)) = _
        simp only [List.length_map, extValToNat?, BitVec.toNat_ofNat]
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      have houter : evalExtExpr 256 env (rleRelateSpec.ensures[2]) =
          .bool (allRange 0 runs.length Q) := by
        apply eval_forallRange_bool 255 env "i" _ _ _ 0 runs.length Q hlo2 (by simpa [Nat.zero_add] using hhi2)
        intro i _ hi
        have hir : i < runs.length := by omega
        let envI := env.bind "i" (.u64 (BitVec.ofNat 64 i))
        have hro := eval_run_offset_call 248 envI runs (.var "encoded") (.var "i") i rfl rfl rfl rfl rfl
          hrunsLen (by omega) hrb
        change evalExtExpr 255 envI (.letIn "base" (.call "run_offset" [.var "encoded", .var "i"]) _) = _
        unfold evalExtExpr; rw [hro]; dsimp only
        let envB := envI.bind "base" (.u64 (BitVec.ofNat 64 (expandedLen (runs.take i))))
        have hhiK : extValToNat? (evalExtExpr 253 envB (.field (.index (.var "encoded") (.var "i")) "run_len")) =
            some (runs[i]'hir).1 := by
          have henc : evalExtExpr 251 envB (.var "encoded") = runsToV3Val runs := rfl
          have hiV : evalExtExpr 251 envB (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
          have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
            rw [List.getElem?_eq_getElem (by simp [hir])]; simp
          have hlt256 : (runs[i]'hir).1 < 256 := hrb (runs[i]'hir) (List.getElem_mem hir)
          unfold evalExtExpr; dsimp only
          change extValToNat? (match evalExtExpr 252 envB (.index (.var "encoded") (.var "i")) with
            | .structVal _ fs => (lookupStr fs "run_len").getD .err | _ => .err) = _
          unfold evalExtExpr; rw [henc, hiV]
          simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons,
                     beq_self_eq_true, Option.map_some, Option.getD_some, hlt256, ↓reduceIte]
        have hgetDi : runs.getD i (0, 0) = runs[i]'hir := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir]
        have hsumBase : expandedLen (runs.take i) + (runs[i]'hir).1 ≤ expandedLen runs := by
          have hsp : expandedLen runs = expandedLen (runs.take i ++ (runs[i]'hir) :: runs.drop (i + 1)) :=
            congrArg expandedLen (by rw [← List.drop_eq_getElem_cons hir, List.take_append_drop])
          rw [hsp, expandedLen_append]; unfold expandedLen; omega
        have hinner : evalExtExpr 254 envB
            (.forallRange "k" (.u64Lit 0#64) (.field (.index (.var "encoded") (.var "i")) "run_len")
              (.binOp .eq
                (.index (.var "raw") (.binOp .add (.var "base") (.var "k")))
                (.field (.index (.var "encoded") (.var "i")) "value"))) =
            .bool (allRange 0 (runs[i]'hir).1
              (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))) := by
          apply eval_forallRange_bool 253 envB "k" _ _ _ 0 (runs[i]'hir).1
            (fun k => decide (bs[expandedLen (runs.take i) + k]? = some (runs[i]'hir).2))
            rfl (by simpa [Nat.zero_add] using hhiK)
          intro k _ hk
          let envK := envB.bind "k" (.u64 (BitVec.ofNat 64 k))
          have hidxK : expandedLen (runs.take i) + k < bs.length := by omega
          have haddK : evalExtExpr 251 envK (.binOp .add (.var "base") (.var "k")) =
              .u64 (BitVec.ofNat 64 (expandedLen (runs.take i) + k)) := by
            unfold evalExtExpr
            have h1 : evalExtExpr 250 envK (.var "base") = .u64 (BitVec.ofNat 64 (expandedLen (runs.take i))) := rfl
            have h2 : evalExtExpr 250 envK (.var "k") = .u64 (BitVec.ofNat 64 k) := rfl
            rw [h1, h2]; simp only [extEvalArithBit, evalArith]; congr 1
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hlhsK : evalExtExpr 252 envK (.index (.var "raw") (.binOp .add (.var "base") (.var "k"))) =
              .u8 (bs[expandedLen (runs.take i) + k]'hidxK).toNat := by
            unfold evalExtExpr; rw [haddK]
            have hraw : evalExtExpr 251 envK (.var "raw") = .bytes bs := rfl
            rw [hraw]
            have htoN : (BitVec.ofNat 64 (expandedLen (runs.take i) + k)).toNat = expandedLen (runs.take i) + k := by
              rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            simp only [extValToNat?, htoN, List.getElem?_eq_getElem hidxK]
          have hrhsK : evalExtExpr 252 envK (.field (.index (.var "encoded") (.var "i")) "value") =
              .u8 (runs[i]'hir).2.toNat := by
            unfold evalExtExpr; dsimp only
            change (match evalExtExpr 251 envK (.index (.var "encoded") (.var "i")) with
              | .structVal _ fs => (lookupStr fs "value").getD .err | _ => .err) = _
            unfold evalExtExpr
            have henc : evalExtExpr 250 envK (.var "encoded") = runsToV3Val runs := rfl
            have hiV : evalExtExpr 250 envK (.var "i") = .u64 (BitVec.ofNat 64 i) := rfl
            have hiN : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            have hget : (runs.map rleRunVal)[i]? = some (rleRunVal (runs[i]'hir)) := by
              rw [List.getElem?_eq_getElem (by simp [hir])]; simp
            rw [henc, hiV]
            simp only [runsToV3Val, extValToNat?, hiN, hget, rleRunVal, lookupStr, List.find?_cons]; rfl
          unfold evalExtExpr; rw [hlhsK, hrhsK]
          have hb0 : (bs[expandedLen (runs.take i) + k]'hidxK).toNat < 256 := (bs[expandedLen (runs.take i) + k]'hidxK).toNat_lt
          have hb1 : (runs[i]'hir).2.toNat < 256 := (runs[i]'hir).2.toNat_lt
          unfold extValEqAux; simp only [hb0, hb1, decide_true, Bool.and_self, ↓reduceIte]
          congr 1; rw [List.getElem?_eq_getElem hidxK]
          by_cases heq : bs[expandedLen (runs.take i) + k]'hidxK = (runs[i]'hir).2
          · simp [heq]
          · have hneN : (bs[expandedLen (runs.take i) + k]'hidxK).toNat ≠ (runs[i]'hir).2.toNat := by
              intro h; apply heq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact h
            simp [heq, beq_false_of_ne hneN]
        rw [hinner]; simp only [Q, hgetDi]
      rw [houter]
      congr 1
      apply (allRange_eq_true_iff 0 runs.length Q).mpr
      intro i _ hi
      have hir : i < runs.length := by omega
      simp only [Q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hir, Option.getD_some]
      apply (allRange_eq_true_iff 0 (runs[i]'hir).1 _).mpr
      intro k _ hk
      simp only [decide_eq_true_eq]
      rw [← hexpEq]
      exact expandRuns_getElem? runs i hir k (by omega)

private def rleFwd : ExtVal → Option ExtVal
  | .bytes bs =>
    if bs.length ≤ 511 then
      some (runsToV3Val (rleEncode255 bs))
    else none
  | _ => none

private def rleInv (b : ExtVal) : Option ExtVal :=
  match v3ValToRuns? b with
  | none => none
  | some runs =>
    if runs.length ≤ 511 && canonicalRuns255Bool runs && expandedLen runs ≤ 511 then
      some (.bytes (expandRuns runs))
    else none

private theorem rle_roundTripSound :
    RoundTripSound ({{ rel := extRelateHolds rleRelateSpec, fwd := rleFwd, inv := rleInv }} : BiRel ExtVal ExtVal) := by
  refine ⟨⟨.bytes [], runsToV3Val [], (v3RelateHolds_rle_iff _ _).mpr ⟨[], [], rfl, rfl, by decide, by decide, trivial, rfl⟩⟩, ?_⟩
  intro a b
  dsimp only
  rw [v3RelateHolds_rle_iff]
  constructor
  · rintro ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexp⟩
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have := canonicalRuns255_all_bounds runs hcanon i hi; omega
    have henc : rleEncode255 bs = runs := by rw [← hexp]; exact rleEncode255_expandRuns runs hcanon
    have hlenExp : expandedLen runs ≤ 511 := by rw [← expandRuns_length, hexp]; exact hbsLen
    constructor
    · simp only [rleFwd, hbsLen, ↓reduceIte, henc]
    · simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb,
                 hrunsLen, (canonicalRuns255Bool_iff runs).mpr hcanon, hlenExp,
                 decide_true, Bool.and_self, ↓reduceIte, hexp]
  · rintro ⟨_, hinv⟩
    unfold rleInv at hinv
    cases htr : v3ValToRuns? b with
    | none => rw [htr] at hinv; cases hinv
    | some runs =>
      rw [htr] at hinv
      by_cases hcond : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hinv
        subst hinv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases b with
        | arr xs =>
          obtain ⟨hxs, _⟩ := v3ValToRunsAux_sound xs runs htr
          refine ⟨expandRuns runs, runs, rfl, by simp [runsToV3Val, hxs], ?_, hcond.1.1,
                  (canonicalRuns255Bool_iff runs).mp hcond.1.2, rfl⟩
          rw [expandRuns_length]; exact hcond.2
        | _ => simp [v3ValToRuns?] at htr
      · have hcondF : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hinv
        cases hinv

/-! ## 3. RV64IM Byte/Word Memory Bridges & Flat Step Combinators -/

private theorem step_LBU (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.LBU rd rs1 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setReg rd (BitVec.zeroExtend 64 (readByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm)))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) := by
  rw [step_encode s (.LBU rd rs1 imm) h trivial]
  simp [execInstr, instrCost, isValidAlignedAddr_implies_in haddr]

private theorem step_SB (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12)
    (h : s.code s.pc = some (encode (.SB rs1 rs2 imm)))
    (haddr : isValidAlignedAddr (s.getReg rs1 + BitVec.signExtend 64 imm) 1 = true) :
    step s = some (((s.setMem (writeByte s.mem (s.getReg rs1 + BitVec.signExtend 64 imm) (BitVec.setWidth 8 (s.getReg rs2)))).setPC (s.pc + 4#64)).addCost {{ mem := 1 }}) := by
  rw [step_encode s (.SB rs1 rs2 imm) h trivial]
  simp [execInstr, instrCost, isValidAlignedAddr_implies_in haddr]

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

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE candidateWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : candidateWords[k]? = some (encode i))
    (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE candidateWords k hb, hk]

private theorem add_imm_zero (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
  rw [h0, BitVec.add_zero]

private theorem pc_inc (m : Nat) (_hm : 4 * (m + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem out_valid_dword (off : Nat) (hoff : off ≤ 1024) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * off)) 8 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, ho,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem in_valid_dword (off : Nat) (hoff : off ≤ 1024) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * off)) 8 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have hi : IN_BASE.toNat = 0x40000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, hi,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem in_valid_byte (off : Nat) (hoff : off < 16384) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 off) 1 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have hi : IN_BASE.toNat = 0x40000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, hi,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem out_valid_byte (off : Nat) (hoff : off < 8192) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 off) 1 = true := by
  unfold isValidAlignedAddr
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hr, he, ho,
             Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

private theorem packWordLE_extract (bs : List UInt8) (r : Nat) (hr : r < 8) (hlt : r < bs.length) :
    (packWordLE bs).extractLsb' (8 * r) 8 = (bs[r]'hlt).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  unfold packWordLE
  rw [BitVec.toNat_ofNat]
  have hlt64 : pack8Nat (byteNatAt bs 0) (byteNatAt bs 1) (byteNatAt bs 2) (byteNatAt bs 3)
      (byteNatAt bs 4) (byteNatAt bs 5) (byteNatAt bs 6) (byteNatAt bs 7) < 2 ^ 64 := by
    unfold pack8Nat byteNatAt
    have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
    have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
    have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
    have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
    omega
  rw [Nat.mod_eq_of_lt hlt64]
  have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
  have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
  have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
  have hget : byteNatAt bs r = (bs[r]'hlt).toBitVec.toNat := by
    unfold byteNatAt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [← hget]; unfold pack8Nat byteNatAt
  rw [Nat.shiftRight_eq_div_pow]
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega

private theorem packChunksLE_getElem_extract (bs : List UInt8) (k : Nat) (hk : k < bs.length) :
    ∃ w, (packChunksLE bs)[k / 8]? = some w ∧ w.extractLsb' (8 * (k % 8)) 8 = (bs[k]'hk).toBitVec := by
  match bs with
  | [] => cases hk
  | [b0] =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨packWordLE [b0], rfl, packWordLE_extract [b0] 0 (by decide) (by simp)⟩
  | [b0, b1] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3, b4] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3, b4], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3, b4, b5] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3, b4, b5], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | [b0, b1, b2, b3, b4, b5, b6] =>
    have hq : k / 8 = 0 := by simp at hk; omega
    have hr : k % 8 = k := by simp at hk; omega
    rw [hq, hr]; exact ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6], rfl, packWordLE_extract _ k (by simp at hk; omega) hk⟩
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    unfold packChunksLE
    by_cases hk8 : k < 8
    · have hq : k / 8 = 0 := by omega
      have hr : k % 8 = k := by omega
      rw [hq, hr]
      refine ⟨packWordLE [b0, b1, b2, b3, b4, b5, b6, b7], rfl, ?_⟩
      have h1 := packWordLE_extract [b0, b1, b2, b3, b4, b5, b6, b7] k hk8 (by simp; omega)
      have h2 : ([b0, b1, b2, b3, b4, b5, b6, b7][k]'(by simp; omega)) =
          (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)[k]'hk := by
        match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      rw [h1, h2]
    · have hq : k / 8 = (k - 8) / 8 + 1 := by omega
      have hr : k % 8 = (k - 8) % 8 := by omega
      have hk' : k - 8 < rest.length := by simp at hk; omega
      obtain ⟨w, hw, hext⟩ := packChunksLE_getElem_extract rest (k - 8) hk'
      rw [hq, hr]
      refine ⟨w, hw, ?_⟩
      have h2 : rest[k - 8]'hk' = (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest)[k]'hk := by
        cases k with | zero => omega | succ k1 =>
        cases k1 with | zero => omega | succ k2 =>
        cases k2 with | zero => omega | succ k3 =>
        cases k3 with | zero => omega | succ k4 =>
        cases k4 with | zero => omega | succ k5 =>
        cases k5 with | zero => omega | succ k6 =>
        cases k6 with | zero => omega | succ k7 =>
        cases k7 with | zero => omega | succ k8 =>
        have : k8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 - 8 = k8 := by omega
        simp [this]
      rw [hext, h2]

private theorem readByte_initMemWords_packBytesToU64 (bs : List UInt8) (hlen : bs.length ≤ 1024)
    (k : Nat) (hk : k < bs.length) :
    readByte (initMemWords IN_BASE (packBytesToU64 bs)) (IN_BASE + BitVec.ofNat 64 (8 + k)) =
      (bs[k]'hk).toBitVec := by
  unfold readByte initMemWords
  have hsub : (IN_BASE + BitVec.ofNat 64 (8 + k) - IN_BASE).toNat = 8 + k := by
    have h1 : (IN_BASE + BitVec.ofNat 64 (8 + k)) - IN_BASE = BitVec.ofNat 64 (8 + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hi : IN_BASE.toNat = 0x40000000 := rfl; rw [hi]; omega
    rw [h1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  dsimp only
  have hdiv : (8 + k) / 8 = k / 8 + 1 := by omega
  have hmod : (8 + k) % 8 = k % 8 := by omega
  rw [hdiv, hmod]
  unfold packBytesToU64
  obtain ⟨w, hw, hext⟩ := packChunksLE_getElem_extract bs k hk
  simp only [List.getElem?_cons_succ, hw, hext]

private theorem unpackChunksLE_length (ws : List Word) :
    (unpackChunksLE ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp [unpackChunksLE, ih]; omega

private theorem unpackChunksLE_getElem (ws : List Word) (k : Nat) (hk : k < 8 * ws.length) :
    (unpackChunksLE ws)[k]'(by rw [unpackChunksLE_length]; exact hk) =
      (unpackWordLE (ws[k / 8]'(by omega)))[k % 8]'(by simp; omega) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w rest ih =>
    unfold unpackChunksLE
    by_cases hk8 : k < 8
    · have hq : k / 8 = 0 := by omega
      have hr : k % 8 = k := by omega
      rw [List.getElem_append_left (by simp [hk8])]
      have h1 : (unpackWordLE ((w :: rest)[k / 8]'(by omega)))[k % 8]'(by simp; omega) =
          (unpackWordLE w)[k]'(by simp; omega) := by
        simp only [hq, hr, List.getElem_cons_zero]
      exact h1.symm
    · have hq : k / 8 = (k - 8) / 8 + 1 := by omega
      have hr : k % 8 = (k - 8) % 8 := by omega
      rw [List.getElem_append_right (by simp; omega)]
      simp only [unpackWordLE_length, hq, hr, List.getElem_cons_succ]
      exact ih (k - 8) (by simp at hk; omega)

private theorem unpackWordLE_readDword_getElem (m : Word → BitVec 8) (a : Word) (r : Nat) (hr : r < 8) :
    (unpackWordLE (readDword m a))[r]'(by simp; exact hr) =
      UInt8.ofNat (m (a + BitVec.ofNat 64 r)).toNat := by
  have h0 := (m a).isLt; have h1 := (m (a + 1#64)).isLt
  have h2 := (m (a + 2#64)).isLt; have h3 := (m (a + 3#64)).isLt
  have h4 := (m (a + 4#64)).isLt; have h5 := (m (a + 5#64)).isLt
  have h6 := (m (a + 6#64)).isLt; have h7 := (m (a + 7#64)).isLt
  have hrd : (readDword m a).toNat =
      (m a).toNat + (m (a + 1#64)).toNat * 2 ^ 8 + (m (a + 2#64)).toNat * 2 ^ 16 +
      (m (a + 3#64)).toNat * 2 ^ 24 + (m (a + 4#64)).toNat * 2 ^ 32 +
      (m (a + 5#64)).toNat * 2 ^ 40 + (m (a + 6#64)).toNat * 2 ^ 48 +
      (m (a + 7#64)).toNat * 2 ^ 56 := by
    unfold readDword; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold unpackWordLE
  rw [hrd]
  match r with
  | 0 =>
    have ha0 : a + BitVec.ofNat 64 0 = a := by simp
    rw [ha0]; simp only [List.getElem_cons_zero]; congr 1; omega
  | 1 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 2 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 3 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 4 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 5 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 6 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega
  | 7 => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; congr 1; omega

private theorem packChunksLE_len (xs : List UInt8) :
    (packChunksLE xs).length = (xs.length + 7) / 8 := by
  match xs with
  | [] => rfl | [_] => simp [packChunksLE] | [_, _] => simp [packChunksLE]
  | [_, _, _] => simp [packChunksLE] | [_, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _] => simp [packChunksLE] | [_, _, _, _, _, _] => simp [packChunksLE]
  | [_, _, _, _, _, _, _] => simp [packChunksLE]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    unfold packChunksLE
    have ih := packChunksLE_len rest
    simp only [List.length_cons, ih]; omega

private theorem packWordLE_toNat_eq (bs : List UInt8) :
    (packWordLE bs).toNat =
      pack8Nat (byteNatAt bs 0) (byteNatAt bs 1) (byteNatAt bs 2) (byteNatAt bs 3)
               (byteNatAt bs 4) (byteNatAt bs 5) (byteNatAt bs 6) (byteNatAt bs 7) := by
  unfold packWordLE
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  unfold pack8Nat byteNatAt
  have h0 := (bs.getD 0 0).toNat_lt; have h1 := (bs.getD 1 0).toNat_lt
  have h2 := (bs.getD 2 0).toNat_lt; have h3 := (bs.getD 3 0).toNat_lt
  have h4 := (bs.getD 4 0).toNat_lt; have h5 := (bs.getD 5 0).toNat_lt
  have h6 := (bs.getD 6 0).toNat_lt; have h7 := (bs.getD 7 0).toNat_lt
  omega

private theorem packChunksLE_getElem_toNat (bs : List UInt8) (q : Nat) (hq : q < (bs.length + 7) / 8) :
    ((packChunksLE bs)[q]'(by rw [packChunksLE_len]; exact hq)).toNat =
      pack8Nat (byteNatAt bs (8 * q)) (byteNatAt bs (8 * q + 1))
               (byteNatAt bs (8 * q + 2)) (byteNatAt bs (8 * q + 3))
               (byteNatAt bs (8 * q + 4)) (byteNatAt bs (8 * q + 5))
               (byteNatAt bs (8 * q + 6)) (byteNatAt bs (8 * q + 7)) := by
  match bs with
  | [] => simp at hq
  | [b0] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0]
  | [b0, b1] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1]
  | [b0, b1, b2] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2]
  | [b0, b1, b2, b3] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3]
  | [b0, b1, b2, b3, b4] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3, b4]
  | [b0, b1, b2, b3, b4, b5] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3, b4, b5]
  | [b0, b1, b2, b3, b4, b5, b6] =>
    have hq0 : q = 0 := by simp at hq; omega
    subst hq0; exact packWordLE_toNat_eq [b0, b1, b2, b3, b4, b5, b6]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    cases q with
    | zero =>
      simpa [packChunksLE, byteNatAt] using packWordLE_toNat_eq [b0, b1, b2, b3, b4, b5, b6, b7]
    | succ q' =>
      have hq' : q' < (rest.length + 7) / 8 := by simp at hq; omega
      have ih := packChunksLE_getElem_toNat rest q' hq'
      have hshift : ∀ r, byteNatAt (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (8 * (q' + 1) + r) =
          byteNatAt rest (8 * q' + r) := by
        intro r
        have heq : 8 * (q' + 1) + r = (8 * q' + r) + 8 := by omega
        rw [heq]; rfl
      have hsh0 : byteNatAt (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (8 * (q' + 1)) =
          byteNatAt rest (8 * q') := by simpa using hshift 0
      unfold packChunksLE
      simp only [List.getElem_cons_succ, ih, hsh0, hshift 1, hshift 2, hshift 3,
                 hshift 4, hshift 5, hshift 6, hshift 7]

private theorem decodeExtValFromMemAux_bytes (m : Word → BitVec 8)
    (bs : List UInt8) (hlen : bs.length ≤ 511)
    (h0 : readDword m OUT_BASE = BitVec.ofNat 64 bs.length)
    (hbytes : ∀ k (hk : k < bs.length), readByte m (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec)
    (hpad : ∀ k, bs.length ≤ k → k < 8 * ((bs.length + 7) / 8) → readByte m (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.bytes 0 511) 0 =
      some (.bytes bs, 1 + (bs.length + 7) / 8) := by
  unfold EXT_TYPE_FUEL decodeExtValFromMemAux
  dsimp only
  have hreg : (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) &&
      decide (0 < EXT_OUT_MAX_WORDS)) = true := by decide
  change (if (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) &&
              decide (0 < EXT_OUT_MAX_WORDS)) = true then _ else none) = _
  rw [hreg]; simp only [↓reduceIte]
  have hb0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by simp
  rw [hb0, h0]
  have htoN : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [htoN]
  have hchunksLt : 0 + 1 + (bs.length + 7) / 8 ≤ EXT_OUT_MAX_WORDS := by
    have h1024 : EXT_OUT_MAX_WORDS = 1024 := rfl; omega
  simp only [Nat.zero_le, hlen, hchunksLt, decide_true, Bool.and_self, ↓reduceIte, Nat.zero_add]
  let chunks := (bs.length + 7) / 8
  let chunkWs := (List.range chunks).map (fun q => readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q))))
  have hclen : chunkWs.length = chunks := by simp [chunkWs]
  have hunpack : unpackU64ToBytes (BitVec.ofNat 64 bs.length :: chunkWs) = bs := by
    unfold unpackU64ToBytes; dsimp only; rw [htoN]
    apply List.ext_getElem
    · rw [List.length_take, unpackChunksLE_length, hclen]; omega
    · intro k hk1 hk2
      rw [List.getElem_take]
      have hk8 : k < 8 * chunkWs.length := by rw [hclen]; omega
      rw [unpackChunksLE_getElem chunkWs k hk8]
      have hqlt : k / 8 < chunks := by omega
      have hcw : chunkWs[k / 8]'(by rw [hclen]; exact hqlt) =
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + k / 8))) := by
        simp [chunkWs]
      rw [hcw, unpackWordLE_readDword_getElem m _ (k % 8) (by omega)]
      have haddr : OUT_BASE + BitVec.ofNat 64 (8 * (1 + k / 8)) + BitVec.ofNat 64 (k % 8) =
          OUT_BASE + BitVec.ofNat 64 (8 + k) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr]
      have hbk := hbytes k hk2
      unfold readByte at hbk; rw [hbk]
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hpackEq : packChunksLE bs = chunkWs := by
    apply List.ext_getElem
    · rw [packChunksLE_len, hclen]
    · intro q hq1 hq2
      have hq : q < chunks := by rw [hclen] at hq2; exact hq2
      have hcw : chunkWs[q]'hq2 = readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q))) := by
        simp [chunkWs]
      rw [hcw]
      apply BitVec.eq_of_toNat_eq
      rw [packChunksLE_getElem_toNat bs q hq]
      have hbyteAt : ∀ r : Nat, r < 8 →
          (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + BitVec.ofNat 64 r)).toNat =
            byteNatAt bs (8 * q + r) := by
        intro r hr
        have haddr : OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + BitVec.ofNat 64 r =
            OUT_BASE + BitVec.ofNat 64 (8 + (8 * q + r)) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [haddr]
        by_cases hlt : 8 * q + r < bs.length
        · have hb := hbytes (8 * q + r) hlt
          unfold readByte at hb; rw [hb]
          unfold byteNatAt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        · have hb := hpad (8 * q + r) (by omega) (by omega)
          unfold readByte at hb; rw [hb]
          unfold byteNatAt; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : bs.length ≤ 8 * q + r)]
      have h0a : OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) =
          OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + BitVec.ofNat 64 0 := by simp
      have h0b := hbyteAt 0 (by decide); rw [← h0a, Nat.add_zero] at h0b
      have h1b := hbyteAt 1 (by decide); have h2b := hbyteAt 2 (by decide)
      have h3b := hbyteAt 3 (by decide); have h4b := hbyteAt 4 (by decide)
      have h5b := hbyteAt 5 (by decide); have h6b := hbyteAt 6 (by decide)
      have h7b := hbyteAt 7 (by decide)
      have hrd : (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)))).toNat =
          pack8Nat (byteNatAt bs (8 * q)) (byteNatAt bs (8 * q + 1))
                   (byteNatAt bs (8 * q + 2)) (byteNatAt bs (8 * q + 3))
                   (byteNatAt bs (8 * q + 4)) (byteNatAt bs (8 * q + 5))
                   (byteNatAt bs (8 * q + 6)) (byteNatAt bs (8 * q + 7)) := by
        unfold readDword pack8Nat
        have m0 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)))).isLt
        have m1 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 1#64)).isLt
        have m2 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 2#64)).isLt
        have m3 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 3#64)).isLt
        have m4 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 4#64)).isLt
        have m5 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 5#64)).isLt
        have m6 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 6#64)).isLt
        have m7 := (m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + q)) + 7#64)).isLt
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [h0b, h1b, h2b, h3b, h4b, h5b, h6b, h7b]
        omega
      exact hrd.symm
  change (if (packChunksLE (unpackU64ToBytes (BitVec.ofNat 64 bs.length :: chunkWs)) == chunkWs) = true
          then some (ExtVal.bytes (unpackU64ToBytes (BitVec.ofNat 64 bs.length :: chunkWs)), 1 + chunks)
          else none) = _
  rw [hunpack, hpackEq, beq_self_eq_true, if_t rfl]

private theorem decMem_rleRun_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat) (r : Nat × UInt8)
    (hoff : off + 1 < EXT_OUT_MAX_WORDS)
    (hr : r.1 < 256)
    (h1 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)) = BitVec.ofNat 64 r.1)
    (h2 : readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1))) = BitVec.ofNat 64 r.2.toNat) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 2) (.named "RleRun") off =
      some (rleRunVal r, off + 2) := by
  change decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS ((fuel + 1) + 1) (.named "RleRun") off = _
  unfold decodeExtValFromMemAux
  have hreg : decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) = true := by decide
  have hfind : rleRelateSpec.structs.find? (fun s => s.name == "RleRun") =
      some {{ name := "RleRun", isLinear := false, fields := [("run_len", .u8), ("value", .u8)] }} := rfl
  change (if !decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) then none else _) = _
  rw [hreg]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfind]; dsimp only [rleRunVal]
  have h1n : (BitVec.ofNat 64 r.1).toNat = r.1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h2b : r.2.toNat < 256 := r.2.toNat_lt
  have h2n : (BitVec.ofNat 64 r.2.toNat).toNat = r.2.toNat := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have d1 : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 1) .u8 off = some (.u8 r.1, off + 1) := by
    unfold decodeExtValFromMemAux; dsimp only
    change (if (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) && decide (off < EXT_OUT_MAX_WORDS)) = true then _ else none) = _
    rw [hreg, h1, h1n]; simp [show off < EXT_OUT_MAX_WORDS by omega, hr]
  have d2 : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 1) .u8 (off + 1) = some (.u8 r.2.toNat, off + 2) := by
    unfold decodeExtValFromMemAux; dsimp only
    change (if (decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) && decide (off + 1 < EXT_OUT_MAX_WORDS)) = true then _ else none) = _
    rw [hreg, h2, h2n]; simp [hoff, h2b]
  apply Option.map_eq_some_iff.mpr
  refine ⟨([("run_len", .u8 r.1), ("value", .u8 r.2.toNat)], off + 2), ?_, rfl⟩
  clear hfind h1n h2b h2n h1 h2 hr hoff hreg
  generalize decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 1) = f at d1 d2 ⊢
  revert f d1 d2
  refine (fun h => h) (by
    intro f d1 d2
    conv => lhs; whnf
    rw [d1]; dsimp only
    split
    next heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      cases heq
    next fvs fin heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      cases heq
      rfl)

private theorem decodeExtValFromMemAux_runs_gen (fuel : Nat) (m : Word → BitVec 8)
    (runs : List (Nat × UInt8)) (hlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256)
    (h0 : readDword m OUT_BASE = BitVec.ofNat 64 runs.length)
    (hruns : ∀ j (hj : j < runs.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 3) (.array (.named "RleRun") 0 511) 0 =
      some (runsToV3Val runs, 1 + 2 * runs.length) := by
  change decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS ((fuel + 2) + 1) (.array (.named "RleRun") 0 511) 0 = _
  unfold decodeExtValFromMemAux
  dsimp only
  have hreg : decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) = true := by decide
  change (if !decide (RAM_BASE.toNat ≤ OUT_BASE.toNat ∧ OUT_BASE.toNat + 8 * EXT_OUT_MAX_WORDS ≤ SpecBridge.EXT_RAM_END.toNat) then none else _) = _
  rw [hreg]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hb0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by simp
  rw [hb0, h0]
  have htoN : (BitVec.ofNat 64 runs.length).toNat = runs.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [htoN]
  have h0lt : 0 < EXT_OUT_MAX_WORDS := by decide
  simp only [h0lt, Nat.zero_le, hlen, decide_true, Bool.and_self, ↓reduceIte, Nat.zero_add]
  apply Option.map_eq_some_iff.mpr
  refine ⟨(runs.map rleRunVal, 1 + 2 * runs.length), ?_, rfl⟩
  have hoff0 : 1 + 2 * runs.length ≤ EXT_OUT_MAX_WORDS := by
    have h1024 : EXT_OUT_MAX_WORDS = 1024 := rfl; omega
  clear h0 hlen htoN hb0 hreg h0lt
  have hinit : ∀ j (hj : j < runs.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * Nat.succ (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
    intro j hj
    have heq : Nat.succ (1 + 2 * j) = 2 + 2 * j := by omega
    rw [heq]; exact hruns j hj
  clear hruns
  have hstepAll : ∀ (r : Nat × UInt8) (o : Nat), o + 1 < EXT_OUT_MAX_WORDS → r.1 < 256 →
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * o)) = BitVec.ofNat 64 r.1 →
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * Nat.succ o)) = BitVec.ofNat 64 r.2.toNat →
      decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 2) (.named "RleRun") o = some (rleRunVal r, o + 2) :=
    fun r o ho hr h1 h2 => decMem_rleRun_gen fuel m o r ho hr h1 h2
  generalize decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS (fuel + 2) (.named "RleRun") = f at hstepAll ⊢
  revert f hstepAll
  refine (fun h => h) (by
    intro f hstepAll
    generalize (1 : Nat) = off at hinit hoff0 ⊢
    induction runs generalizing off with
    | nil => rfl
    | cons r rest ih =>
      dsimp only [List.length_cons, List.map_cons]
      conv => lhs; whnf
      have hr0 := hinit 0 (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hr0
      have hoffLt : off + 1 < EXT_OUT_MAX_WORDS := by simp only [List.length_cons] at hoff0; omega
      rw [hstepAll r off hoffLt (hrb r (by simp)) hr0.1 hr0.2]
      dsimp only
      have hrest : ∀ j (hj : j < rest.length),
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 2 + 2 * j))) = BitVec.ofNat 64 (rest[j]'hj).1 ∧
          readDword m (OUT_BASE + BitVec.ofNat 64 (8 * Nat.succ (off + 2 + 2 * j))) = BitVec.ofNat 64 (rest[j]'hj).2.toNat := by
        intro j hj
        have hrj := hinit (j + 1) (by simp; omega)
        have e1 : off + 2 + 2 * j = off + 2 * (j + 1) := by omega
        rw [e1]
        simpa [List.getElem_cons_succ] using hrj
      rw [ih (fun x hx => hrb x (by simp [hx])) (off + 2) hrest (by simp only [List.length_cons] at hoff0; omega)]
      dsimp only
      congr 1; congr 1; omega)

private theorem decodeExtValFromMemAux_runs (m : Word → BitVec 8)
    (runs : List (Nat × UInt8)) (hlen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256)
    (h0 : readDword m OUT_BASE = BitVec.ofNat 64 runs.length)
    (hruns : ∀ j (hj : j < runs.length),
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j))) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.array (.named "RleRun") 0 511) 0 =
      some (runsToV3Val runs, 1 + 2 * runs.length) :=
  decodeExtValFromMemAux_runs_gen 29 m runs hlen hrb h0 hruns

private theorem decodeV3RelateOut_rle_enc (s' : MachineState) (runs : List (Nat × UInt8))
    (hx10 : s'.getReg .x10 = 0#64)
    (hd : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE s'.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.array (.named "RleRun") 0 511) 0 =
          some (runsToV3Val runs, 1 + 2 * runs.length)) :
    decodeExtRelateOut rleRelateSpec false s' = some (0#64, some (runsToV3Val runs)) := by
  unfold decodeExtRelateOut
  have he : rleRelateSpec.enums = [] := rfl
  have ht : rleRelateSpec.rhs.ty = .array (.named "RleRun") 0 511 := rfl
  simp only [hx10, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, he, ht]
  rw [hd]; rfl

private theorem decodeV3RelateOut_rle_dec (s' : MachineState) (bs : List UInt8)
    (hx10 : s'.getReg .x10 = 0#64)
    (hd : decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE s'.mem EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.bytes 0 511) 0 =
          some (.bytes bs, 1 + (bs.length + 7) / 8)) :
    decodeExtRelateOut rleRelateSpec true s' = some (0#64, some (.bytes bs)) := by
  unfold decodeExtRelateOut
  have he : rleRelateSpec.enums = [] := rfl
  have ht : rleRelateSpec.lhs.ty = .bytes 0 511 := rfl
  simp only [hx10, beq_self_eq_true, ↓reduceIte, he, ht]
  rw [hd]; rfl

private theorem decodeV3RelateOut_rle_rej (s' : MachineState) (isInv : Bool)
    (hx10 : s'.getReg .x10 = 1#64) :
    decodeExtRelateOut rleRelateSpec isInv s' = some (1#64, none) := by
  unfold decodeExtRelateOut
  rw [hx10]; rfl

private def flattenRunsWords : List (Nat × UInt8) → List Word
  | [] => []
  | (n, b) :: rest => BitVec.ofNat 64 n :: BitVec.ofNat 64 b.toNat :: flattenRunsWords rest

private theorem flattenRunsWords_length (runs : List (Nat × UInt8)) :
    (flattenRunsWords runs).length = 2 * runs.length := by
  induction runs with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨n, b⟩; simp [flattenRunsWords, ih]; omega

private theorem flattenRunsWords_getElem (runs : List (Nat × UInt8)) (j : Nat) (hj : j < runs.length) :
    (flattenRunsWords runs)[2 * j]'(by rw [flattenRunsWords_length]; omega) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
    (flattenRunsWords runs)[2 * j + 1]'(by rw [flattenRunsWords_length]; omega) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
  induction runs generalizing j with
  | nil => cases hj
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    cases j with
    | zero => simp [flattenRunsWords]
    | succ j' =>
      have hj' : j' < tl.length := by simp at hj; omega
      have e1 : 2 * (j' + 1) = (2 * j') + 2 := by omega
      simp only [flattenRunsWords, List.getElem_cons_succ, e1]
      exact ih j' hj'

private theorem encode_runs_eq (runs : List (Nat × UInt8)) :
    encodeExtVal rleRelateSpec.structs [] (.array (.named "RleRun") 0 511) (runsToV3Val runs) =
      BitVec.ofNat 64 runs.length :: flattenRunsWords runs := by
  unfold encodeExtVal EXT_TYPE_FUEL runsToV3Val encodeExtValAux
  have hne : ((0 : Nat) == 511) = false := rfl
  simp only [List.length_map, hne, Bool.false_eq_true, ↓reduceIte]
  congr 1
  induction runs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    simp only [List.map_cons, List.flatten_cons, flattenRunsWords, ← ih]
    rfl

/-! ## 4. RV64IM Execution Proofs: Encode (`cmd = 0`) & Decode (`cmd = 1`) -/

private theorem candidateCostBound_eval (n : Nat) :
    candidateCostBound.eval n = {{ alu := 7 * n + 11, mem := 5 * n + 2, branch := 7 * n + 4, mulDiv := 0 }} := by
  unfold CostBound.eval AxisBound.eval candidateCostBound ceilDiv
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [h10, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
             Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.sub_self]

private theorem rv64_enc_flush (_bs : List UInt8)
    (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) (s : MachineState)
    (haccLen : acc.length < 511)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 28))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 curVal.toNat)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 curCnt)
    (hx29 : s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length))
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 acc.length)
    (hout : ∀ j (hj : j < acc.length),
      readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).1 ∧
      readDword s.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).2.toNat) :
    ∃ s',
      stepN 6 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.cost = s.cost + {{ alu := 2, mem := 3, branch := 1, mulDiv := 0 }} ∧
      let finalRuns := acc ++ [(curCnt, curVal)]
      readDword s'.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
      ∀ j (hj : j < finalRuns.length),
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
  have ha0 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 0#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length)) := by
    rw [add_imm_zero]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  have ha1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 8#12 =
      OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length)) := by
    have hse : BitVec.signExtend 64 8#12 = 8#64 := rfl
    rw [hse, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 28: SD x29, x28, 0
  have h28 : StepMem s (writeDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
      (CODE_BASE + BitVec.ofNat 64 (4 * 29)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s .x29 .x28 0#12 (fetch_at s 28 (.SD .x29 .x28 0#12) hcode hpc rfl (by decide))
      (by rw [hx29, ha0]; exact out_valid_dword (1 + 2 * acc.length) (by omega))
    rw [hx29, hx28, ha0, hpc, pc_inc 28 (by decide)] at hs; exact hs
  rcases h28 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 29: SD x29, x6, 8
  have h29 : StepMem s1 (writeDword s1.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat))
      (CODE_BASE + BitVec.ofNat 64 (4 * 30)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s1 .x29 .x6 8#12 (fetch_at s1 29 (.SD .x29 .x6 8#12) (hcode1.trans hcode) hpc1 rfl (by decide))
      (by rw [hreg1, hx29, ha1]; exact out_valid_dword (2 + 2 * acc.length) (by omega))
    rw [hreg1, hx29, hreg1, hx6, ha1, hpc1, pc_inc 29 (by decide)] at hs; exact hs
  rcases h29 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 30: ADDI x30, x30, 1
  have h30 : StepReg s2 .x30 (BitVec.ofNat 64 (acc.length + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 31)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s2 .x30 .x30 1#12 (fetch_at s2 30 (.ADDI .x30 .x30 1#12) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
    rw [hreg2, hreg1, hx30, hpc2, pc_inc 30 (by decide)] at hs
    have hv : BitVec.ofNat 64 acc.length + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (acc.length + 1) := by
      have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
      rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hv] at hs; exact hs
  rcases h30 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 31: SD x16, x30, 0
  have h31 : StepMem s3 (writeDword s3.mem OUT_BASE (BitVec.ofNat 64 (acc.length + 1)))
      (CODE_BASE + BitVec.ofNat 64 (4 * 32)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hx16_3 : s3.getReg .x16 = OUT_BASE := by
      rw [hreg3, if_f (by decide), hreg2, hreg1, hx16]
    have hx30_3 : s3.getReg .x30 = BitVec.ofNat 64 (acc.length + 1) := by
      rw [hreg3, if_t rfl]
    have hs := step_SD s3 .x16 .x30 0#12 (fetch_at s3 31 (.SD .x16 .x30 0#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
      (by rw [hx16_3, add_imm_zero]; simpa using out_valid_dword 0 (by omega))
    rw [hx16_3, add_imm_zero, hx30_3, hpc3, pc_inc 31 (by decide)] at hs; exact hs
  rcases h31 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  -- 32: ADDI x10, x0, 0
  have h32 : StepReg s4 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 33)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s4 .x10 .x0 0#12 (fetch_at s4 32 (.ADDI .x10 .x0 0#12) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode)))) hpc4 rfl (by decide))
    rw [MachineState.getReg_x0, add_imm_zero, hpc4, pc_inc 32 (by decide)] at hs; exact hs
  rcases h32 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  -- 33: JALR x0, x1, 0
  have h33 : StepPC s5 HALT_ADDR {{ branch := 1 }} := by
    apply mk_step_pc
    have hx1_5 : s5.getReg .x1 = HALT_ADDR := by
      rw [hreg5, if_f (by decide), hreg4, hreg3, if_f (by decide), hreg2, hreg1, hx1]
    have hs := step_JALR s5 .x0 .x1 0#12
      (fetch_at s5 33 (.JALR .x0 .x1 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode))))) hpc5 rfl (by decide))
      (by rw [hx1_5, add_imm_zero]; decide)
    have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_5, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h33 with ⟨s6, hs6, hpc6, _, hmem6, hcost6, hreg6⟩
  have hrun : stepN 6 s = some s6 := by
    rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
        stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_one, hs6]
  have hcost : s6.cost = s.cost + {{ alu := 2, mem := 3, branch := 1, mulDiv := 0 }} := by
    rw [hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]
  have hmemEq : s6.mem = writeDword (writeDword (writeDword s.mem
      (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
      (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat))
      OUT_BASE (BitVec.ofNat 64 (acc.length + 1)) := by
    rw [hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have houtDisj : ∀ a b : Nat, a ≤ 1024 → b ≤ 1024 → a ≠ b →
      (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ 2 ^ 64 ∧
      (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ 2 ^ 64 ∧
      ((OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat ∨
       (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat) := by
    intro a b ha hb hne
    have ho : OUT_BASE.toNat = 0x40004000 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]
    refine ⟨by omega, by omega, ?_⟩
    by_cases h : a < b
    · left; omega
    · right; omega
  refine ⟨s6, hrun, hpc6, by rw [hreg6, hreg5, if_t rfl], hcost, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, hmemEq, readDword_writeDword_same]
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    have hd0 : ∀ k, 1 ≤ k → k ≤ 1024 →
        (OUT_BASE + BitVec.ofNat 64 (8 * 0)).toNat + 8 ≤ 2 ^ 64 ∧
        (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ 2 ^ 64 ∧
        ((OUT_BASE + BitVec.ofNat 64 (8 * 0)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat ∨
         (OUT_BASE + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * 0)).toNat) :=
      fun k hk1 hk2 => houtDisj 0 k (by omega) hk2 (by omega)
    have h0eq : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by simp
    have hj1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    have hj2 : OUT_BASE + BitVec.ofNat 64 (16 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j)) := by
      congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
    rw [hmemEq, hj1, hj2]
    have d0a := hd0 (1 + 2 * j) (by omega) (by omega); rw [h0eq] at d0a
    have d0b := hd0 (2 + 2 * j) (by omega) (by omega); rw [h0eq] at d0b
    rw [readDword_writeDword_disjoint _ _ _ _ d0a.1 d0a.2.1 d0a.2.2,
        readDword_writeDword_disjoint _ _ _ _ d0b.1 d0b.2.1 d0b.2.2]
    by_cases hlt : j < acc.length
    · have d1a := houtDisj (2 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
      have d1b := houtDisj (2 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
      have d2a := houtDisj (1 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
      have d2b := houtDisj (1 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
      rw [readDword_writeDword_disjoint _ _ _ _ d1a.1 d1a.2.1 d1a.2.2,
          readDword_writeDword_disjoint _ _ _ _ d2a.1 d2a.2.1 d2a.2.2,
          readDword_writeDword_disjoint _ _ _ _ d1b.1 d1b.2.1 d1b.2.2,
          readDword_writeDword_disjoint _ _ _ _ d2b.1 d2b.2.1 d2b.2.2]
      rw [← hj1, ← hj2, List.getElem_append_left hlt]
      exact hout j hlt
    · have hjeq : j = acc.length := by omega
      subst hjeq
      have d12 := houtDisj (2 + 2 * acc.length) (1 + 2 * acc.length) (by omega) (by omega) (by omega)
      rw [readDword_writeDword_disjoint _ _ _ _ d12.1 d12.2.1 d12.2.2,
          readDword_writeDword_same, readDword_writeDword_same]
      simp

private theorem rleEncode255Loop_length_ge (curVal : UInt8) (curCnt : Nat)
    (acc : List (Nat × UInt8)) (rem : List UInt8) :
    acc.length + 1 ≤ (rleEncode255Loop curVal curCnt acc rem).length := by
  induction rem generalizing curVal curCnt acc with
  | nil => simp [rleEncode255Loop]
  | cons b rest ih =>
    unfold rleEncode255Loop
    split
    · exact ih curVal (curCnt + 1) acc
    · have h := ih b 1 (acc ++ [(curCnt, curVal)])
      simp only [List.length_append, List.length_singleton] at h
      omega

private theorem rv64_enc_loop (bs : List UInt8) (hlen : bs.length ≤ 1024)
    (rem : List UInt8) :
    ∀ (idx : Nat) (curVal : UInt8) (curCnt : Nat) (acc : List (Nat × UInt8)) (s : MachineState),
      bs.drop idx = rem →
      1 ≤ idx → idx < bs.length →
      1 ≤ curCnt → curCnt ≤ 255 →
      (rleEncode255Loop curVal curCnt acc rem).length ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + idx) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) →
      s.getReg .x6 = BitVec.ofNat 64 curVal.toNat →
      s.getReg .x28 = BitVec.ofNat 64 curCnt →
      s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) →
      s.getReg .x30 = BitVec.ofNat 64 acc.length →
      s.getReg .x31 = 255#64 →
      (∀ k (hk : k < bs.length), readByte s.mem (IN_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec) →
      (∀ j (hj : j < acc.length),
        readDword s.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).1 ∧
        readDword s.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (acc[j]'hj).2.toNat) →
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 0#64 ∧
        s'.cost.le (s.cost + {{ alu := 5 * rem.length + 2, mem := 3 * rem.length + 3, branch := 4 * rem.length + 1, mulDiv := 0 }}) ∧
        let finalRuns := rleEncode255Loop curVal curCnt acc rem
        readDword s'.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
        ∀ j (hj : j < finalRuns.length),
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
          readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
  induction rem with
  | nil =>
    intro idx _ _ _ _ hdrop _ hlt
    have hlen0 : (bs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen0; omega
  | cons b rest ih =>
    intro idx curVal curCnt acc s hdrop hidx1 hidxLt hcnt1 hcnt255 hfinalLe
      hcode hpc hx1 hx16 hx7 hx11 hx6 hx28 hx29 hx30 hx31 hinMem houtMem
    have hbEq : bs[idx]'hidxLt = b := by
      have h1 : bs.drop idx = (bs[idx]'hidxLt) :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).1
    have hdropRest : bs.drop (idx + 1) = rest := by
      have h1 : bs.drop idx = (bs[idx]'hidxLt) :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).2
    have hrestLen : rest.length = bs.length - (idx + 1) := by
      rw [← hdropRest, List.length_drop]
    -- 15: LBU x13, x7, 0
    have h15 : StepReg s .x13 (BitVec.ofNat 64 b.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 16)) {{ mem := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_LBU s .x13 .x7 0#12 (fetch_at s 15 (.LBU .x13 .x7 0#12) hcode hpc rfl (by decide))
        (by rw [hx7, add_imm_zero]; exact in_valid_byte (8 + idx) (by omega))
      rw [hx7, add_imm_zero, hinMem idx hidxLt, hbEq, hpc, pc_inc 15 (by decide)] at hs
      have hze : BitVec.zeroExtend 64 b.toBitVec = BitVec.ofNat 64 b.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hze] at hs; exact hs
    rcases h15 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- Common helper: finish from PC 26 (`enc_next`)
    have finish_from_26 : ∀ (sN : MachineState) (curVal' : UInt8) (curCnt' : Nat) (acc' : List (Nat × UInt8)),
        1 ≤ curCnt' → curCnt' ≤ 255 →
        (rleEncode255Loop curVal' curCnt' acc' rest).length ≤ 511 →
        rleEncode255Loop curVal curCnt acc (b :: rest) = rleEncode255Loop curVal' curCnt' acc' rest →
        sN.code = loadWords CODE_BASE candidateWords →
        sN.pc = CODE_BASE + BitVec.ofNat 64 (4 * 26) →
        sN.getReg .x1 = HALT_ADDR →
        sN.getReg .x16 = OUT_BASE →
        sN.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + idx) →
        sN.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) →
        sN.getReg .x6 = BitVec.ofNat 64 curVal'.toNat →
        sN.getReg .x28 = BitVec.ofNat 64 curCnt' →
        sN.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc'.length) →
        sN.getReg .x30 = BitVec.ofNat 64 acc'.length →
        sN.getReg .x31 = 255#64 →
        (∀ k (hk : k < bs.length), readByte sN.mem (IN_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec) →
        (∀ j (hj : j < acc'.length),
          readDword sN.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (acc'[j]'hj).1 ∧
          readDword sN.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (acc'[j]'hj).2.toNat) →
        ∃ stepsN sFin,
          stepN stepsN sN = some sFin ∧
          sFin.pc = HALT_ADDR ∧
          sFin.getReg .x10 = 0#64 ∧
          sFin.cost.le (sN.cost + {{ alu := 5 * rest.length + 3, mem := 3 * rest.length + 3, branch := 4 * rest.length + 2, mulDiv := 0 }}) ∧
          let finalRuns := rleEncode255Loop curVal curCnt acc (b :: rest)
          readDword sFin.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
          ∀ j (hj : j < finalRuns.length),
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
      intro sN curVal' curCnt' acc' hc1' hc255' hfl' hloopEq hcodeN hpcN hx1N hx16N hx7N hx11N hx6N hx28N hx29N hx30N hx31N hinN houtN
      -- 26: ADDI x7, x7, 1
      have h26 : StepReg sN .x7 (IN_BASE + BitVec.ofNat 64 (8 + (idx + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 27)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI sN .x7 .x7 1#12 (fetch_at sN 26 (.ADDI .x7 .x7 1#12) hcodeN hpcN rfl (by decide))
        rw [hx7N, hpcN, pc_inc 26 (by decide)] at hs
        have hv : IN_BASE + BitVec.ofNat 64 (8 + idx) + BitVec.signExtend 64 1#12 = IN_BASE + BitVec.ofNat 64 (8 + (idx + 1)) := by
          have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
          rw [h1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h26 with ⟨sA, hsA, hpcA, hcodeA, hmemA, hcostA, hregA⟩
      -- 27: BLTU x7, x11, enc_loop(15) -> delta = -48
      have hx7A : sA.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + (idx + 1)) := by rw [hregA, if_t rfl]
      have hx11A : sA.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) := by rw [hregA, if_f (by decide), hx11N]
      have hult : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + (idx + 1))) (IN_BASE + BitVec.ofNat 64 (8 + bs.length)) =
          decide (idx + 1 < bs.length) := by
        unfold BitVec.ult
        have hi : IN_BASE.toNat = 0x40000000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]
        apply decide_eq_decide.mpr; omega
      by_cases hmore : idx + 1 < bs.length
      · have h27 : StepPC sA (CODE_BASE + BitVec.ofNat 64 (4 * 15)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_BLTU sA .x7 .x11 (BitVec.ofInt 13 (-48))
            (fetch_at sA 27 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-48))) (hcodeA.trans hcodeN) hpcA rfl (by decide))
            (by decide) (fun _ => by rw [hpcA]; decide)
          rw [hx7A, hx11A, hult, if_t (by simp [hmore]), hpcA] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 27) + BitVec.signExtend 64 (BitVec.ofInt 13 (-48)) =
              CODE_BASE + BitVec.ofNat 64 (4 * 15) := by decide
          rw [hdst] at hs; exact hs
        rcases h27 with ⟨sB, hsB, hpcB, hcodeB, hmemB, hcostB, hregB⟩
        obtain ⟨kSub, sFin, hrunSub, hpcFin, hx10Fin, hcostSub, hlenFin, hrunsFin⟩ :=
          ih (idx + 1) curVal' curCnt' acc' sB hdropRest (by omega) hmore hc1' hc255' hfl'
            (hcodeB.trans (hcodeA.trans hcodeN)) hpcB
            (by rw [hregB, hregA, if_f (by decide), hx1N])
            (by rw [hregB, hregA, if_f (by decide), hx16N])
            (by rw [hregB, hx7A])
            (by rw [hregB, hx11A])
            (by rw [hregB, hregA, if_f (by decide), hx6N])
            (by rw [hregB, hregA, if_f (by decide), hx28N])
            (by rw [hregB, hregA, if_f (by decide), hx29N])
            (by rw [hregB, hregA, if_f (by decide), hx30N])
            (by rw [hregB, hregA, if_f (by decide), hx31N])
            (by rw [hmemB, hmemA]; exact hinN)
            (by rw [hmemB, hmemA]; exact houtN)
        refine ⟨kSub + 2, sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_⟩
        · rw [show kSub + 2 = (kSub + 1) + 1 by omega, stepN_cons _ _ _ hsA, stepN_cons _ _ _ hsB]; exact hrunSub
        · rw [hcostB, hcostA] at hcostSub
          refine ⟨by have := hcostSub.1; simp at this ⊢; omega,
                  by have := hcostSub.2.1; simp at this ⊢; omega,
                  by have := hcostSub.2.2.1; simp at this ⊢; omega,
                  by have := hcostSub.2.2.2; simp at this ⊢; omega⟩
        · rw [hloopEq]; exact hlenFin
        · rw [hloopEq]; exact hrunsFin
      · -- rest = [] -> fall through to PC 28 (enc_flush)
        have hrestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrestNil
        have h27 : StepPC sA (CODE_BASE + BitVec.ofNat 64 (4 * 28)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_BLTU sA .x7 .x11 (BitVec.ofInt 13 (-48))
            (fetch_at sA 27 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-48))) (hcodeA.trans hcodeN) hpcA rfl (by decide))
            (by decide) (fun h => by rw [hx7A, hx11A, hult] at h; simp [hmore] at h)
          rw [hx7A, hx11A, hult, if_f (by simp [hmore]), hpcA, pc_inc 27 (by decide)] at hs
          exact hs
        rcases h27 with ⟨sB, hsB, hpcB, hcodeB, hmemB, hcostB, hregB⟩
        have haccLt : acc'.length < 511 := by
          simp only [rleEncode255Loop, List.length_append, List.length_singleton] at hfl'; omega
        obtain ⟨sFin, hrunF, hpcFin, hx10Fin, hcostF, hlenFin, hrunsFin⟩ :=
          rv64_enc_flush bs curVal' curCnt' acc' sB haccLt
            (hcodeB.trans (hcodeA.trans hcodeN)) hpcB
            (by rw [hregB, hregA, if_f (by decide), hx1N])
            (by rw [hregB, hregA, if_f (by decide), hx16N])
            (by rw [hregB, hregA, if_f (by decide), hx6N])
            (by rw [hregB, hregA, if_f (by decide), hx28N])
            (by rw [hregB, hregA, if_f (by decide), hx29N])
            (by rw [hregB, hregA, if_f (by decide), hx30N])
            (by rw [hmemB, hmemA]; exact houtN)
        refine ⟨8, sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_⟩
        · rw [show (8 : Nat) = 7 + 1 by rfl, stepN_cons _ _ _ hsA, stepN_cons _ _ _ hsB]; exact hrunF
        · rw [hcostF, hcostB, hcostA]
          refine ⟨by simp only [CostVec.add_alu, List.length_nil]; omega,
                  by simp only [CostVec.add_mem, List.length_nil]; omega,
                  by simp only [CostVec.add_branch, List.length_nil]; omega,
                  by simp only [CostVec.add_mulDiv, List.length_nil]; omega⟩
        · rw [hloopEq]; exact hlenFin
        · rw [hloopEq]; exact hrunsFin
    -- Helper for emit block (PC 20..25 -> PC 26)
    have run_emit_20 : ∀ (sE : MachineState),
        (b == curVal && decide (curCnt < 255)) = false →
        sE.code = loadWords CODE_BASE candidateWords →
        sE.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) →
        sE.mem = s.mem →
        sE.getReg .x1 = HALT_ADDR → sE.getReg .x16 = OUT_BASE →
        sE.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + idx) →
        sE.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + bs.length) →
        sE.getReg .x6 = BitVec.ofNat 64 curVal.toNat →
        sE.getReg .x13 = BitVec.ofNat 64 b.toNat →
        sE.getReg .x28 = BitVec.ofNat 64 curCnt →
        sE.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) →
        sE.getReg .x30 = BitVec.ofNat 64 acc.length →
        sE.getReg .x31 = 255#64 →
        ∃ stepsE sFin,
          stepN stepsE sE = some sFin ∧ sFin.pc = HALT_ADDR ∧ sFin.getReg .x10 = 0#64 ∧
          sFin.cost.le (sE.cost + {{ alu := 5 * rest.length + 7, mem := 3 * rest.length + 5, branch := 4 * rest.length + 2, mulDiv := 0 }}) ∧
          let finalRuns := rleEncode255Loop curVal curCnt acc (b :: rest)
          readDword sFin.mem OUT_BASE = BitVec.ofNat 64 finalRuns.length ∧
          ∀ j (hj : j < finalRuns.length),
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).1 ∧
            readDword sFin.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (finalRuns[j]'hj).2.toNat := by
      intro sE hcondF hcodeE hpcE hmemE hx1E hx16E hx7E hx11E hx6E hx13E hx28E hx29E hx30E hx31E
      have hloopStep : rleEncode255Loop curVal curCnt acc (b :: rest) =
          rleEncode255Loop b 1 (acc ++ [(curCnt, curVal)]) rest := by
        change (if (b == curVal && decide (curCnt < 255)) = true then
          rleEncode255Loop curVal (curCnt + 1) acc rest
        else
          rleEncode255Loop b 1 (acc ++ [(curCnt, curVal)]) rest) = _
        simp [hcondF]
      have haccLt : acc.length < 511 := by
        have h1 := rleEncode255Loop_length_ge b 1 (acc ++ [(curCnt, curVal)]) rest
        rw [← hloopStep] at h1; simp only [List.length_append, List.length_singleton] at h1; omega
      have ha0 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 0#12 =
          OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length)) := by
        rw [add_imm_zero]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      have ha1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 8#12 =
          OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length)) := by
        have hse : BitVec.signExtend 64 8#12 = 8#64 := rfl
        rw [hse, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      -- 20: SD x29, x28, 0
      have h20 : StepMem sE (writeDword sE.mem (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
          (CODE_BASE + BitVec.ofNat 64 (4 * 21)) {{ mem := 1 }} := by
        apply mk_step_mem
        have hs := step_SD sE .x29 .x28 0#12 (fetch_at sE 20 (.SD .x29 .x28 0#12) hcodeE hpcE rfl (by decide))
          (by rw [hx29E, ha0]; exact out_valid_dword (1 + 2 * acc.length) (by omega))
        rw [hx29E, hx28E, ha0, hpcE, pc_inc 20 (by decide)] at hs; exact hs
      rcases h20 with ⟨e1, he1, hpce1, hcodee1, hmeme1, hcoste1, hrege1⟩
      -- 21: SD x29, x6, 8
      have h21 : StepMem e1 (writeDword e1.mem (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat))
          (CODE_BASE + BitVec.ofNat 64 (4 * 22)) {{ mem := 1 }} := by
        apply mk_step_mem
        have hs := step_SD e1 .x29 .x6 8#12 (fetch_at e1 21 (.SD .x29 .x6 8#12) (hcodee1.trans hcodeE) hpce1 rfl (by decide))
          (by rw [hrege1, hx29E, ha1]; exact out_valid_dword (2 + 2 * acc.length) (by omega))
        rw [hrege1, hx29E, hrege1, hx6E, ha1, hpce1, pc_inc 21 (by decide)] at hs; exact hs
      rcases h21 with ⟨e2, he2, hpce2, hcodee2, hmeme2, hcoste2, hrege2⟩
      -- 22: ADDI x29, x29, 16
      have h22 : StepReg e2 .x29 (OUT_BASE + BitVec.ofNat 64 (8 + 16 * (acc.length + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 23)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e2 .x29 .x29 16#12 (fetch_at e2 22 (.ADDI .x29 .x29 16#12) (hcodee2.trans (hcodee1.trans hcodeE)) hpce2 rfl (by decide))
        rw [hrege2, hrege1, hx29E, hpce2, pc_inc 22 (by decide)] at hs
        have hv : OUT_BASE + BitVec.ofNat 64 (8 + 16 * acc.length) + BitVec.signExtend 64 16#12 =
            OUT_BASE + BitVec.ofNat 64 (8 + 16 * (acc.length + 1)) := by
          have h16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
          rw [h16, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h22 with ⟨e3, he3, hpce3, hcodee3, hmeme3, hcoste3, hrege3⟩
      -- 23: ADDI x30, x30, 1
      have h23 : StepReg e3 .x30 (BitVec.ofNat 64 (acc.length + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 24)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e3 .x30 .x30 1#12 (fetch_at e3 23 (.ADDI .x30 .x30 1#12) (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE))) hpce3 rfl (by decide))
        rw [hrege3, if_f (by decide), hrege2, hrege1, hx30E, hpce3, pc_inc 23 (by decide)] at hs
        have hv : BitVec.ofNat 64 acc.length + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (acc.length + 1) := by
          have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
          rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h23 with ⟨e4, he4, hpce4, hcodee4, hmeme4, hcoste4, hrege4⟩
      -- 24: ADDI x6, x13, 0
      have h24 : StepReg e4 .x6 (BitVec.ofNat 64 b.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 25)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e4 .x6 .x13 0#12 (fetch_at e4 24 (.ADDI .x6 .x13 0#12) (hcodee4.trans (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE)))) hpce4 rfl (by decide))
        rw [hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx13E, add_imm_zero, hpce4, pc_inc 24 (by decide)] at hs
        exact hs
      rcases h24 with ⟨e5, he5, hpce5, hcodee5, hmeme5, hcoste5, hrege5⟩
      -- 25: ADDI x28, x0, 1
      have h25 : StepReg e5 .x28 (BitVec.ofNat 64 1) (CODE_BASE + BitVec.ofNat 64 (4 * 26)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI e5 .x28 .x0 1#12 (fetch_at e5 25 (.ADDI .x28 .x0 1#12) (hcodee5.trans (hcodee4.trans (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE))))) hpce5 rfl (by decide))
        rw [MachineState.getReg_x0, hpce5, pc_inc 25 (by decide)] at hs
        have h1 : 0#64 + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
        rw [h1] at hs; exact hs
      rcases h25 with ⟨e6, he6, hpce6, hcodee6, hmeme6, hcoste6, hrege6⟩
      have hmemE6 : e6.mem = writeDword (writeDword s.mem
          (OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * acc.length))) (BitVec.ofNat 64 curCnt))
          (OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * acc.length))) (BitVec.ofNat 64 curVal.toNat) := by
        rw [hmeme6, hmeme5, hmeme4, hmeme3, hmeme2, hmeme1, hmemE]
      have hinE6 : ∀ k (hk : k < bs.length), readByte e6.mem (IN_BASE + BitVec.ofNat 64 (8 + k)) = (bs[k]'hk).toBitVec := by
        intro k hk
        rw [hmemE6]
        unfold readByte
        have hi : IN_BASE.toNat = 0x40000000 := rfl
        have ho : OUT_BASE.toNat = 0x40004000 := rfl
        have hd : ∀ off ≤ 1024, ∀ m0 v0,
            writeDword m0 (OUT_BASE + BitVec.ofNat 64 (8 * off)) v0 (IN_BASE + BitVec.ofNat 64 (8 + k)) =
              m0 (IN_BASE + BitVec.ofNat 64 (8 + k)) := by
          intro off hoff m0 v0
          have hne : ∀ t : Nat, t < 8 → IN_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 * off) + BitVec.ofNat 64 t := by
            intro t ht heq
            have hn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho] at hn; omega
          have h0 : IN_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 * off) := by
            intro heq; have hn := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho] at hn; omega
          simp only [writeDword, writeByte, h0, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
                     hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), ↓reduceIte]
        rw [hd (2 + 2 * acc.length) (by omega), hd (1 + 2 * acc.length) (by omega)]
        exact hinMem k hk
      have houtE6 : ∀ j (hj : j < (acc ++ [(curCnt, curVal)]).length),
          readDword e6.mem (OUT_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 ((acc ++ [(curCnt, curVal)])[j]'hj).1 ∧
          readDword e6.mem (OUT_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 ((acc ++ [(curCnt, curVal)])[j]'hj).2.toNat := by
        intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        have houtDisj : ∀ a b : Nat, a ≤ 1024 → b ≤ 1024 → a ≠ b →
            (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ 2 ^ 64 ∧
            (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ 2 ^ 64 ∧
            ((OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat ∨
             (OUT_BASE + BitVec.ofNat 64 (8 * b)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * a)).toNat) := by
          intro a b ha hb hne
          have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]
          refine ⟨by omega, by omega, ?_⟩
          by_cases h : a < b
          · left; omega
          · right; omega
        have hj1 : OUT_BASE + BitVec.ofNat 64 (8 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (1 + 2 * j)) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        have hj2 : OUT_BASE + BitVec.ofNat 64 (16 + 16 * j) = OUT_BASE + BitVec.ofNat 64 (8 * (2 + 2 * j)) := by
          congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
        rw [hmemE6, hj1, hj2]
        by_cases hlt : j < acc.length
        · have d1a := houtDisj (2 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
          have d1b := houtDisj (2 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
          have d2a := houtDisj (1 + 2 * acc.length) (1 + 2 * j) (by omega) (by omega) (by omega)
          have d2b := houtDisj (1 + 2 * acc.length) (2 + 2 * j) (by omega) (by omega) (by omega)
          rw [readDword_writeDword_disjoint _ _ _ _ d1a.1 d1a.2.1 d1a.2.2,
              readDword_writeDword_disjoint _ _ _ _ d2a.1 d2a.2.1 d2a.2.2,
              readDword_writeDword_disjoint _ _ _ _ d1b.1 d1b.2.1 d1b.2.2,
              readDword_writeDword_disjoint _ _ _ _ d2b.1 d2b.2.1 d2b.2.2,
              ← hj1, ← hj2, List.getElem_append_left hlt]
          exact houtMem j hlt
        · have hjeq : j = acc.length := by omega
          subst hjeq
          have d12 := houtDisj (2 + 2 * acc.length) (1 + 2 * acc.length) (by omega) (by omega) (by omega)
          rw [readDword_writeDword_disjoint _ _ _ _ d12.1 d12.2.1 d12.2.2,
              readDword_writeDword_same, readDword_writeDword_same]
          simp
      obtain ⟨kN, sFin, hrunN, hpcFin, hx10Fin, hcostN, hlenFin, hrunsFin⟩ :=
        finish_from_26 e6 b 1 (acc ++ [(curCnt, curVal)]) (by decide) (by decide)
          (by rw [← hloopStep]; exact hfinalLe) hloopStep
          (hcodee6.trans (hcodee5.trans (hcodee4.trans (hcodee3.trans (hcodee2.trans (hcodee1.trans hcodeE))))))
          hpce6
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx1E])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx16E])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx7E])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx11E])
          (by rw [hrege6, if_f (by decide), hrege5, if_t rfl])
          (by rw [hrege6, if_t rfl])
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_t rfl]; simp)
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_t rfl]; simp)
          (by rw [hrege6, if_f (by decide), hrege5, if_f (by decide), hrege4, if_f (by decide), hrege3, if_f (by decide), hrege2, hrege1, hx31E])
          hinE6 houtE6
      refine ⟨kN + 6, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
      · rw [show kN + 6 = (((((kN + 1) + 1) + 1) + 1) + 1) + 1 by omega,
            stepN_cons _ _ _ he1, stepN_cons _ _ _ he2, stepN_cons _ _ _ he3,
            stepN_cons _ _ _ he4, stepN_cons _ _ _ he5, stepN_cons _ _ _ he6]
        exact hrunN
      · rw [hcoste6, hcoste5, hcoste4, hcoste3, hcoste2, hcoste1] at hcostN
        refine ⟨by have := hcostN.1; simp at this ⊢; omega,
                by have := hcostN.2.1; simp at this ⊢; omega,
                by have := hcostN.2.2.1; simp at this ⊢; omega,
                by have := hcostN.2.2.2; simp at this ⊢; omega⟩
    -- 16: BNE x13, x6, enc_emit(20) (delta = +16)
    have hx13_1 : s1.getReg .x13 = BitVec.ofNat 64 b.toNat := by rw [hreg1, if_t rfl]
    have hx6_1 : s1.getReg .x6 = BitVec.ofNat 64 curVal.toNat := by rw [hreg1, if_f (by decide), hx6]
    by_cases hbeq : b = curVal
    · subst hbeq
      have h16 : StepPC s1 (CODE_BASE + BitVec.ofNat 64 (4 * 17)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BNE s1 .x13 .x6 16#13
          (fetch_at s1 16 (.BNE .x13 .x6 16#13) (hcode1.trans hcode) hpc1 rfl (by decide))
          (by decide) (fun h => by rw [hx13_1, hx6_1] at h; simp at h)
        rw [hx13_1, hx6_1, bne_self_eq_false, if_f (by decide), hpc1, pc_inc 16 (by decide)] at hs
        exact hs
      rcases h16 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
      -- 17: BEQ x28, x31, enc_emit(20) (delta = +12)
      have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 curCnt := by rw [hreg2, hreg1, if_f (by decide), hx28]
      have hx31_2 : s2.getReg .x31 = 255#64 := by rw [hreg2, hreg1, if_f (by decide), hx31]
      by_cases hfull : curCnt = 255
      · have h17 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 20)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_BEQ s2 .x28 .x31 12#13
            (fetch_at s2 17 (.BEQ .x28 .x31 12#13) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
            (by decide) (fun _ => by rw [hpc2]; decide)
          rw [hx28_2, hx31_2, hfull] at hs
          have heq255 : (BitVec.ofNat 64 255 == 255#64) = true := rfl
          rw [heq255, if_t rfl, hpc2] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 17) + BitVec.signExtend 64 12#13 =
              CODE_BASE + BitVec.ofNat 64 (4 * 20) := by decide
          rw [hdst] at hs; exact hs
        rcases h17 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
        obtain ⟨kE, sFin, hrunE, hpcFin, hx10Fin, hcostE, hlenFin, hrunsFin⟩ :=
          run_emit_20 s3 (by simp [hfull]) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3
            (hmem3.trans (hmem2.trans hmem1))
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx1])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx16])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx7])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx11])
            (by rw [hreg3, hreg2, hx6_1])
            (by rw [hreg3, hreg2, hx13_1])
            (by rw [hreg3, hx28_2])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx29])
            (by rw [hreg3, hreg2, hreg1, if_f (by decide), hx30])
            (by rw [hreg3, hx31_2])
        refine ⟨kE + 3, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
        · rw [show kE + 3 = ((kE + 1) + 1) + 1 by omega, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3]
          exact hrunE
        · rw [hcost3, hcost2, hcost1] at hcostE
          simp only [List.length_cons]
          refine ⟨by have := hcostE.1; simp at this ⊢; omega,
                  by have := hcostE.2.1; simp at this ⊢; omega,
                  by have := hcostE.2.2.1; simp at this ⊢; omega,
                  by have := hcostE.2.2.2; simp at this ⊢; omega⟩
      · -- Extend current run: 17 (not taken), 18 (curCnt += 1), 19 (JAL 26)
        have hlt255 : curCnt < 255 := by omega
        have hne255 : (BitVec.ofNat 64 curCnt == 255#64) = false := by
          apply beq_false_of_ne; intro h
          have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
        have h17 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 18)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_BEQ s2 .x28 .x31 12#13
            (fetch_at s2 17 (.BEQ .x28 .x31 12#13) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
            (by decide) (fun h => by rw [hx28_2, hx31_2, hne255] at h; cases h)
          rw [hx28_2, hx31_2, hne255, if_f (by decide), hpc2, pc_inc 17 (by decide)] at hs
          exact hs
        rcases h17 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
        -- 18: ADDI x28, x28, 1
        have h18 : StepReg s3 .x28 (BitVec.ofNat 64 (curCnt + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 19)) {{ alu := 1 }} := by
          apply mk_step_reg (by decide)
          have hs := step_ADDI s3 .x28 .x28 1#12 (fetch_at s3 18 (.ADDI .x28 .x28 1#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
          rw [hreg3, hx28_2, hpc3, pc_inc 18 (by decide)] at hs
          have hv : BitVec.ofNat 64 curCnt + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 (curCnt + 1) := by
            have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
            rw [h1]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hv] at hs; exact hs
        rcases h18 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
        -- 19: JAL x0, enc_next(26) (delta = +28)
        have h19 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 26)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_JAL s4 .x0 28#21
            (fetch_at s4 19 (.JAL .x0 28#21) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode)))) hpc4 rfl (by decide))
            (by decide) (by rw [hpc4]; decide)
          rw [MachineState.setReg_x0, hpc4] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 19) + BitVec.signExtend 64 28#21 =
              CODE_BASE + BitVec.ofNat 64 (4 * 26) := by decide
          rw [hdst] at hs; exact hs
        rcases h19 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
        have hloopStep : rleEncode255Loop b curCnt acc (b :: rest) =
            rleEncode255Loop b (curCnt + 1) acc rest := by
          change (if (b == b && decide (curCnt < 255)) = true then
            rleEncode255Loop b (curCnt + 1) acc rest
          else
            rleEncode255Loop b 1 (acc ++ [(curCnt, b)]) rest) = _
          simp [hlt255]
        obtain ⟨kN, sFin, hrunN, hpcFin, hx10Fin, hcostN, hlenFin, hrunsFin⟩ :=
          finish_from_26 s5 b (curCnt + 1) acc (by omega) (by omega)
            (by rw [← hloopStep]; exact hfinalLe) hloopStep
            (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode))))) hpc5
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx1])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx16])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx7])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx11])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hx6_1])
            (by rw [hreg5, hreg4, if_t rfl])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx29])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, hreg1, if_f (by decide), hx30])
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hx31_2])
            (by rw [hmem5, hmem4, hmem3, hmem2, hmem1]; exact hinMem)
            (by rw [hmem5, hmem4, hmem3, hmem2, hmem1]; exact houtMem)
        refine ⟨kN + 5, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
        · rw [show kN + 5 = ((((kN + 1) + 1) + 1) + 1) + 1 by omega,
              stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
              stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5]
          exact hrunN
        · rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostN
          simp only [List.length_cons]
          refine ⟨by have := hcostN.1; simp at this ⊢; omega,
                  by have := hcostN.2.1; simp at this ⊢; omega,
                  by have := hcostN.2.2.1; simp at this ⊢; omega,
                  by have := hcostN.2.2.2; simp at this ⊢; omega⟩
    · -- b ≠ curVal -> BNE taken directly to PC 20
      have hneW : (BitVec.ofNat 64 b.toNat != BitVec.ofNat 64 curVal.toNat) = true := by
        simp only [bne_iff_ne]
        intro heq
        apply hbeq; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        have hn := congrArg BitVec.toNat heq
        have hb1 := b.toNat_lt; have hb2 := curVal.toNat_lt
        simp only [BitVec.toNat_ofNat] at hn
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hn; exact hn
      have h16 : StepPC s1 (CODE_BASE + BitVec.ofNat 64 (4 * 20)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BNE s1 .x13 .x6 16#13
          (fetch_at s1 16 (.BNE .x13 .x6 16#13) (hcode1.trans hcode) hpc1 rfl (by decide))
          (by decide) (fun _ => by rw [hpc1]; decide)
        rw [hx13_1, hx6_1, hneW, if_t rfl, hpc1] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 16) + BitVec.signExtend 64 16#13 =
            CODE_BASE + BitVec.ofNat 64 (4 * 20) := by decide
        rw [hdst] at hs; exact hs
      rcases h16 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
      have hbqF : (b == curVal) = false := beq_false_of_ne hbeq
      obtain ⟨kE, sFin, hrunE, hpcFin, hx10Fin, hcostE, hlenFin, hrunsFin⟩ :=
        run_emit_20 s2 (by simp [hbqF]) (hcode2.trans (hcode1.trans hcode)) hpc2
          (hmem2.trans hmem1)
          (by rw [hreg2, hreg1, if_f (by decide), hx1])
          (by rw [hreg2, hreg1, if_f (by decide), hx16])
          (by rw [hreg2, hreg1, if_f (by decide), hx7])
          (by rw [hreg2, hreg1, if_f (by decide), hx11])
          (by rw [hreg2, hreg1, if_f (by decide), hx6])
          (by rw [hreg2, hreg1, if_t rfl])
          (by rw [hreg2, hreg1, if_f (by decide), hx28])
          (by rw [hreg2, hreg1, if_f (by decide), hx29])
          (by rw [hreg2, hreg1, if_f (by decide), hx30])
          (by rw [hreg2, hreg1, if_f (by decide), hx31])
      refine ⟨kE + 2, sFin, ?_, hpcFin, hx10Fin, ?_, hlenFin, hrunsFin⟩
      · rw [show kE + 2 = (kE + 1) + 1 by omega, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2]
        exact hrunE
      · rw [hcost2, hcost1] at hcostE
        simp only [List.length_cons]
        refine ⟨by have := hcostE.1; simp at this ⊢; omega,
                by have := hcostE.2.1; simp at this ⊢; omega,
                by have := hcostE.2.2.1; simp at this ⊢; omega,
                by have := hcostE.2.2.2; simp at this ⊢; omega⟩

private theorem rv64_encode_exec (bs : List UInt8) (runs : List (Nat × UInt8))
    (hlen : bs.length ≤ 511) (hrunsLen : runs.length ≤ 511)
    (hrb : ∀ r ∈ runs, r.1 < 256) (henc : rleEncode255 bs = runs) :
    ∃ steps s',
      stepN steps (initExtRelateState rleRelateSpec candidateWords false (.bytes bs)) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (max bs.length runs.length)) ∧
      decodeExtRelateOut rleRelateSpec false s' = some (0#64, some (runsToV3Val runs)) := by
  let s0 := initExtRelateState rleRelateSpec candidateWords false (.bytes bs)
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by change CODE_BASE = CODE_BASE + 0#64; simp
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx12_0 : s0.getReg .x12 = 0#64 := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE (packBytesToU64 bs) := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hlenRd : readDword s0.mem IN_BASE = BitVec.ofNat 64 bs.length := by
    rw [hmem0]
    have h0 := readDword_initMemWords IN_BASE (packBytesToU64 bs) 0 (by simp [packBytesToU64]) (by
      unfold packBytesToU64; simp only [List.length_cons, packChunksLE_len]; omega)
    simpa [packBytesToU64] using h0
  -- 0: BNE x12, x0, decode_entry(34) -> not taken since x12 == 0
  have h0 : StepPC s0 (CODE_BASE + BitVec.ofNat 64 (4 * 1)) {{ branch := 1 }} := by
    apply mk_step_pc
    have hs := step_BNE s0 .x12 .x0 136#13
      (fetch_at s0 0 (.BNE .x12 .x0 136#13) hcode0 hpc0 rfl (by decide))
      (by decide) (fun h => by rw [hx12_0, MachineState.getReg_x0] at h; simp at h)
    rw [hx12_0, MachineState.getReg_x0, bne_self_eq_false, if_f (by decide), hpc0, pc_inc 0 (by decide)] at hs
    exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 1: LD x5, x10, 0
  have h1 : StepReg s1 .x5 (BitVec.ofNat 64 bs.length) (CODE_BASE + BitVec.ofNat 64 (4 * 2)) {{ mem := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_LD s1 .x5 .x10 0#12
      (fetch_at s1 1 (.LD .x5 .x10 0#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hreg1, hx10_0, add_imm_zero]; simpa using in_valid_dword 0 (by omega))
    rw [hreg1, hx10_0, add_imm_zero, hmem1, hlenRd, hpc1, pc_inc 1 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  cases bs with
  | nil =>
    have hrunsNil : runs = [] := by simpa [rleEncode255] using henc.symm
    subst hrunsNil
    -- 2: BNE x5, x0, enc_nonempty(6) -> not taken
    have h2 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 3)) {{ branch := 1 }} := by
      apply mk_step_pc
      have hs := step_BNE s2 .x5 .x0 16#13
        (fetch_at s2 2 (.BNE .x5 .x0 16#13) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
        (by decide) (fun h => by rw [hreg2, if_t rfl, MachineState.getReg_x0] at h; simp at h)
      rw [hreg2, if_t rfl, MachineState.getReg_x0] at hs
      have hb0 : (BitVec.ofNat 64 ([] : List UInt8).length != 0#64) = false := rfl
      rw [hb0, if_f (by decide), hpc2, pc_inc 2 (by decide)] at hs; exact hs
    rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    -- 3: SD x16, x0, 0
    have h3 : StepMem s3 (writeDword s3.mem OUT_BASE 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 4)) {{ mem := 1 }} := by
      apply mk_step_mem
      have hs := step_SD s3 .x16 .x0 0#12
        (fetch_at s3 3 (.SD .x16 .x0 0#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
        (by rw [hreg3, hreg2, if_f (by decide), hreg1, hx16_0, add_imm_zero]; simpa using out_valid_dword 0 (by omega))
      rw [hreg3, hreg2, if_f (by decide), hreg1, hx16_0, add_imm_zero, MachineState.getReg_x0, hpc3, pc_inc 3 (by decide)] at hs
      exact hs
    rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
    -- 4: ADDI x10, x0, 0
    have h4 : StepReg s4 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 5)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s4 .x10 .x0 0#12
        (fetch_at s4 4 (.ADDI .x10 .x0 0#12) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))) hpc4 rfl (by decide))
      rw [MachineState.getReg_x0, add_imm_zero, hpc4, pc_inc 4 (by decide)] at hs; exact hs
    rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
    -- 5: JALR x0, x1, 0
    have h5 : StepPC s5 HALT_ADDR {{ branch := 1 }} := by
      apply mk_step_pc
      have hx1_5 : s5.getReg .x1 = HALT_ADDR := by
        rw [hreg5, if_f (by decide), hreg4, hreg3, hreg2, if_f (by decide), hreg1, hx1_0]
      have hs := step_JALR s5 .x0 .x1 0#12
        (fetch_at s5 5 (.JALR .x0 .x1 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))) hpc5 rfl (by decide))
        (by rw [hx1_5, add_imm_zero]; decide)
      have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
      rw [hx1_5, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
    rcases h5 with ⟨s6, hs6, hpc6, _, hmem6, hcost6, hreg6⟩
    refine ⟨6, s6, ?_, hpc6, ?_, ?_⟩
    · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
          stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_one, hs6]
    · rw [hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0, candidateCostBound_eval]
      simp [CostVec.le]
    · exact decodeV3RelateOut_rle_enc s6 [] (by rw [hreg6, hreg5, if_t rfl])
        (decodeExtValFromMemAux_runs s6.mem [] (by decide) (fun _ h => by cases h)
          (by rw [hmem6, hmem5, hmem4, readDword_writeDword_same]; rfl) (fun _ hj => by cases hj))
  | cons b0 rest0 =>
    have hne0 : (BitVec.ofNat 64 (b0 :: rest0).length != 0#64) = true := by
      simp only [bne_iff_ne]; intro h
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, List.length_cons] at hn hlen; omega
    -- 2: BNE x5, x0, enc_nonempty(6) (delta = +16)
    have h2 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 6)) {{ branch := 1 }} := by
      apply mk_step_pc
      have hs := step_BNE s2 .x5 .x0 16#13
        (fetch_at s2 2 (.BNE .x5 .x0 16#13) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
        (by decide) (fun _ => by rw [hpc2]; decide)
      rw [hreg2, if_t rfl, MachineState.getReg_x0, hne0, if_t rfl, hpc2] at hs
      have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 2) + BitVec.signExtend 64 16#13 =
          CODE_BASE + BitVec.ofNat 64 (4 * 6) := by decide
      rw [hdst] at hs; exact hs
    rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    -- 6: ADDI x7, x10, 8
    have h6 : StepReg s3 .x7 (IN_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 7)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s3 .x7 .x10 8#12 (fetch_at s3 6 (.ADDI .x7 .x10 8#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
      rw [hreg3, hreg2, if_f (by decide), hreg1, hx10_0, hpc3, pc_inc 6 (by decide)] at hs
      have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
      rw [h8] at hs; exact hs
    rcases h6 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
    -- 7: ADD x11, x7, x5
    have h7 : StepReg s4 .x11 (IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length)) (CODE_BASE + BitVec.ofNat 64 (4 * 8)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADD s4 .x11 .x7 .x5 (fetch_at s4 7 (.ADD .x11 .x7 .x5) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))) hpc4 rfl (by decide))
      rw [hreg4, if_t rfl, hreg4, if_f (by decide), hreg3, hreg2, if_t rfl, hpc4, pc_inc 7 (by decide)] at hs
      have hv : IN_BASE + BitVec.ofNat 64 8 + BitVec.ofNat 64 (b0 :: rest0).length =
          IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hv] at hs; exact hs
    rcases h7 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
    -- 8: LBU x6, x7, 0
    have h8 : StepReg s5 .x6 (BitVec.ofNat 64 b0.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 9)) {{ mem := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_LBU s5 .x6 .x7 0#12 (fetch_at s5 8 (.LBU .x6 .x7 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))) hpc5 rfl (by decide))
        (by rw [hreg5, if_f (by decide), hreg4, if_t rfl, add_imm_zero]; exact in_valid_byte 8 (by decide))
      rw [hreg5, if_f (by decide), hreg4, if_t rfl, add_imm_zero, hmem5, hmem4, hmem3, hmem2, hmem1, hmem0,
          show IN_BASE + BitVec.ofNat 64 8 = IN_BASE + BitVec.ofNat 64 (8 + 0) by rfl,
          readByte_initMemWords_packBytesToU64 (b0 :: rest0) (by omega) 0 (by simp), hpc5, pc_inc 8 (by decide)] at hs
      simp only [List.getElem_cons_zero] at hs
      have hze : BitVec.zeroExtend 64 b0.toBitVec = BitVec.ofNat 64 b0.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hze] at hs; exact hs
    rcases h8 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
    -- 9: ADDI x28, x0, 1
    have h9 : StepReg s6 .x28 (BitVec.ofNat 64 1) (CODE_BASE + BitVec.ofNat 64 (4 * 10)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s6 .x28 .x0 1#12 (fetch_at s6 9 (.ADDI .x28 .x0 1#12) (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))) hpc6 rfl (by decide))
      rw [MachineState.getReg_x0, hpc6, pc_inc 9 (by decide)] at hs
      have h1 : 0#64 + BitVec.signExtend 64 1#12 = BitVec.ofNat 64 1 := rfl
      rw [h1] at hs; exact hs
    rcases h9 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
    -- 10: ADDI x7, x7, 1
    have h10 : StepReg s7 .x7 (IN_BASE + BitVec.ofNat 64 (8 + 1)) (CODE_BASE + BitVec.ofNat 64 (4 * 11)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s7 .x7 .x7 1#12 (fetch_at s7 10 (.ADDI .x7 .x7 1#12) (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))))) hpc7 rfl (by decide))
      rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl, hpc7, pc_inc 10 (by decide)] at hs
      have h9v : IN_BASE + BitVec.ofNat 64 8 + BitVec.signExtend 64 1#12 = IN_BASE + BitVec.ofNat 64 (8 + 1) := by decide
      rw [h9v] at hs; exact hs
    rcases h10 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
    -- 11: ADDI x29, x16, 8
    have h11 : StepReg s8 .x29 (OUT_BASE + BitVec.ofNat 64 (8 + 16 * 0)) (CODE_BASE + BitVec.ofNat 64 (4 * 12)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s8 .x29 .x16 8#12 (fetch_at s8 11 (.ADDI .x29 .x16 8#12) (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))))) hpc8 rfl (by decide))
      rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide),
          hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx16_0, hpc8, pc_inc 11 (by decide)] at hs
      have h8v : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 + 16 * 0) := rfl
      rw [h8v] at hs; exact hs
    rcases h11 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
    -- 12: ADDI x30, x0, 0
    have h12 : StepReg s9 .x30 (BitVec.ofNat 64 0) (CODE_BASE + BitVec.ofNat 64 (4 * 13)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s9 .x30 .x0 0#12 (fetch_at s9 12 (.ADDI .x30 .x0 0#12) (hcode9.trans (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))))))) hpc9 rfl (by decide))
      rw [MachineState.getReg_x0, add_imm_zero, hpc9, pc_inc 12 (by decide)] at hs; exact hs
    rcases h12 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
    -- 13: ADDI x31, x0, 255
    have h13 : StepReg s10 .x31 255#64 (CODE_BASE + BitVec.ofNat 64 (4 * 14)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s10 .x31 .x0 255#12 (fetch_at s10 13 (.ADDI .x31 .x0 255#12) (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))))))) hpc10 rfl (by decide))
      rw [MachineState.getReg_x0, hpc10, pc_inc 13 (by decide)] at hs
      have h255 : 0#64 + BitVec.signExtend 64 255#12 = 255#64 := rfl
      rw [h255] at hs; exact hs
    rcases h13 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
    have hcode11_eq : s11.code = loadWords CODE_BASE candidateWords :=
      hcode11.trans (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))))))))
    have hmem11_eq : s11.mem = initMemWords IN_BASE (packBytesToU64 (b0 :: rest0)) :=
      hmem11.trans (hmem10.trans (hmem9.trans (hmem8.trans (hmem7.trans (hmem6.trans (hmem5.trans (hmem4.trans (hmem3.trans (hmem2.trans (hmem1.trans hmem0))))))))))
    have hcost11_eq : s11.cost = {{ alu := 7, mem := 2, branch := 2, mulDiv := 0 }} := by
      rw [hcost11, hcost10, hcost9, hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0]; rfl
    have hult14 : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + 1)) (IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length)) =
        decide (1 < (b0 :: rest0).length) := by
      unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
    have hx7_11 : s11.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 1) := by
      rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl]
    have hx11_11 : s11.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + (b0 :: rest0).length) := by
      rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide),
          hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl]
    -- 14: BGEU x7, x11, enc_flush(28) (delta = +56)
    cases rest0 with
    | nil =>
      have h14 : StepPC s11 (CODE_BASE + BitVec.ofNat 64 (4 * 28)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BGEU s11 .x7 .x11 56#13
          (fetch_at s11 14 (.BGEU .x7 .x11 56#13) hcode11_eq hpc11 rfl (by decide))
          (by decide) (fun _ => by rw [hpc11]; decide)
        rw [hx7_11, hx11_11, hult14] at hs
        simp only [List.length_singleton, Nat.lt_irrefl, decide_false, Bool.not_false, ↓reduceIte, hpc11] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 14) + BitVec.signExtend 64 56#13 =
            CODE_BASE + BitVec.ofNat 64 (4 * 28) := by decide
        rw [hdst] at hs; exact hs
      rcases h14 with ⟨s12, hs12, hpc12, hcode12, _, hcost12, hreg12⟩
      obtain ⟨sFin, hrunF, hpcFin, hx10Fin, hcostF, hlenFin, hrunsFin⟩ :=
        rv64_enc_flush [b0] b0 1 [] s12 (by decide) (hcode12.trans hcode11_eq) hpc12
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx1_0])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx16_0])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl]; rfl)
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_t rfl]; rfl)
          (fun _ hj => by cases hj)
      have hrunsEq : [(1, b0)] = runs := by simpa [rleEncode255, rleEncode255Loop] using henc
      refine ⟨18, sFin, ?_, hpcFin, ?_, ?_⟩
      · rw [show (18 : Nat) = (((((((((((6 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
            stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
            stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11, stepN_cons _ _ _ hs12]
        exact hrunF
      · rw [hcostF, hcost12, hcost11_eq, candidateCostBound_eval]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
        have h1sz : 1 ≤ max ([b0] : List UInt8).length runs.length := Nat.le_max_left _ _
        refine ⟨by omega, by omega, by omega, by omega⟩
      · rw [List.nil_append, hrunsEq] at hlenFin hrunsFin
        exact decodeV3RelateOut_rle_enc sFin runs hx10Fin
          (decodeExtValFromMemAux_runs sFin.mem runs hrunsLen hrb hlenFin (fun j hj => by
            have e1 : 8 * (1 + 2 * j) = 8 + 16 * j := by omega
            have e2 : 8 * (2 + 2 * j) = 16 + 16 * j := by omega
            rw [e1, e2]; exact hrunsFin j hj))
    | cons b1 rest1 =>
      have h14 : StepPC s11 (CODE_BASE + BitVec.ofNat 64 (4 * 15)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BGEU s11 .x7 .x11 56#13
          (fetch_at s11 14 (.BGEU .x7 .x11 56#13) hcode11_eq hpc11 rfl (by decide))
          (by decide) (fun h => by rw [hx7_11, hx11_11, hult14] at h; simp at h)
        rw [hx7_11, hx11_11, hult14] at hs
        have hlt1 : 1 < (b0 :: b1 :: rest1).length := by simp
        simp only [hlt1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc11, pc_inc 14 (by decide)] at hs
        exact hs
      rcases h14 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
      have hloopRuns : rleEncode255Loop b0 1 [] (b1 :: rest1) = runs := henc
      obtain ⟨kL, sFin, hrunL, hpcFin, hx10Fin, hcostL, hlenFin, hrunsFin⟩ :=
        rv64_enc_loop (b0 :: b1 :: rest1) (by omega) (b1 :: rest1) 1 b0 1 [] s12 rfl (by decide) (by simp)
          (by decide) (by decide) (by rw [hloopRuns]; exact hrunsLen)
          (hcode12.trans hcode11_eq) hpc12
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx1_0])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, hx16_0])
          (by rw [hreg12, hx7_11])
          (by rw [hreg12, hx11_11])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl])
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl]; rfl)
          (by rw [hreg12, hreg11, if_f (by decide), hreg10, if_t rfl]; rfl)
          (by rw [hreg12, hreg11, if_t rfl])
          (by rw [hmem12, hmem11_eq]; exact readByte_initMemWords_packBytesToU64 (b0 :: b1 :: rest1) (by omega))
          (fun _ hj => by cases hj)
      refine ⟨kL + 12, sFin, ?_, hpcFin, ?_, ?_⟩
      · rw [show kL + 12 = (((((((((((kL + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by omega,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
            stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
            stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11, stepN_cons _ _ _ hs12]
        exact hrunL
      · rw [hcost12, hcost11_eq] at hcostL
        rw [candidateCostBound_eval]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostL ⊢
        have hlenGe : (b1 :: rest1).length + 1 ≤ max (b0 :: b1 :: rest1).length runs.length := by
          have := Nat.le_max_left (b0 :: b1 :: rest1).length runs.length; simp at this ⊢; omega
        refine ⟨by have := hcostL.1; omega,
                by have := hcostL.2.1; omega,
                by have := hcostL.2.2.1; omega,
                by have := hcostL.2.2.2; omega⟩
      · rw [hloopRuns] at hlenFin hrunsFin
        exact decodeV3RelateOut_rle_enc sFin runs hx10Fin
          (decodeExtValFromMemAux_runs sFin.mem runs hrunsLen hrb hlenFin (fun j hj => by
            have e1 : 8 * (1 + 2 * j) = 8 + 16 * j := by omega
            have e2 : 8 * (2 + 2 * j) = 16 + 16 * j := by omega
            rw [e1, e2]; exact hrunsFin j hj))

-- Decode reject epilogue (PC 68..69 -> HALT_ADDR)
private theorem rv64_dec_reject (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 68))
    (hx1 : s.getReg .x1 = HALT_ADDR) :
    ∃ s',
      stepN 2 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 1#64 ∧
      s'.cost = s.cost + {{ alu := 1, mem := 0, branch := 1, mulDiv := 0 }} := by
  -- 68: ADDI x10, x0, 1
  have h68 : StepReg s .x10 1#64 (CODE_BASE + BitVec.ofNat 64 (4 * 69)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s .x10 .x0 1#12 (fetch_at s 68 (.ADDI .x10 .x0 1#12) hcode hpc rfl (by decide))
    rw [MachineState.getReg_x0, hpc, pc_inc 68 (by decide)] at hs
    have h1 : (0#64 : Word) + BitVec.signExtend 64 1#12 = 1#64 := rfl
    rw [h1] at hs; exact hs
  rcases h68 with ⟨s1, hs1, hpc1, hcode1, _, hcost1, hreg1⟩
  -- 69: JALR x0, x1, 0
  have h69 : StepPC s1 HALT_ADDR {{ branch := 1 }} := by
    apply mk_step_pc
    have hx1_1 : s1.getReg .x1 = HALT_ADDR := by rw [hreg1, if_f (by decide), hx1]
    have hs := step_JALR s1 .x0 .x1 0#12 (fetch_at s1 69 (.JALR .x0 .x1 0#12) (hcode1.trans hcode) hpc1 rfl (by decide))
      (by rw [hx1_1, add_imm_zero]; decide)
    have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_1, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h69 with ⟨s2, hs2, hpc2, _, _, hcost2, hreg2⟩
  refine ⟨s2, ?_, hpc2, by rw [hreg2, hreg1, if_t rfl], ?_⟩
  · rw [stepN_cons _ _ _ hs1, stepN_one, hs2]
  · rw [hcost2, hcost1]
    cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]

-- Decode done epilogue (PC 65..67 -> HALT_ADDR)
private theorem rv64_dec_done (totalOut : Nat) (s : MachineState)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 65))
    (hx1 : s.getReg .x1 = HALT_ADDR)
    (hx16 : s.getReg .x16 = OUT_BASE)
    (hx30 : s.getReg .x30 = BitVec.ofNat 64 totalOut) :
    ∃ s',
      stepN 3 s = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.getReg .x10 = 0#64 ∧
      s'.cost = s.cost + {{ alu := 1, mem := 1, branch := 1, mulDiv := 0 }} ∧
      s'.mem = writeDword s.mem OUT_BASE (BitVec.ofNat 64 totalOut) := by
  -- 65: SD x16, x30, 0
  have h65 : StepMem s (writeDword s.mem OUT_BASE (BitVec.ofNat 64 totalOut))
      (CODE_BASE + BitVec.ofNat 64 (4 * 66)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s .x16 .x30 0#12 (fetch_at s 65 (.SD .x16 .x30 0#12) hcode hpc rfl (by decide))
      (by rw [hx16, add_imm_zero]; simpa using out_valid_dword 0 (by omega))
    rw [hx16, hx30, add_imm_zero, hpc, pc_inc 65 (by decide)] at hs; exact hs
  rcases h65 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 66: ADDI x10, x0, 0
  have h66 : StepReg s1 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 67)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s1 .x10 .x0 0#12 (fetch_at s1 66 (.ADDI .x10 .x0 0#12) (hcode1.trans hcode) hpc1 rfl (by decide))
    rw [MachineState.getReg_x0, add_imm_zero, hpc1, pc_inc 66 (by decide)] at hs; exact hs
  rcases h66 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 67: JALR x0, x1, 0
  have h67 : StepPC s2 HALT_ADDR {{ branch := 1 }} := by
    apply mk_step_pc
    have hx1_2 : s2.getReg .x1 = HALT_ADDR := by rw [hreg2, if_f (by decide), hreg1, hx1]
    have hs := step_JALR s2 .x0 .x1 0#12 (fetch_at s2 67 (.JALR .x0 .x1 0#12) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
      (by rw [hx1_2, add_imm_zero]; decide)
    have hh : HALT_ADDR &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_2, add_imm_zero, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h67 with ⟨s3, hs3, hpc3, _, hmem3, hcost3, hreg3⟩
  refine ⟨s3, ?_, hpc3, by rw [hreg3, hreg2, if_t rfl], ?_, by rw [hmem3, hmem2, hmem1]⟩
  · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_one, hs3]
  · rw [hcost3, hcost2, hcost1]
    cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]

-- Decode Pass 1 validation loop (PC 44..54 -> PC 55 if valid, else HALT_ADDR with x10 = 1)
private theorem rv64_dec_val_loop (runs : List (Nat × UInt8)) (hrunsLen : runs.length ≤ 511)
    (hrb : ∀ r ∈ runs, r.1 < 256) (rem : List (Nat × UInt8)) :
    ∀ (idx prevVal prevCnt totalOut : Nat) (s : MachineState),
      runs.drop idx = rem →
      idx < runs.length →
      prevVal ≤ 256 → prevCnt ≤ 255 → totalOut ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 44) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) →
      s.getReg .x10 = IN_BASE →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) →
      s.getReg .x12 = BitVec.ofNat 64 prevVal →
      s.getReg .x13 = BitVec.ofNat 64 prevCnt →
      s.getReg .x14 = 255#64 →
      s.getReg .x15 = 511#64 →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x30 = BitVec.ofNat 64 totalOut →
      (∀ j (hj : j < runs.length),
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) →
      if validTail prevVal prevCnt totalOut rem = true then
        ∃ steps s',
          stepN steps s = some s' ∧
          s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 55) ∧
          s'.code = s.code ∧
          s'.mem = s.mem ∧
          s'.cost.le (s.cost + {{ alu := 4 * rem.length, mem := 2 * rem.length, branch := 5 * rem.length, mulDiv := 0 }}) ∧
          s'.getReg .x1 = HALT_ADDR ∧
          s'.getReg .x10 = IN_BASE ∧
          s'.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) ∧
          s'.getReg .x16 = OUT_BASE ∧
          s'.getReg .x30 = BitVec.ofNat 64 (totalOut + expandedLen rem)
      else
        ∃ steps s',
          stepN steps s = some s' ∧
          s'.pc = HALT_ADDR ∧
          s'.getReg .x10 = 1#64 ∧
          s'.cost.le (s.cost + {{ alu := 4 * rem.length, mem := 2 * rem.length, branch := 5 * rem.length, mulDiv := 0 }}) := by
  induction rem with
  | nil =>
    intro idx _ _ _ _ hdrop hlt
    have hlen0 : (runs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen0; omega
  | cons hd tl ih =>
    rcases hd with ⟨cnt, val⟩
    intro idx prevVal prevCnt totalOut s hdrop hidxLt hpv hpcnt htot hcode hpc hx1 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx30 hinMem
    have hhdEq : runs[idx]'hidxLt = (cnt, val) := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).1
    have hdropTl : runs.drop (idx + 1) = tl := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).2
    have hcnt256 : cnt < 256 := by
      have hm : runs[idx]'hidxLt ∈ runs := List.getElem_mem hidxLt
      rw [hhdEq] at hm; exact hrb (cnt, val) hm
    have hval256 : val.toNat < 256 := val.toNat_lt
    have ha0 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 0#12 =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) := add_imm_zero _
    have ha1 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 8#12 =
        IN_BASE + BitVec.ofNat 64 (16 + 16 * idx) := by
      have h8 : BitVec.signExtend 64 8#12 = 8#64 := rfl
      rw [h8, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- 44: LD x28, x7, 0
    have h44 : StepReg s .x28 (BitVec.ofNat 64 cnt) (CODE_BASE + BitVec.ofNat 64 (4 * 45)) {{ mem := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_LD s .x28 .x7 0#12 (fetch_at s 44 (.LD .x28 .x7 0#12) hcode hpc rfl (by decide))
        (by rw [hx7, ha0]; simpa [show 8 * (1 + 2 * idx) = 8 + 16 * idx by omega] using in_valid_dword (1 + 2 * idx) (by omega))
      rw [hx7, ha0, (hinMem idx hidxLt).1, hhdEq, hpc, pc_inc 44 (by decide)] at hs; exact hs
    rcases h44 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- 45: LD x6, x7, 8
    have h45 : StepReg s1 .x6 (BitVec.ofNat 64 val.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 46)) {{ mem := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_LD s1 .x6 .x7 8#12 (fetch_at s1 45 (.LD .x6 .x7 8#12) (hcode1.trans hcode) hpc1 rfl (by decide))
        (by rw [hreg1, if_f (by decide), hx7, ha1]; simpa [show 8 * (2 + 2 * idx) = 16 + 16 * idx by omega] using in_valid_dword (2 + 2 * idx) (by omega))
      rw [hreg1, if_f (by decide), hx7, ha1, hmem1, (hinMem idx hidxLt).2, hhdEq, hpc1, pc_inc 45 (by decide)] at hs; exact hs
    rcases h45 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
    have hcode2_eq : s2.code = loadWords CODE_BASE candidateWords := hcode2.trans (hcode1.trans hcode)
    have hmem2_eq : s2.mem = s.mem := hmem2.trans hmem1
    have hx28_2 : s2.getReg .x28 = BitVec.ofNat 64 cnt := by rw [hreg2, if_f (by decide), hreg1, if_t rfl]
    have hx6_2 : s2.getReg .x6 = BitVec.ofNat 64 val.toNat := by rw [hreg2, if_t rfl]
    -- 46: BEQ x28, x0, dec_reject(68) (delta = +88)
    by_cases hcnt0 : cnt = 0
    · subst hcnt0
      have hvtF : validTail prevVal prevCnt totalOut ((0, val) :: tl) = false := by
        simp [validTail]
      rw [hvtF]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h46 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 68)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BEQ s2 .x28 .x0 88#13 (fetch_at s2 46 (.BEQ .x28 .x0 88#13) hcode2_eq hpc2 rfl (by decide))
          (by decide) (fun _ => by rw [hpc2]; decide)
        rw [hx28_2, MachineState.getReg_x0] at hs
        have h00 : (BitVec.ofNat 64 0 == 0#64) = true := rfl
        rw [h00, if_t rfl, hpc2] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 46) + BitVec.signExtend 64 88#13 =
            CODE_BASE + BitVec.ofNat 64 (4 * 68) := by decide
        rw [hdst] at hs; exact hs
      rcases h46 with ⟨s3, hs3, hpc3, hcode3, _, hcost3, hreg3⟩
      obtain ⟨sFin, hrunRej, hpcFin, hx10Fin, hcostRej⟩ :=
        rv64_dec_reject s3 (hcode3.trans hcode2_eq) hpc3
          (by rw [hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
      refine ⟨5, sFin, ?_, hpcFin, hx10Fin, ?_⟩
      · rw [show (5 : Nat) = ((2 + 1) + 1) + 1 by rfl,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3]
        exact hrunRej
      · rw [hcostRej, hcost3, hcost2, hcost1]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons]
        exact ⟨by omega, by omega, by omega, by omega⟩
    · have hcnt1 : 1 ≤ cnt := by omega
      have hne0 : (BitVec.ofNat 64 cnt == 0#64) = false := by
        apply beq_false_of_ne; intro h
        have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
      have h46 : StepPC s2 (CODE_BASE + BitVec.ofNat 64 (4 * 47)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BEQ s2 .x28 .x0 88#13 (fetch_at s2 46 (.BEQ .x28 .x0 88#13) hcode2_eq hpc2 rfl (by decide))
          (by decide) (fun h => by rw [hx28_2, MachineState.getReg_x0, hne0] at h; cases h)
        rw [hx28_2, MachineState.getReg_x0, hne0, if_f (by decide), hpc2, pc_inc 46 (by decide)] at hs; exact hs
      rcases h46 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
      -- 47: ADD x30, x30, x28
      have h47 : StepReg s3 .x30 (BitVec.ofNat 64 (totalOut + cnt)) (CODE_BASE + BitVec.ofNat 64 (4 * 48)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADD s3 .x30 .x30 .x28 (fetch_at s3 47 (.ADD .x30 .x30 .x28) (hcode3.trans hcode2_eq) hpc3 rfl (by decide))
        rw [hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx30, hreg3, hx28_2, hpc3, pc_inc 47 (by decide)] at hs
        have hv : BitVec.ofNat 64 totalOut + BitVec.ofNat 64 cnt = BitVec.ofNat 64 (totalOut + cnt) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hv] at hs; exact hs
      rcases h47 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
      have hcode4_eq : s4.code = loadWords CODE_BASE candidateWords := hcode4.trans (hcode3.trans hcode2_eq)
      have hmem4_eq : s4.mem = s.mem := hmem4.trans (hmem3.trans hmem2_eq)
      have hx15_4 : s4.getReg .x15 = 511#64 := by
        rw [hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx15]
      have hx30_4 : s4.getReg .x30 = BitVec.ofNat 64 (totalOut + cnt) := by rw [hreg4, if_t rfl]
      have hult48 : BitVec.ult (511#64 : Word) (BitVec.ofNat 64 (totalOut + cnt)) =
          decide (511 < totalOut + cnt) := by
        unfold BitVec.ult; simp only [BitVec.toNat_ofNat]
        apply decide_eq_decide.mpr; omega
      -- 48: BLTU x15, x30, dec_reject(68) (delta = +80)
      by_cases hovf : 511 < totalOut + cnt
      · have hvtF : validTail prevVal prevCnt totalOut ((cnt, val) :: tl) = false := by
          unfold validTail; simp only [show ¬ (totalOut + cnt ≤ 511) by omega, decide_false, Bool.and_false, Bool.false_and]
        rw [hvtF]; simp only [Bool.false_eq_true, ↓reduceIte]
        have h48 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 68)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_BLTU s4 .x15 .x30 80#13 (fetch_at s4 48 (.BLTU .x15 .x30 80#13) hcode4_eq hpc4 rfl (by decide))
            (by decide) (fun _ => by rw [hpc4]; decide)
          rw [hx15_4, hx30_4, hult48, if_t (by simp [hovf]), hpc4] at hs
          have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 48) + BitVec.signExtend 64 80#13 =
              CODE_BASE + BitVec.ofNat 64 (4 * 68) := by decide
          rw [hdst] at hs; exact hs
        rcases h48 with ⟨s5, hs5, hpc5, hcode5, _, hcost5, hreg5⟩
        obtain ⟨sFin, hrunRej, hpcFin, hx10Fin, hcostRej⟩ :=
          rv64_dec_reject s5 (hcode5.trans hcode4_eq) hpc5
            (by rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
        refine ⟨7, sFin, ?_, hpcFin, hx10Fin, ?_⟩
        · rw [show (7 : Nat) = ((((2 + 1) + 1) + 1) + 1) + 1 by rfl,
              stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
              stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5]
          exact hrunRej
        · rw [hcostRej, hcost5, hcost4, hcost3, hcost2, hcost1]
          simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons]
          exact ⟨by omega, by omega, by omega, by omega⟩
      · have htotNext : totalOut + cnt ≤ 511 := by omega
        have h48 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 49)) {{ branch := 1 }} := by
          apply mk_step_pc
          have hs := step_BLTU s4 .x15 .x30 80#13 (fetch_at s4 48 (.BLTU .x15 .x30 80#13) hcode4_eq hpc4 rfl (by decide))
            (by decide) (fun h => by rw [hx15_4, hx30_4, hult48] at h; simp [hovf] at h)
          rw [hx15_4, hx30_4, hult48, if_f (by simp [hovf]), hpc4, pc_inc 48 (by decide)] at hs; exact hs
        rcases h48 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
        have hcode5_eq : s5.code = loadWords CODE_BASE candidateWords := hcode5.trans hcode4_eq
        have hmem5_eq : s5.mem = s.mem := hmem5.trans hmem4_eq
        have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 val.toNat := by
          rw [hreg5, hreg4, if_f (by decide), hreg3, hx6_2]
        have hx12_5 : s5.getReg .x12 = BitVec.ofNat 64 prevVal := by
          rw [hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx12]
        have hneVal : (BitVec.ofNat 64 val.toNat != BitVec.ofNat 64 prevVal) = decide (val.toNat ≠ prevVal) := by
          by_cases heq : val.toNat = prevVal
          · simp [heq]
          · simp only [heq, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
            intro h; have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
        -- 49: BNE x6, x12, dec_val_ok(51) (delta = +8); 50: BNE x13, x14, dec_reject(68) (delta = +72)
        by_cases hsep : val.toNat ≠ prevVal ∨ prevCnt = 255
        · have hvtStep : validTail prevVal prevCnt totalOut ((cnt, val) :: tl) =
              validTail val.toNat cnt (totalOut + cnt) tl := by
            simp [validTail, hcnt1, htotNext, hsep]
          rw [hvtStep]
          have h51reach : ∃ kPre sOk,
              stepN kPre s5 = some sOk ∧
              sOk.pc = CODE_BASE + BitVec.ofNat 64 (4 * 51) ∧
              sOk.code = s5.code ∧
              sOk.mem = s5.mem ∧
              sOk.cost.le (s5.cost + {{ alu := 0, mem := 0, branch := 2, mulDiv := 0 }}) ∧
              (∀ r, sOk.getReg r = s5.getReg r) := by
            by_cases hdiff : val.toNat ≠ prevVal
            · have h49 : StepPC s5 (CODE_BASE + BitVec.ofNat 64 (4 * 51)) {{ branch := 1 }} := by
                apply mk_step_pc
                have hs := step_BNE s5 .x6 .x12 8#13 (fetch_at s5 49 (.BNE .x6 .x12 8#13) hcode5_eq hpc5 rfl (by decide))
                  (by decide) (fun _ => by rw [hpc5]; decide)
                rw [hx6_5, hx12_5, hneVal, if_t (by simp [hdiff]), hpc5] at hs
                have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 49) + BitVec.signExtend 64 8#13 =
                    CODE_BASE + BitVec.ofNat 64 (4 * 51) := by decide
                rw [hdst] at hs; exact hs
              rcases h49 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
              refine ⟨1, s6, by rw [stepN_one, hs6], hpc6, hcode6, hmem6, ?_, hreg6⟩
              rw [hcost6]
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
              exact ⟨by omega, by omega, by omega, by omega⟩
            · have hp255 : prevCnt = 255 := by rcases hsep with h | h; exact absurd h hdiff; exact h
              have h49 : StepPC s5 (CODE_BASE + BitVec.ofNat 64 (4 * 50)) {{ branch := 1 }} := by
                apply mk_step_pc
                have hs := step_BNE s5 .x6 .x12 8#13 (fetch_at s5 49 (.BNE .x6 .x12 8#13) hcode5_eq hpc5 rfl (by decide))
                  (by decide) (fun h => by rw [hx6_5, hx12_5, hneVal] at h; simp [hdiff] at h)
                rw [hx6_5, hx12_5, hneVal, if_f (by simp [hdiff]), hpc5, pc_inc 49 (by decide)] at hs; exact hs
              rcases h49 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
              have hx13_6 : s6.getReg .x13 = 255#64 := by
                rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx13, hp255]
              have hx14_6 : s6.getReg .x14 = 255#64 := by
                rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx14]
              have h50 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 51)) {{ branch := 1 }} := by
                apply mk_step_pc
                have hs := step_BNE s6 .x13 .x14 72#13 (fetch_at s6 50 (.BNE .x13 .x14 72#13) (hcode6.trans hcode5_eq) hpc6 rfl (by decide))
                  (by decide) (fun h => by rw [hx13_6, hx14_6] at h; simp at h)
                rw [hx13_6, hx14_6] at hs
                have hff : ((255#64 : Word) != 255#64) = false := rfl
                rw [hff, if_f (by decide), hpc6, pc_inc 50 (by decide)] at hs; exact hs
              rcases h50 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
              refine ⟨2, s7, by rw [stepN_cons _ _ _ hs6, stepN_one, hs7], hpc7, hcode7.trans hcode6, hmem7.trans hmem6, ?_, fun r => by rw [hreg7, hreg6]⟩
              rw [hcost7, hcost6]
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
              exact ⟨by omega, by omega, by omega, by omega⟩
          rcases h51reach with ⟨kPre, sOk, hrunOk, hpcOk, hcodeOk, hmemOk, hcostOk, hregOk⟩
          have hcodeOk_eq : sOk.code = loadWords CODE_BASE candidateWords := hcodeOk.trans hcode5_eq
          -- 51: ADDI x13, x28, 0
          have h51 : StepReg sOk .x13 (BitVec.ofNat 64 cnt) (CODE_BASE + BitVec.ofNat 64 (4 * 52)) {{ alu := 1 }} := by
            apply mk_step_reg (by decide)
            have hs := step_ADDI sOk .x13 .x28 0#12 (fetch_at sOk 51 (.ADDI .x13 .x28 0#12) hcodeOk_eq hpcOk rfl (by decide))
            rw [hregOk, hreg5, hreg4, if_f (by decide), hreg3, hx28_2, add_imm_zero, hpcOk, pc_inc 51 (by decide)] at hs; exact hs
          rcases h51 with ⟨sA, hsA, hpcA, hcodeA, hmemA, hcostA, hregA⟩
          -- 52: ADDI x12, x6, 0
          have h52 : StepReg sA .x12 (BitVec.ofNat 64 val.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 53)) {{ alu := 1 }} := by
            apply mk_step_reg (by decide)
            have hs := step_ADDI sA .x12 .x6 0#12 (fetch_at sA 52 (.ADDI .x12 .x6 0#12) (hcodeA.trans hcodeOk_eq) hpcA rfl (by decide))
            rw [hregA, if_f (by decide), hregOk, hx6_5, add_imm_zero, hpcA, pc_inc 52 (by decide)] at hs; exact hs
          rcases h52 with ⟨sB, hsB, hpcB, hcodeB, hmemB, hcostB, hregB⟩
          -- 53: ADDI x7, x7, 16
          have h53 : StepReg sB .x7 (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 54)) {{ alu := 1 }} := by
            apply mk_step_reg (by decide)
            have hs := step_ADDI sB .x7 .x7 16#12 (fetch_at sB 53 (.ADDI .x7 .x7 16#12) (hcodeB.trans (hcodeA.trans hcodeOk_eq)) hpcB rfl (by decide))
            rw [hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide),
                hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx7, hpcB, pc_inc 53 (by decide)] at hs
            have hv : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 16#12 =
                IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by
              have h16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
              rw [h16, BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [hv] at hs; exact hs
          rcases h53 with ⟨sC, hsC, hpcC, hcodeC, hmemC, hcostC, hregC⟩
          have hcodeC_eq : sC.code = loadWords CODE_BASE candidateWords := hcodeC.trans (hcodeB.trans (hcodeA.trans hcodeOk_eq))
          have hmemC_eq : sC.mem = s.mem := hmemC.trans (hmemB.trans (hmemA.trans (hmemOk.trans hmem5_eq)))
          have hx7_C : sC.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by rw [hregC, if_t rfl]
          have hx11_C : sC.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
            rw [hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide),
                hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx11]
          have hult54 : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) =
              decide (idx + 1 < runs.length) := by
            unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
          have htlLen : tl.length = runs.length - (idx + 1) := by rw [← hdropTl, List.length_drop]
          have hpreStep : stepN ((5 + kPre) + 3) s = some sC := by
            have h5s : stepN 5 s = some s5 := by
              rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4, stepN_one, hs5]
            have h3s : stepN 3 sOk = some sC := by
              rw [stepN_cons _ _ _ hsA, stepN_cons _ _ _ hsB, stepN_one, hsC]
            exact stepN_trans (stepN_trans h5s hrunOk) h3s
          -- 54: BLTU x7, x11, dec_val_loop(44) (delta = -40)
          by_cases hmore : idx + 1 < runs.length
          · have h54 : StepPC sC (CODE_BASE + BitVec.ofNat 64 (4 * 44)) {{ branch := 1 }} := by
              apply mk_step_pc
              have hs := step_BLTU sC .x7 .x11 (BitVec.ofInt 13 (-40))
                (fetch_at sC 54 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-40))) hcodeC_eq hpcC rfl (by decide))
                (by decide) (fun _ => by rw [hpcC]; decide)
              rw [hx7_C, hx11_C, hult54, if_t (by simp [hmore]), hpcC] at hs
              have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 54) + BitVec.signExtend 64 (BitVec.ofInt 13 (-40)) =
                  CODE_BASE + BitVec.ofNat 64 (4 * 44) := by decide
              rw [hdst] at hs; exact hs
            rcases h54 with ⟨sD, hsD, hpcD, hcodeD, hmemD, hcostD, hregD⟩
            have hcostD_le : sD.cost.le (s.cost + {{ alu := 4, mem := 2, branch := 5, mulDiv := 0 }}) := by
              rw [hcostD, hcostC, hcostB, hcostA]
              rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostOk
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostOk ⊢
              exact ⟨by omega, by omega, by omega, by omega⟩
            have hsub := ih (idx + 1) val.toNat cnt (totalOut + cnt) sD hdropTl hmore (by omega) (by omega) htotNext
              (hcodeD.trans hcodeC_eq) hpcD
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
              (by rw [hregD, hx7_C])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx10])
              (by rw [hregD, hx11_C])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_t rfl])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_t rfl])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx14])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx15])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx16])
              (by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hx30_4])
              (by rw [hmemD, hmemC_eq]; exact hinMem)
            have htoD : stepN (((5 + kPre) + 3) + 1) s = some sD := stepN_trans hpreStep (by rw [stepN_one, hsD])
            by_cases hvtTl : validTail val.toNat cnt (totalOut + cnt) tl = true
            · simp only [hvtTl, ↓reduceIte] at hsub ⊢
              obtain ⟨kSub, sFin, hrunSub, hpcFin, hcodeFin, hmemFin, hcostSub, hx1F, hx10F, hx11F, hx16F, hx30F⟩ := hsub
              refine ⟨(((5 + kPre) + 3) + 1) + kSub, sFin, stepN_trans htoD hrunSub, hpcFin,
                      hcodeFin.trans (hcodeD.trans (hcodeC.trans (hcodeB.trans (hcodeA.trans (hcodeOk.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans hcode1))))))))),
                      hmemFin.trans (hmemD.trans hmemC_eq), ?_, hx1F, hx10F, hx11F, hx16F, ?_⟩
              · simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons] at hcostSub hcostD_le ⊢
                exact ⟨by omega, by omega, by omega, by omega⟩
              · rw [hx30F]; simp only [expandedLen]; congr 1; omega
            · have hvtTlF : validTail val.toNat cnt (totalOut + cnt) tl = false := Bool.eq_false_iff.mpr hvtTl
              simp only [hvtTlF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
              obtain ⟨kSub, sFin, hrunSub, hpcFin, hx10F, hcostSub⟩ := hsub
              refine ⟨(((5 + kPre) + 3) + 1) + kSub, sFin, stepN_trans htoD hrunSub, hpcFin, hx10F, ?_⟩
              simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons] at hcostSub hcostD_le ⊢
              exact ⟨by omega, by omega, by omega, by omega⟩
          · have htlNil : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst htlNil
            simp only [validTail, ↓reduceIte]
            have h54 : StepPC sC (CODE_BASE + BitVec.ofNat 64 (4 * 55)) {{ branch := 1 }} := by
              apply mk_step_pc
              have hs := step_BLTU sC .x7 .x11 (BitVec.ofInt 13 (-40))
                (fetch_at sC 54 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-40))) hcodeC_eq hpcC rfl (by decide))
                (by decide) (fun h => by rw [hx7_C, hx11_C, hult54] at h; simp [hmore] at h)
              rw [hx7_C, hx11_C, hult54, if_f (by simp [hmore]), hpcC, pc_inc 54 (by decide)] at hs; exact hs
            rcases h54 with ⟨sD, hsD, hpcD, hcodeD, hmemD, hcostD, hregD⟩
            refine ⟨(((5 + kPre) + 3) + 1), sD, stepN_trans hpreStep (by rw [stepN_one, hsD]), hpcD,
                    hcodeD.trans (hcodeC.trans (hcodeB.trans (hcodeA.trans (hcodeOk.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans hcode1)))))))),
                    hmemD.trans hmemC_eq, ?_,
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1],
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx10],
                    by rw [hregD, hx11_C],
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx16],
                    by rw [hregD, hregC, if_f (by decide), hregB, if_f (by decide), hregA, if_f (by decide), hregOk, hreg5, hx30_4]; simp only [expandedLen, Nat.add_zero]⟩
            rw [hcostD, hcostC, hcostB, hcostA]
            rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostOk
            simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_singleton] at hcostOk ⊢
            exact ⟨by omega, by omega, by omega, by omega⟩
        · -- val.toNat = prevVal ∧ prevCnt ≠ 255 -> reject at PC 50
          have hvtF : validTail prevVal prevCnt totalOut ((cnt, val) :: tl) = false := by
            unfold validTail; simp only [hsep, decide_false, Bool.and_false, Bool.false_and]
          rw [hvtF]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hvalEq : val.toNat = prevVal := by
            by_cases h : val.toNat = prevVal
            · exact h
            · exact absurd (Or.inl h) hsep
          have hpNe255 : prevCnt ≠ 255 := fun h => hsep (Or.inr h)
          have h49 : StepPC s5 (CODE_BASE + BitVec.ofNat 64 (4 * 50)) {{ branch := 1 }} := by
            apply mk_step_pc
            have hs := step_BNE s5 .x6 .x12 8#13 (fetch_at s5 49 (.BNE .x6 .x12 8#13) hcode5_eq hpc5 rfl (by decide))
              (by decide) (fun h => by rw [hx6_5, hx12_5, hneVal] at h; simp [hvalEq] at h)
            rw [hx6_5, hx12_5, hneVal, if_f (by simp [hvalEq]), hpc5, pc_inc 49 (by decide)] at hs; exact hs
          rcases h49 with ⟨s6, hs6, hpc6, hcode6, _, hcost6, hreg6⟩
          have hx13_6 : s6.getReg .x13 = BitVec.ofNat 64 prevCnt := by
            rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx13]
          have hx14_6 : s6.getReg .x14 = 255#64 := by
            rw [hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx14]
          have hne255 : (BitVec.ofNat 64 prevCnt != (255#64 : Word)) = true := by
            simp only [bne_iff_ne]; intro h
            have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
          have h50 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 68)) {{ branch := 1 }} := by
            apply mk_step_pc
            have hs := step_BNE s6 .x13 .x14 72#13 (fetch_at s6 50 (.BNE .x13 .x14 72#13) (hcode6.trans hcode5_eq) hpc6 rfl (by decide))
              (by decide) (fun _ => by rw [hpc6]; decide)
            rw [hx13_6, hx14_6, hne255, if_t rfl, hpc6] at hs
            have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 50) + BitVec.signExtend 64 72#13 =
                CODE_BASE + BitVec.ofNat 64 (4 * 68) := by decide
            rw [hdst] at hs; exact hs
          rcases h50 with ⟨s7, hs7, hpc7, hcode7, _, hcost7, hreg7⟩
          obtain ⟨sFin, hrunRej, hpcFin, hx10Fin, hcostRej⟩ :=
            rv64_dec_reject s7 (hcode7.trans (hcode6.trans hcode5_eq)) hpc7
              (by rw [hreg7, hreg6, hreg5, hreg4, if_f (by decide), hreg3, hreg2, if_f (by decide), hreg1, if_f (by decide), hx1])
          refine ⟨9, sFin, ?_, hpcFin, hx10Fin, ?_⟩
          · rw [show (9 : Nat) = ((((((2 + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
                stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3,
                stepN_cons _ _ _ hs4, stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7]
            exact hrunRej
          · rw [hcostRej, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
            simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv, List.length_cons]
            exact ⟨by omega, by omega, by omega, by omega⟩

-- Decode Pass 2 inner loop (PC 60..63 -> PC 64)
private theorem rv64_dec_inner (val : UInt8) (cnt : Nat) :
    ∀ (pos : Nat) (s : MachineState),
      1 ≤ cnt → pos + cnt ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 60) →
      s.getReg .x6 = BitVec.ofNat 64 val.toNat →
      s.getReg .x28 = BitVec.ofNat 64 cnt →
      s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + pos) →
      ∃ s',
        stepN (4 * cnt) s = some s' ∧
        s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 64) ∧
        s'.code = s.code ∧
        s'.cost = s.cost + {{ alu := 2 * cnt, mem := cnt, branch := cnt, mulDiv := 0 }} ∧
        s'.getReg .x28 = 0#64 ∧
        s'.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + pos + cnt) ∧
        (∀ r, r ≠ .x28 → r ≠ .x29 → s'.getReg r = s.getReg r) ∧
        (∀ a : Word, (∀ k : Nat, k < cnt → a ≠ OUT_BASE + BitVec.ofNat 64 (8 + pos + k)) → s'.mem a = s.mem a) ∧
        (∀ k : Nat, k < cnt → readByte s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos + k)) = val.toBitVec) := by
  induction cnt with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro pos s _ hpos hcode hpc hx6 hx28 hx29
    -- 60: SB x29, x6, 0
    have h60 : StepMem s (writeByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) val.toBitVec)
        (CODE_BASE + BitVec.ofNat 64 (4 * 61)) {{ mem := 1 }} := by
      apply mk_step_mem
      have hs := step_SB s .x29 .x6 0#12 (fetch_at s 60 (.SB .x29 .x6 0#12) hcode hpc rfl (by decide))
        (by rw [hx29, add_imm_zero]; exact out_valid_byte (8 + pos) (by omega))
      rw [hx29, hx6, add_imm_zero, hpc, pc_inc 60 (by decide)] at hs
      have hsw : BitVec.setWidth 8 (BitVec.ofNat 64 val.toNat) = val.toBitVec := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [hsw] at hs; exact hs
    rcases h60 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- 61: ADDI x29, x29, 1
    have h61 : StepReg s1 .x29 (OUT_BASE + BitVec.ofNat 64 (8 + (pos + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 62)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s1 .x29 .x29 1#12 (fetch_at s1 61 (.ADDI .x29 .x29 1#12) (hcode1.trans hcode) hpc1 rfl (by decide))
      rw [hreg1, hx29, hpc1, pc_inc 61 (by decide)] at hs
      have hv : OUT_BASE + BitVec.ofNat 64 (8 + pos) + BitVec.signExtend 64 1#12 = OUT_BASE + BitVec.ofNat 64 (8 + (pos + 1)) := by
        have h1 : BitVec.signExtend 64 1#12 = 1#64 := rfl
        rw [h1, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hv] at hs; exact hs
    rcases h61 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
    -- 62: ADDI x28, x28, -1
    have h62 : StepReg s2 .x28 (BitVec.ofNat 64 k) (CODE_BASE + BitVec.ofNat 64 (4 * 63)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s2 .x28 .x28 (BitVec.ofInt 12 (-1))
        (fetch_at s2 62 (.ADDI .x28 .x28 (BitVec.ofInt 12 (-1))) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
      rw [hreg2, if_f (by decide), hreg1, hx28, hpc2, pc_inc 62 (by decide)] at hs
      have hv : BitVec.ofNat 64 (k + 1) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 k := by
        have hm1 : BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = -(1#64) := by decide
        rw [hm1]
        have h1 : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 k + 1#64 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hcancel : (1#64 : Word) + -(1#64) = 0#64 := rfl
        rw [h1, BitVec.add_assoc, hcancel, BitVec.add_zero]
      rw [hv] at hs; exact hs
    rcases h62 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    -- 63: BNE x28, x0, dec_inner(60) (delta = -12)
    cases k with
    | zero =>
      have h63 : StepPC s3 (CODE_BASE + BitVec.ofNat 64 (4 * 64)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BNE s3 .x28 .x0 (BitVec.ofInt 13 (-12))
          (fetch_at s3 63 (.BNE .x28 .x0 (BitVec.ofInt 13 (-12))) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
          (by decide) (fun h => by rw [hreg3, if_t rfl, MachineState.getReg_x0] at h; simp at h)
        rw [hreg3, if_t rfl, MachineState.getReg_x0] at hs
        have hb0 : (BitVec.ofNat 64 0 != 0#64) = false := rfl
        rw [hb0, if_f (by decide), hpc3, pc_inc 63 (by decide)] at hs; exact hs
      rcases h63 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
      refine ⟨s4, ?_, hpc4, hcode4.trans (hcode3.trans (hcode2.trans hcode1)), ?_,
              by rw [hreg4, hreg3, if_t rfl],
              by rw [hreg4, hreg3, if_f (by decide), hreg2, if_t rfl]; rfl,
              fun r h1 h2 => by rw [hreg4, hreg3, if_f h1, hreg2, if_f h2, hreg1],
              ?_, ?_⟩
      · rw [show 4 * 1 = 3 + 1 by rfl, stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_one, hs4]
      · rw [hcost4, hcost3, hcost2, hcost1]
        cases s.cost; simp only [HAdd.hAdd, Add.add, CostVec.add]
      · intro a ha
        rw [hmem4, hmem3, hmem2, hmem1]
        exact writeByte_ne s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) a val.toBitVec (by simpa using ha 0 (by decide))
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [hmem4, hmem3, hmem2, hmem1]
        simp [readByte]
    | succ k' =>
      have hne0 : (BitVec.ofNat 64 (k' + 1) != 0#64) = true := by
        simp only [bne_iff_ne]; intro h
        have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
      have h63 : StepPC s3 (CODE_BASE + BitVec.ofNat 64 (4 * 60)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BNE s3 .x28 .x0 (BitVec.ofInt 13 (-12))
          (fetch_at s3 63 (.BNE .x28 .x0 (BitVec.ofInt 13 (-12))) (hcode3.trans (hcode2.trans (hcode1.trans hcode))) hpc3 rfl (by decide))
          (by decide) (fun _ => by rw [hpc3]; decide)
        rw [hreg3, if_t rfl, MachineState.getReg_x0, hne0, if_t rfl, hpc3] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 63) + BitVec.signExtend 64 (BitVec.ofInt 13 (-12)) =
            CODE_BASE + BitVec.ofNat 64 (4 * 60) := by decide
        rw [hdst] at hs; exact hs
      rcases h63 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
      have hcode4_eq : s4.code = loadWords CODE_BASE candidateWords :=
        hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode)))
      obtain ⟨sFin, hrunSub, hpcFin, hcodeFin, hcostSub, hx28Fin, hx29Fin, hregFin, hpresFin, hwrFin⟩ :=
        ih (pos + 1) s4 (by omega) (by omega) hcode4_eq hpc4
          (by rw [hreg4, hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx6])
          (by rw [hreg4, hreg3, if_t rfl])
          (by rw [hreg4, hreg3, if_f (by decide), hreg2, if_t rfl])
      have hmem4_eq : s4.mem = writeByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) val.toBitVec := by
        rw [hmem4, hmem3, hmem2, hmem1]
      refine ⟨sFin, ?_, hpcFin, hcodeFin.trans (hcode4.trans (hcode3.trans (hcode2.trans hcode1))), ?_,
              hx28Fin, ?_, ?_, ?_, ?_⟩
      · rw [show 4 * (k' + 1 + 1) = ((((4 * (k' + 1)) + 1) + 1) + 1) + 1 by omega,
            stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4]
        exact hrunSub
      · rw [hcostSub, hcost4, hcost3, hcost2, hcost1]
        have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
        cases s.cost
        simp only [hca, CostVec.mk.injEq]
        exact ⟨by omega, by omega, by omega, trivial⟩
      · rw [hx29Fin]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
      · intro r h1 h2
        rw [hregFin r h1 h2, hreg4, hreg3, if_f h1, hreg2, if_f h2, hreg1]
      · intro a ha
        rw [hpresFin a (fun j hj => by
          have heq : 8 + (pos + 1) + j = 8 + pos + (j + 1) := by omega
          rw [heq]; exact ha (j + 1) (by omega)), hmem4_eq]
        exact writeByte_ne s.mem (OUT_BASE + BitVec.ofNat 64 (8 + pos)) a val.toBitVec (by simpa using ha 0 (by omega))
      · intro j hj
        cases j with
        | zero =>
          have hne : ∀ t, t < k' + 1 → OUT_BASE + BitVec.ofNat 64 (8 + pos + 0) ≠ OUT_BASE + BitVec.ofNat 64 (8 + (pos + 1) + t) := by
            intro t ht heq
            have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
          unfold readByte
          rw [hpresFin _ hne, hmem4_eq]
          simp
        | succ j' =>
          have heq : 8 + pos + (j' + 1) = 8 + (pos + 1) + j' := by omega
          rw [heq]; exact hwrFin j' (by omega)

-- Decode Pass 2 outer loop (PC 57..64 -> dec_done PC 65..67 -> HALT_ADDR)
private theorem rv64_dec_outer (runs : List (Nat × UInt8)) (hrunsLen : runs.length ≤ 511)
    (rem : List (Nat × UInt8)) :
    ∀ (idx : Nat) (pref : List UInt8) (s : MachineState),
      runs.drop idx = rem →
      idx < runs.length →
      canonicalRuns255 rem →
      pref.length + expandedLen rem ≤ 511 →
      s.code = loadWords CODE_BASE candidateWords →
      s.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) →
      s.getReg .x1 = HALT_ADDR →
      s.getReg .x16 = OUT_BASE →
      s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) →
      s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) →
      s.getReg .x29 = OUT_BASE + BitVec.ofNat 64 (8 + pref.length) →
      s.getReg .x30 = BitVec.ofNat 64 (pref.length + expandedLen rem) →
      (∀ j (hj : j < runs.length),
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
        readDword s.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat) →
      (∀ k (hk : k < pref.length), readByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (pref[k]'hk).toBitVec) →
      (∀ k, pref.length ≤ k → k < 520 → readByte s.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8) →
      ∃ steps s',
        stepN steps s = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.getReg .x10 = 0#64 ∧
        s'.cost.le (s.cost + {{ alu := 2 * expandedLen rem + rem.length + 1,
                               mem := expandedLen rem + 2 * rem.length + 1,
                               branch := expandedLen rem + rem.length + 1, mulDiv := 0 }}) ∧
        let fullBs := pref ++ expandRuns rem
        readDword s'.mem OUT_BASE = BitVec.ofNat 64 fullBs.length ∧
        (∀ k (hk : k < fullBs.length),
          readByte s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (fullBs[k]'hk).toBitVec) ∧
        (∀ k, fullBs.length ≤ k → k < 520 →
          readByte s'.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8) := by
  induction rem with
  | nil =>
    intro idx _ _ hdrop hlt
    have hlen0 : (runs.drop idx).length = 0 := by rw [hdrop]; rfl
    simp only [List.length_drop] at hlen0; omega
  | cons hd tl ih =>
    rcases hd with ⟨cnt, val⟩
    intro idx pref s hdrop hidxLt hcanon hcap hcode hpc hx1 hx16 hx7 hx11 hx29 hx30 hinMem houtMem hpadMem
    have hhdEq : runs[idx]'hidxLt = (cnt, val) := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).1
    have hdropTl : runs.drop (idx + 1) = tl := by
      have h1 : runs.drop idx = (runs[idx]'hidxLt) :: runs.drop (idx + 1) := List.drop_eq_getElem_cons hidxLt
      rw [h1] at hdrop; exact (List.cons.inj hdrop).2
    have hcntBounds : 1 ≤ cnt ∧ cnt ≤ 255 := canonicalRuns255_all_bounds ((cnt, val) :: tl) hcanon 0 (by simp)
    have htlCanon : canonicalRuns255 tl := by
      cases tl with | nil => trivial | cons _ _ => exact hcanon.2.2
    have ha0 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 0#12 =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) := add_imm_zero _
    have ha1 : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 8#12 =
        IN_BASE + BitVec.ofNat 64 (16 + 16 * idx) := by
      have h8 : BitVec.signExtend 64 8#12 = 8#64 := rfl
      rw [h8, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- 57: LD x28, x7, 0
    have h57 : StepReg s .x28 (BitVec.ofNat 64 cnt) (CODE_BASE + BitVec.ofNat 64 (4 * 58)) {{ mem := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_LD s .x28 .x7 0#12 (fetch_at s 57 (.LD .x28 .x7 0#12) hcode hpc rfl (by decide))
        (by rw [hx7, ha0]; simpa [show 8 * (1 + 2 * idx) = 8 + 16 * idx by omega] using in_valid_dword (1 + 2 * idx) (by omega))
      rw [hx7, ha0, (hinMem idx hidxLt).1, hhdEq, hpc, pc_inc 57 (by decide)] at hs; exact hs
    rcases h57 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
    -- 58: LD x6, x7, 8
    have h58 : StepReg s1 .x6 (BitVec.ofNat 64 val.toNat) (CODE_BASE + BitVec.ofNat 64 (4 * 59)) {{ mem := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_LD s1 .x6 .x7 8#12 (fetch_at s1 58 (.LD .x6 .x7 8#12) (hcode1.trans hcode) hpc1 rfl (by decide))
        (by rw [hreg1, if_f (by decide), hx7, ha1]; simpa [show 8 * (2 + 2 * idx) = 16 + 16 * idx by omega] using in_valid_dword (2 + 2 * idx) (by omega))
      rw [hreg1, if_f (by decide), hx7, ha1, hmem1, (hinMem idx hidxLt).2, hhdEq, hpc1, pc_inc 58 (by decide)] at hs; exact hs
    rcases h58 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
    -- 59: ADDI x7, x7, 16
    have h59 : StepReg s2 .x7 (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (CODE_BASE + BitVec.ofNat 64 (4 * 60)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s2 .x7 .x7 16#12 (fetch_at s2 59 (.ADDI .x7 .x7 16#12) (hcode2.trans (hcode1.trans hcode)) hpc2 rfl (by decide))
      rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx7, hpc2, pc_inc 59 (by decide)] at hs
      have hv : IN_BASE + BitVec.ofNat 64 (8 + 16 * idx) + BitVec.signExtend 64 16#12 =
          IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by
        have h16 : BitVec.signExtend 64 16#12 = 16#64 := rfl
        rw [h16, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hv] at hs; exact hs
    rcases h59 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
    have hcode3_eq : s3.code = loadWords CODE_BASE candidateWords := hcode3.trans (hcode2.trans (hcode1.trans hcode))
    have hmem3_eq : s3.mem = s.mem := hmem3.trans (hmem2.trans hmem1)
    -- Inner loop 60..63 -> PC 64
    obtain ⟨s4, hrunIn, hpc4, hcode4, hcost4, _, hx29_4, hreg4, hpres4, hwr4⟩ :=
      rv64_dec_inner val cnt pref.length s3 hcntBounds.1 (by simp only [expandedLen] at hcap; omega)
        hcode3_eq hpc3
        (by rw [hreg3, if_f (by decide), hreg2, if_t rfl])
        (by rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl])
        (by rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx29])
    have hin4 : ∀ j (hj : j < runs.length),
        readDword s4.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
        readDword s4.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
      have hdisjByte : ∀ (a : Word), a.toNat < OUT_BASE.toNat → s4.mem a = s.mem a := by
        intro a ha
        rw [hpres4 a (fun k hk heq => by
          have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega), hmem3_eq]
      have hdisjDw : ∀ (off : Nat), off ≤ 8200 → readDword s4.mem (IN_BASE + BitVec.ofNat 64 off) = readDword s.mem (IN_BASE + BitVec.ofNat 64 off) := by
        intro off hoff
        have hb : ∀ t : Nat, t < 8 → s4.mem (IN_BASE + BitVec.ofNat 64 off + BitVec.ofNat 64 t) = s.mem (IN_BASE + BitVec.ofNat 64 off + BitVec.ofNat 64 t) := by
          intro t ht; apply hdisjByte
          have hi : IN_BASE.toNat = 0x40000000 := rfl; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho]; omega
        have hb0 : s4.mem (IN_BASE + BitVec.ofNat 64 off) = s.mem (IN_BASE + BitVec.ofNat 64 off) := by
          apply hdisjByte; have hi : IN_BASE.toNat = 0x40000000 := rfl; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho]; omega
        unfold readDword
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
      intro j hj
      rw [hdisjDw (8 + 16 * j) (by omega), hdisjDw (16 + 16 * j) (by omega)]
      exact hinMem j hj
    let pref' := pref ++ List.replicate cnt val
    have hprefLen : pref'.length = pref.length + cnt := by simp [pref']
    have hout4 : ∀ k (hk : k < pref'.length),
        readByte s4.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = (pref'[k]'hk).toBitVec := by
      intro k hk
      by_cases hkP : k < pref.length
      · have hne : ∀ t, t < cnt → OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 + pref.length + t) := by
          intro t ht heq
          have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
        unfold readByte
        rw [hpres4 _ hne, hmem3_eq]
        have hget : pref'[k]'hk = pref[k]'hkP := List.getElem_append_left hkP
        rw [hget]; exact houtMem k hkP
      · have hkT : k - pref.length < cnt := by rw [hprefLen] at hk; omega
        have heq : 8 + k = 8 + pref.length + (k - pref.length) := by omega
        rw [heq, hwr4 (k - pref.length) hkT]
        have hget : pref'[k]'hk = val := by
          simp only [pref', List.getElem_append_right (by omega : pref.length ≤ k), List.getElem_replicate]
        rw [hget]
    have hpad4 : ∀ k, pref'.length ≤ k → k < 520 →
        readByte s4.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8 := by
      intro k hk1 hk2
      have hne : ∀ t, t < cnt → OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 (8 + pref.length + t) := by
        intro t ht heq
        have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; rw [hprefLen] at hk1; omega
      unfold readByte
      rw [hpres4 _ hne, hmem3_eq]
      exact hpadMem k (by rw [hprefLen] at hk1; omega) hk2
    have hx7_4 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1)) := by
      rw [hreg4 .x7 (by decide) (by decide), hreg3, if_t rfl]
    have hx11_4 : s4.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
      rw [hreg4 .x11 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx11]
    have hx1_4 : s4.getReg .x1 = HALT_ADDR := by
      rw [hreg4 .x1 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx1]
    have hx16_4 : s4.getReg .x16 = OUT_BASE := by
      rw [hreg4 .x16 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx16]
    have hx30_4 : s4.getReg .x30 = BitVec.ofNat 64 (pref.length + expandedLen ((cnt, val) :: tl)) := by
      rw [hreg4 .x30 (by decide) (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx30]
    -- 64: BLTU x7, x11, dec_outer(57) (delta = -28)
    have hult64 : BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 + 16 * (idx + 1))) (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) =
        decide (idx + 1 < runs.length) := by
      unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
    have htlLen : tl.length = runs.length - (idx + 1) := by rw [← hdropTl, List.length_drop]
    by_cases hmore : idx + 1 < runs.length
    · have h64 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 57)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BLTU s4 .x7 .x11 (BitVec.ofInt 13 (-28))
          (fetch_at s4 64 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-28))) (hcode4.trans hcode3_eq) hpc4 rfl (by decide))
          (by decide) (fun _ => by rw [hpc4]; decide)
        rw [hx7_4, hx11_4, hult64, if_t (by simp [hmore]), hpc4] at hs
        have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 64) + BitVec.signExtend 64 (BitVec.ofInt 13 (-28)) =
            CODE_BASE + BitVec.ofNat 64 (4 * 57) := by decide
        rw [hdst] at hs; exact hs
      rcases h64 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
      obtain ⟨kSub, sFin, hrunSub, hpcFin, hx10Fin, hcostSub, hlenFin, hbytesFin, hpadFin⟩ :=
        ih (idx + 1) pref' s5 hdropTl hmore htlCanon (by rw [hprefLen]; simp only [expandedLen] at hcap; omega)
          (hcode5.trans (hcode4.trans hcode3_eq)) hpc5
          (by rw [hreg5, hx1_4]) (by rw [hreg5, hx16_4]) (by rw [hreg5, hx7_4]) (by rw [hreg5, hx11_4])
          (by rw [hreg5, hx29_4, hprefLen]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [hreg5, hx30_4, hprefLen]; simp only [expandedLen]; congr 1; omega)
          (by rw [hmem5]; exact hin4) (by rw [hmem5]; exact hout4) (by rw [hmem5]; exact hpad4)
      have hfullEq : pref ++ expandRuns ((cnt, val) :: tl) = pref' ++ expandRuns tl := by
        simp [pref', expandRuns, List.append_assoc]
      refine ⟨(3 + 4 * cnt) + (kSub + 1), sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_, ?_⟩
      · have hpre3 : stepN 3 s = some s3 := by
          rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_one, hs3]
        have hpre : stepN (3 + 4 * cnt) s = some s4 := stepN_trans hpre3 hrunIn
        have hpost : stepN (kSub + 1) s4 = some sFin := by rw [stepN_cons _ _ _ hs5]; exact hrunSub
        exact stepN_trans hpre hpost
      · rw [hcost5, hcost4, hcost3, hcost2, hcost1] at hcostSub
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                   expandedLen, List.length_cons] at hcostSub ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hfullEq]; exact hlenFin
      · intro k hk
        have hk' : k < (pref' ++ expandRuns tl).length := by rw [← hfullEq]; exact hk
        have hge : (pref ++ expandRuns ((cnt, val) :: tl))[k]'hk = (pref' ++ expandRuns tl)[k]'hk' := by
          simp only [hfullEq]
        rw [hge]; exact hbytesFin k hk'
      · intro k hk1 hk2
        rw [hfullEq] at hk1
        exact hpadFin k hk1 hk2
    · -- tl = [] -> PC 65 (dec_done)
      have htlNil : tl = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst htlNil
      have h64 : StepPC s4 (CODE_BASE + BitVec.ofNat 64 (4 * 65)) {{ branch := 1 }} := by
        apply mk_step_pc
        have hs := step_BLTU s4 .x7 .x11 (BitVec.ofInt 13 (-28))
          (fetch_at s4 64 (.BLTU .x7 .x11 (BitVec.ofInt 13 (-28))) (hcode4.trans hcode3_eq) hpc4 rfl (by decide))
          (by decide) (fun h => by rw [hx7_4, hx11_4, hult64] at h; simp [hmore] at h)
        rw [hx7_4, hx11_4, hult64, if_f (by simp [hmore]), hpc4, pc_inc 64 (by decide)] at hs; exact hs
      rcases h64 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
      obtain ⟨sFin, hrunDone, hpcFin, hx10Fin, hcostDone, hmemDone⟩ :=
        rv64_dec_done pref'.length s5 (hcode5.trans (hcode4.trans hcode3_eq)) hpc5
          (by rw [hreg5, hx1_4]) (by rw [hreg5, hx16_4])
          (by rw [hreg5, hx30_4, hprefLen]; simp only [expandedLen, Nat.add_zero])
      have hfullEq : pref ++ expandRuns [(cnt, val)] = pref' := by simp [pref', expandRuns]
      have hneHdr : ∀ k < 520, ∀ t < 8, OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE + BitVec.ofNat 64 t := by
        intro k hk t ht heq
        have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
      have hneHdr0 : ∀ k < 520, OUT_BASE + BitVec.ofNat 64 (8 + k) ≠ OUT_BASE := by
        intro k hk heq
        have hn := congrArg BitVec.toNat heq; have ho : OUT_BASE.toNat = 0x40004000 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho] at hn; omega
      refine ⟨(3 + 4 * cnt) + 4, sFin, ?_, hpcFin, hx10Fin, ?_, ?_, ?_, ?_⟩
      · have hpre3 : stepN 3 s = some s3 := by
          rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_one, hs3]
        have hpre : stepN (3 + 4 * cnt) s = some s4 := stepN_trans hpre3 hrunIn
        have hpost : stepN 4 s4 = some sFin := by rw [stepN_cons _ _ _ hs5]; exact hrunDone
        exact stepN_trans hpre hpost
      · rw [hcostDone, hcost5, hcost4, hcost3, hcost2, hcost1]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv,
                   expandedLen, List.length_singleton]
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rw [hfullEq, hmemDone, readDword_writeDword_same]
      · intro k hk
        have hk' : k < pref'.length := by rw [← hfullEq]; exact hk
        have hk520 : k < 520 := by rw [hprefLen] at hk'; simp only [expandedLen] at hcap; omega
        have hge : (pref ++ expandRuns [(cnt, val)])[k]'hk = pref'[k]'hk' := by
          simp only [hfullEq]
        rw [hge, hmemDone, hmem5]
        unfold readByte
        simp only [writeDword, writeByte, hneHdr0 k hk520,
                   hneHdr k hk520 1 (by omega), hneHdr k hk520 2 (by omega), hneHdr k hk520 3 (by omega),
                   hneHdr k hk520 4 (by omega), hneHdr k hk520 5 (by omega), hneHdr k hk520 6 (by omega),
                   hneHdr k hk520 7 (by omega), ↓reduceIte]
        exact hout4 k hk'
      · intro k hk1 hk2
        rw [hfullEq] at hk1
        rw [hmemDone, hmem5]
        unfold readByte
        simp only [writeDword, writeByte, hneHdr0 k hk2,
                   hneHdr k hk2 1 (by omega), hneHdr k hk2 2 (by omega), hneHdr k hk2 3 (by omega),
                   hneHdr k hk2 4 (by omega), hneHdr k hk2 5 (by omega), hneHdr k hk2 6 (by omega),
                   hneHdr k hk2 7 (by omega), ↓reduceIte]
        exact hpad4 k hk1 hk2

-- Unified decode execution for ANY well-typed run list (valid -> accept, invalid -> reject)
private theorem rv64_decode_all (runs : List (Nat × UInt8))
    (hrunsLen : runs.length ≤ 511) (hrb : ∀ r ∈ runs, r.1 < 256) :
    if validTail 256 0 0 runs = true then
      ∃ steps s',
        stepN steps (initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (candidateCostBound.eval (max (expandRuns runs).length runs.length)) ∧
        decodeExtRelateOut rleRelateSpec true s' = some (0#64, some (.bytes (expandRuns runs)))
    else
      ∃ steps s',
        stepN steps (initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (candidateCostBound.eval runs.length) ∧
        decodeExtRelateOut rleRelateSpec true s' = some (1#64, none) := by
  let s0 := initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := by change CODE_BASE = CODE_BASE + 0#64; simp
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx12_0 : s0.getReg .x12 = 1#64 := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hcost0 : s0.cost = CostVec.zero := rfl
  have hmem0 : s0.mem = initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) := by
    change initMemWords IN_BASE (encodeExtVal rleRelateSpec.structs [] (.array (.named "RleRun") 0 511) (runsToV3Val runs)) = _
    rw [encode_runs_eq]
  have hinLen : (BitVec.ofNat 64 runs.length :: flattenRunsWords runs).length = 1 + 2 * runs.length := by
    simp [flattenRunsWords_length]; omega
  have hmRd : readDword s0.mem IN_BASE = BitVec.ofNat 64 runs.length := by
    rw [hmem0]
    have h := readDword_initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) 0 (by simp) (by rw [hinLen]; omega)
    simpa using h
  have hinRuns : ∀ j (hj : j < runs.length),
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).1 ∧
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (16 + 16 * j)) = BitVec.ofNat 64 (runs[j]'hj).2.toNat := by
    intro j hj
    rw [hmem0]
    have h1 := readDword_initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) (1 + 2 * j)
      (by rw [hinLen]; omega) (by rw [hinLen]; omega)
    have h2 := readDword_initMemWords IN_BASE (BitVec.ofNat 64 runs.length :: flattenRunsWords runs) (2 + 2 * j)
      (by rw [hinLen]; omega) (by rw [hinLen]; omega)
    have e1 : 8 * (1 + 2 * j) = 8 + 16 * j := by omega
    have e2 : 8 * (2 + 2 * j) = 16 + 16 * j := by omega
    rw [e1] at h1; rw [e2] at h2
    have g := flattenRunsWords_getElem runs j hj
    have e1i : 1 + 2 * j = (2 * j) + 1 := by omega
    have e2i : 2 + 2 * j = (2 * j + 1) + 1 := by omega
    simp only [e1i, e2i, List.getElem_cons_succ] at h1 h2
    exact ⟨h1.trans g.1, h2.trans g.2⟩
  have hpad0 : ∀ k, k < 520 → readByte s0.mem (OUT_BASE + BitVec.ofNat 64 (8 + k)) = 0#8 := by
    intro k hk
    rw [hmem0]; unfold readByte initMemWords
    have hsub : (OUT_BASE + BitVec.ofNat 64 (8 + k) - IN_BASE).toNat = 16392 + k := by
      have hi : IN_BASE.toNat = 0x40000000 := rfl; have ho : OUT_BASE.toNat = 0x40004000 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, hi, ho]; omega
    rw [hsub]; dsimp only
    have hnone : (BitVec.ofNat 64 runs.length :: flattenRunsWords runs)[(16392 + k) / 8]? = none :=
      List.getElem?_eq_none (by rw [hinLen]; omega)
    rw [hnone]
  -- 0: BNE x12, x0, decode_entry(34) -> taken (x12 == 1)
  have h0 : StepPC s0 (CODE_BASE + BitVec.ofNat 64 (4 * 34)) {{ branch := 1 }} := by
    apply mk_step_pc
    have hs := step_BNE s0 .x12 .x0 136#13
      (fetch_at s0 0 (.BNE .x12 .x0 136#13) hcode0 hpc0 rfl (by decide))
      (by decide) (fun _ => by rw [hpc0]; decide)
    rw [hx12_0, MachineState.getReg_x0] at hs
    have h10 : (1#64 != 0#64) = true := rfl
    rw [h10, if_t rfl, hpc0] at hs
    have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 0) + BitVec.signExtend 64 136#13 =
        CODE_BASE + BitVec.ofNat 64 (4 * 34) := by decide
    rw [hdst] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 34: LD x5, x10, 0
  have h34 : StepReg s1 .x5 (BitVec.ofNat 64 runs.length) (CODE_BASE + BitVec.ofNat 64 (4 * 35)) {{ mem := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_LD s1 .x5 .x10 0#12 (fetch_at s1 34 (.LD .x5 .x10 0#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hreg1, hx10_0, add_imm_zero]; simpa using in_valid_dword 0 (by omega))
    rw [hreg1, hx10_0, add_imm_zero, hmem1, hmRd, hpc1, pc_inc 34 (by decide)] at hs; exact hs
  rcases h34 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 35: SLLI x11, x5, 4
  have h35 : StepReg s2 .x11 (BitVec.ofNat 64 (16 * runs.length)) (CODE_BASE + BitVec.ofNat 64 (4 * 36)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_SLLI s2 .x11 .x5 4#6 (fetch_at s2 35 (.SLLI .x11 .x5 4#6) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
    rw [hreg2, if_t rfl, hpc2, pc_inc 35 (by decide)] at hs
    have hv : BitVec.ofNat 64 runs.length <<< (4#6 : BitVec 6).toNat = BitVec.ofNat 64 (16 * runs.length) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have hsh : (2 ^ (4 % 2 ^ 6) : Nat) = 16 := rfl
      rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv] at hs; exact hs
  rcases h35 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 36: ADDI x7, x10, 8
  have h36 : StepReg s3 .x7 (IN_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 37)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s3 .x7 .x10 8#12 (fetch_at s3 36 (.ADDI .x7 .x10 8#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
    rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx10_0, hpc3, pc_inc 36 (by decide)] at hs
    have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
    rw [h8] at hs; exact hs
  rcases h36 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  -- 37: ADD x11, x7, x11
  have h37 : StepReg s4 .x11 (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) (CODE_BASE + BitVec.ofNat 64 (4 * 38)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADD s4 .x11 .x7 .x11 (fetch_at s4 37 (.ADD .x11 .x7 .x11) (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))) hpc4 rfl (by decide))
    rw [hreg4, if_t rfl, hreg4, if_f (by decide), hreg3, if_t rfl, hpc4, pc_inc 37 (by decide)] at hs
    have hv : IN_BASE + BitVec.ofNat 64 8 + BitVec.ofNat 64 (16 * runs.length) =
        IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hv] at hs; exact hs
  rcases h37 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  -- 38: ADDI x30, x0, 0
  have h38 : StepReg s5 .x30 (BitVec.ofNat 64 0) (CODE_BASE + BitVec.ofNat 64 (4 * 39)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s5 .x30 .x0 0#12 (fetch_at s5 38 (.ADDI .x30 .x0 0#12) (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0))))) hpc5 rfl (by decide))
    rw [MachineState.getReg_x0, add_imm_zero, hpc5, pc_inc 38 (by decide)] at hs; exact hs
  rcases h38 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have hcode6_eq : s6.code = loadWords CODE_BASE candidateWords :=
    hcode6.trans (hcode5.trans (hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))))
  have hmem6_eq : s6.mem = s0.mem :=
    hmem6.trans (hmem5.trans (hmem4.trans (hmem3.trans (hmem2.trans hmem1))))
  have hcost6_eq : s6.cost = {{ alu := 4, mem := 1, branch := 1, mulDiv := 0 }} := by
    rw [hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0]; rfl
  have hult39 : BitVec.ult (IN_BASE + BitVec.ofNat 64 8) (IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length)) =
      decide (0 < runs.length) := by
    unfold BitVec.ult; have hi : IN_BASE.toNat = 0x40000000 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi]; apply decide_eq_decide.mpr; omega
  have hx7_6 : s6.getReg .x7 = IN_BASE + BitVec.ofNat 64 8 := by
    rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl]
  have hx11_6 : s6.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 + 16 * runs.length) := by
    rw [hreg6, if_f (by decide), hreg5, if_t rfl]
  -- 39: BGEU x7, x11, dec_done(65) (delta = +104)
  cases runs with
  | nil =>
    simp only [validTail, ↓reduceIte]
    have h39 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 65)) {{ branch := 1 }} := by
      apply mk_step_pc
      have hs := step_BGEU s6 .x7 .x11 104#13 (fetch_at s6 39 (.BGEU .x7 .x11 104#13) hcode6_eq hpc6 rfl (by decide))
        (by decide) (fun _ => by rw [hpc6]; decide)
      rw [hx7_6, hx11_6, hult39] at hs
      simp only [List.length_nil, Nat.lt_irrefl, decide_false, Bool.not_false, ↓reduceIte, hpc6] at hs
      have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 39) + BitVec.signExtend 64 104#13 =
          CODE_BASE + BitVec.ofNat 64 (4 * 65) := by decide
      rw [hdst] at hs; exact hs
    rcases h39 with ⟨s7, hs7, hpc7, hcode7, _, hcost7, hreg7⟩
    obtain ⟨sFin, hrunD, hpcFin, hx10Fin, hcostD, hmemD⟩ :=
      rv64_dec_done 0 s7 (hcode7.trans hcode6_eq) hpc7
        (by rw [hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx1_0])
        (by rw [hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx16_0])
        (by rw [hreg7, hreg6, if_t rfl])
    refine ⟨10, sFin, ?_, hpcFin, ?_, ?_⟩
    · rw [show (10 : Nat) = ((((((3 + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
          stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
          stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7]
      exact hrunD
    · rw [hcostD, hcost7, hcost6_eq, candidateCostBound_eval]
      simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · exact decodeV3RelateOut_rle_dec sFin [] hx10Fin
        (decodeExtValFromMemAux_bytes sFin.mem [] (by decide)
          (by rw [hmemD, readDword_writeDword_same]; rfl) (fun _ hk => by cases hk) (fun _ _ hk => by simp at hk))
  | cons hd tl =>
    have h39 : StepPC s6 (CODE_BASE + BitVec.ofNat 64 (4 * 40)) {{ branch := 1 }} := by
      apply mk_step_pc
      have hs := step_BGEU s6 .x7 .x11 104#13 (fetch_at s6 39 (.BGEU .x7 .x11 104#13) hcode6_eq hpc6 rfl (by decide))
        (by decide) (fun h => by rw [hx7_6, hx11_6, hult39] at h; simp at h)
      rw [hx7_6, hx11_6, hult39] at hs
      have hpos : 0 < (hd :: tl).length := by simp
      simp only [hpos, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc6, pc_inc 39 (by decide)] at hs
      exact hs
    rcases h39 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
    -- 40: ADDI x12, x0, 256
    have h40 : StepReg s7 .x12 (BitVec.ofNat 64 256) (CODE_BASE + BitVec.ofNat 64 (4 * 41)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s7 .x12 .x0 256#12 (fetch_at s7 40 (.ADDI .x12 .x0 256#12) (hcode7.trans hcode6_eq) hpc7 rfl (by decide))
      rw [MachineState.getReg_x0, hpc7, pc_inc 40 (by decide)] at hs
      have hv : (0#64 : Word) + BitVec.signExtend 64 256#12 = BitVec.ofNat 64 256 := rfl
      rw [hv] at hs; exact hs
    rcases h40 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
    -- 41: ADDI x13, x0, 0
    have h41 : StepReg s8 .x13 (BitVec.ofNat 64 0) (CODE_BASE + BitVec.ofNat 64 (4 * 42)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s8 .x13 .x0 0#12 (fetch_at s8 41 (.ADDI .x13 .x0 0#12) (hcode8.trans (hcode7.trans hcode6_eq)) hpc8 rfl (by decide))
      rw [MachineState.getReg_x0, add_imm_zero, hpc8, pc_inc 41 (by decide)] at hs; exact hs
    rcases h41 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
    -- 42: ADDI x14, x0, 255
    have h42 : StepReg s9 .x14 255#64 (CODE_BASE + BitVec.ofNat 64 (4 * 43)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s9 .x14 .x0 255#12 (fetch_at s9 42 (.ADDI .x14 .x0 255#12) (hcode9.trans (hcode8.trans (hcode7.trans hcode6_eq))) hpc9 rfl (by decide))
      rw [MachineState.getReg_x0, hpc9, pc_inc 42 (by decide)] at hs
      have hv : (0#64 : Word) + BitVec.signExtend 64 255#12 = 255#64 := rfl
      rw [hv] at hs; exact hs
    rcases h42 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
    -- 43: ADDI x15, x0, 511
    have h43 : StepReg s10 .x15 511#64 (CODE_BASE + BitVec.ofNat 64 (4 * 44)) {{ alu := 1 }} := by
      apply mk_step_reg (by decide)
      have hs := step_ADDI s10 .x15 .x0 511#12 (fetch_at s10 43 (.ADDI .x15 .x0 511#12) (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans hcode6_eq)))) hpc10 rfl (by decide))
      rw [MachineState.getReg_x0, hpc10, pc_inc 43 (by decide)] at hs
      have hv : (0#64 : Word) + BitVec.signExtend 64 511#12 = 511#64 := rfl
      rw [hv] at hs; exact hs
    rcases h43 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
    have hcode11_eq : s11.code = loadWords CODE_BASE candidateWords :=
      hcode11.trans (hcode10.trans (hcode9.trans (hcode8.trans (hcode7.trans hcode6_eq))))
    have hmem11_eq : s11.mem = s0.mem :=
      hmem11.trans (hmem10.trans (hmem9.trans (hmem8.trans (hmem7.trans hmem6_eq))))
    have hcost11_eq : s11.cost = {{ alu := 8, mem := 1, branch := 2, mulDiv := 0 }} := by
      rw [hcost11, hcost10, hcost9, hcost8, hcost7, hcost6_eq]; rfl
    have hpre11 : stepN 11 s0 = some s11 := by
      rw [show (11 : Nat) = ((((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 by rfl,
          stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
          stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
          stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_one, hs11]
    have hval := rv64_dec_val_loop (hd :: tl) hrunsLen hrb (hd :: tl) 0 256 0 0 s11 rfl (by simp)
      (by decide) (by decide) (by decide) hcode11_eq hpc11
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx1_0])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hx7_6])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx10_0])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hx11_6])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl])
      (by rw [hreg11, if_f (by decide), hreg10, if_t rfl])
      (by rw [hreg11, if_t rfl])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, hx16_0])
      (by rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, hreg6, if_t rfl])
      (by rw [hmem11_eq]; exact hinRuns)
    by_cases hvt : validTail 256 0 0 (hd :: tl) = true
    · simp only [hvt, ↓reduceIte] at hval ⊢
      obtain ⟨hcanon, hexpLe⟩ := (validTail_init_iff (hd :: tl) hrb).mp hvt
      obtain ⟨kVal, sVal, hrunVal, hpcVal, hcodeVal, hmemVal, hcostVal, hx1V, hx10V, hx11V, hx16V, hx30V⟩ := hval
      have hcodeVal_eq : sVal.code = loadWords CODE_BASE candidateWords := hcodeVal.trans hcode11_eq
      have hmemVal_eq : sVal.mem = s0.mem := hmemVal.trans hmem11_eq
      -- 55: ADDI x7, x10, 8
      have h55 : StepReg sVal .x7 (IN_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 56)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI sVal .x7 .x10 8#12 (fetch_at sVal 55 (.ADDI .x7 .x10 8#12) hcodeVal_eq hpcVal rfl (by decide))
        rw [hx10V, hpcVal, pc_inc 55 (by decide)] at hs
        have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
        rw [h8] at hs; exact hs
      rcases h55 with ⟨sP1, hsP1, hpcP1, hcodeP1, hmemP1, hcostP1, hregP1⟩
      -- 56: ADDI x29, x16, 8
      have h56 : StepReg sP1 .x29 (OUT_BASE + BitVec.ofNat 64 8) (CODE_BASE + BitVec.ofNat 64 (4 * 57)) {{ alu := 1 }} := by
        apply mk_step_reg (by decide)
        have hs := step_ADDI sP1 .x29 .x16 8#12 (fetch_at sP1 56 (.ADDI .x29 .x16 8#12) (hcodeP1.trans hcodeVal_eq) hpcP1 rfl (by decide))
        rw [hregP1, if_f (by decide), hx16V, hpcP1, pc_inc 56 (by decide)] at hs
        have h8 : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 8 := rfl
        rw [h8] at hs; exact hs
      rcases h56 with ⟨sP2, hsP2, hpcP2, hcodeP2, hmemP2, hcostP2, hregP2⟩
      obtain ⟨kOut, sFin, hrunOut, hpcFin, hx10Fin, hcostOut, hlenFin, hbytesFin, hpadFin⟩ :=
        rv64_dec_outer (hd :: tl) hrunsLen (hd :: tl) 0 [] sP2 rfl (by simp) hcanon
          (by simpa using hexpLe) (hcodeP2.trans (hcodeP1.trans hcodeVal_eq)) hpcP2
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx1V])
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx16V])
          (by rw [hregP2, if_f (by decide), hregP1, if_t rfl])
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx11V])
          (by rw [hregP2, if_t rfl]; rfl)
          (by rw [hregP2, if_f (by decide), hregP1, if_f (by decide), hx30V]; simp)
          (by rw [hmemP2, hmemP1, hmemVal_eq]; exact hinRuns)
          (fun _ hk => by cases hk)
          (fun k _ hk => by rw [hmemP2, hmemP1, hmemVal_eq]; exact hpad0 k hk)
      refine ⟨((11 + kVal) + 2) + kOut, sFin, ?_, hpcFin, ?_, ?_⟩
      · have h2p : stepN 2 sVal = some sP2 := by rw [stepN_cons _ _ _ hsP1, stepN_one, hsP2]
        exact stepN_trans (stepN_trans (stepN_trans hpre11 hrunVal) h2p) hrunOut
      · rw [hcostP2, hcostP1] at hcostOut
        rw [hcost11_eq] at hcostVal
        have hmlen : (hd :: tl).length ≤ expandedLen (hd :: tl) :=
          canonicalRuns255_length_le_expandedLen (hd :: tl) hcanon
        have hsz : expandedLen (hd :: tl) ≤ max (expandRuns (hd :: tl)).length (hd :: tl).length := by
          rw [expandRuns_length]; exact Nat.le_max_left _ _
        rw [candidateCostBound_eval]
        simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostVal hcostOut ⊢
        exact ⟨by omega, by omega, by omega, by omega⟩
      · simp only [List.nil_append] at hlenFin hbytesFin hpadFin
        have hlenBs : (expandRuns (hd :: tl)).length ≤ 511 := by rw [expandRuns_length]; exact hexpLe
        exact decodeV3RelateOut_rle_dec sFin (expandRuns (hd :: tl)) hx10Fin
          (decodeExtValFromMemAux_bytes sFin.mem (expandRuns (hd :: tl)) hlenBs hlenFin hbytesFin
            (fun k hk1 hk2 => hpadFin k hk1 (by omega)))
    · have hvtF : validTail 256 0 0 (hd :: tl) = false := Bool.eq_false_iff.mpr hvt
      simp only [hvtF, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      obtain ⟨kVal, sFin, hrunVal, hpcFin, hx10Fin, hcostVal⟩ := hval
      refine ⟨11 + kVal, sFin, stepN_trans hpre11 hrunVal, hpcFin, ?_, decodeV3RelateOut_rle_rej sFin true hx10Fin⟩
      rw [hcost11_eq] at hcostVal
      rw [candidateCostBound_eval]
      simp only [CostVec.le, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at hcostVal ⊢
      exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## 5. Binary-Backed `extRelateRunBin` Equivalence & Exact Top-Level Challenge Theorems -/

private theorem runUntilHaltAux_of_stepN (k budget : Nat) :
    ∀ (s s' : MachineState),
      k ≤ budget →
      s.code HALT_ADDR = none →
      stepN k s = some s' →
      s'.pc = HALT_ADDR →
      runUntilHaltAux budget s = some s' := by
  induction k generalizing budget with
  | zero =>
    intro s s' _ _ hstep hpc
    simp only [stepN_zero, Option.some.injEq] at hstep
    subst hstep
    cases budget with
    | zero => simp [runUntilHaltAux, hpc]
    | succ b => simp [runUntilHaltAux, hpc]
  | succ m ih =>
    intro s s' hle hcode hstep hpc
    cases budget with
    | zero => omega
    | succ b =>
      unfold stepN at hstep
      cases hs : step s with
      | none => rw [hs] at hstep; cases hstep
      | some s1 =>
        rw [hs] at hstep; dsimp only at hstep
        have hne : s.pc ≠ HALT_ADDR := by
          intro heq
          have hnone : step s = none := by unfold step; rw [heq, hcode]
          rw [hnone] at hs; cases hs
        have hbq : (s.pc == HALT_ADDR) = false := beq_false_of_ne hne
        unfold runUntilHaltAux
        rw [hbq]; simp only [Bool.false_eq_true, ↓reduceIte, hs]
        have hcode1 : s1.code HALT_ADDR = none := by rw [step_code hs]; exact hcode
        exact ih b s1 s' (by omega) hcode1 hstep hpc

private theorem candidateCostBound_totalSteps_le (n m : Nat) (h : n ≤ m) :
    candidateCostBound.totalSteps n ≤ candidateCostBound.totalSteps m := by
  unfold CostBound.totalSteps
  rw [candidateCostBound_eval, candidateCostBound_eval]
  unfold CostVec.total; dsimp only
  omega

private theorem stepN_le_maxSteps {{s s' : MachineState}} {{k sz maxSz : Nat}}
    (hcost0 : s.cost = CostVec.zero)
    (hstep : stepN k s = some s')
    (hle : s'.cost.le (candidateCostBound.eval sz))
    (hsz : sz ≤ maxSz) :
    k ≤ candidateCostBound.totalSteps maxSz := by
  have htot := stepN_cost_total hstep
  rw [hcost0] at htot
  have hz : CostVec.zero.total = 0 := rfl
  rw [hz, Nat.zero_add] at htot
  have hleT : s'.cost.total ≤ candidateCostBound.totalSteps sz := by
    unfold CostBound.totalSteps CostVec.total
    have := hle.1; have := hle.2.1; have := hle.2.2.1; have := hle.2.2.2
    omega
  have hmono := candidateCostBound_totalSteps_le sz maxSz hsz
  omega

private theorem v3RelateRunBin_fwd_eq :
    (fun v => extRelateRunBin rleRelateSpec candidateWords candidateCostBound false v) = rleFwd := by
  funext v
  unfold extRelateRunBin
  dsimp only
  by_cases hty : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.lhs.ty = true
  · simp only [hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htyP : ExtVal.hasType rleRelateSpec.structs [] v (.bytes 0 511) := hty
    obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff v).mp htyP
    obtain ⟨hcan, hexp, hrunsLen'⟩ := rleEncode255_canonical_and_expand bs
    let runs := rleEncode255 bs
    have hrunsLen : runs.length ≤ 511 := by dsimp only [runs]; omega
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have := canonicalRuns255_all_bounds runs hcan i hi; omega
    obtain ⟨k, s', hstep, hpc, hcost, hdec⟩ := rv64_encode_exec bs runs hbsLen hrunsLen hrb rfl
    have hcodeNone : (initExtRelateState rleRelateSpec candidateWords false (.bytes bs)).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    have hszLe : max bs.length runs.length ≤ max (extRelateValSize (.bytes bs)) (max 511 511) := by
      simp only [extRelateValSize]; omega
    have hkLe : k ≤ candidateCostBound.totalSteps (max (extRelateValSize (.bytes bs)) (max 511 511)) :=
      stepN_le_maxSteps rfl hstep hcost hszLe
    have hrun := runUntilHaltAux_of_stepN k _ _ _ hkLe hcodeNone hstep hpc
    have hrngL : extTypeSizeRange rleRelateSpec.lhs.ty = (0, 511) := rfl
    have hrngR : extTypeSizeRange rleRelateSpec.rhs.ty = (0, 511) := rfl
    rw [hrngL, hrngR]; dsimp only
    rw [hrun]; dsimp only; rw [hdec]
    change some (runsToV3Val runs) = rleFwd (.bytes bs)
    unfold rleFwd; dsimp only; rw [if_t hbsLen]
  · have htyF : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.lhs.ty = false :=
      Bool.eq_false_iff.mpr hty
    simp only [Bool.false_eq_true, ↓reduceIte, htyF, Bool.not_false]
    cases v with
    | bytes bs =>
      have hgt : ¬ bs.length ≤ 511 := fun hle =>
        hty ((hasType_rleBytes_iff (.bytes bs)).mpr ⟨bs, rfl, hle⟩)
      unfold rleFwd; dsimp only; rw [if_f hgt]
    | _ => rfl

private theorem v3RelateRunBin_inv_eq :
    (fun v => extRelateRunBin rleRelateSpec candidateWords candidateCostBound true v) = rleInv := by
  funext v
  unfold extRelateRunBin
  dsimp only
  by_cases hty : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.rhs.ty = true
  · simp only [hty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have htyP : ExtVal.hasType rleRelateSpec.structs [] v (.array (.named "RleRun") 0 511) := hty
    obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff v).mp htyP
    have hall := rv64_decode_all runs hrunsLen hrb
    have hcodeNone : (initExtRelateState rleRelateSpec candidateWords true (runsToV3Val runs)).code HALT_ADDR = none :=
      loadWords_haltAddr_none candidateWords (by decide)
    have hrngL : extTypeSizeRange rleRelateSpec.lhs.ty = (0, 511) := rfl
    have hrngR : extTypeSizeRange rleRelateSpec.rhs.ty = (0, 511) := rfl
    rw [hrngL, hrngR]; dsimp only
    by_cases hvt : validTail 256 0 0 runs = true
    · simp only [hvt, ↓reduceIte] at hall
      obtain ⟨hcan, hexpLe⟩ := (validTail_init_iff runs hrb).mp hvt
      obtain ⟨k, s', hstep, hpc, hcost, hdec⟩ := hall
      have hszLe : max (expandRuns runs).length runs.length ≤
          max (extRelateValSize (runsToV3Val runs)) (max 511 511) := by
        rw [expandRuns_length]; simp only [extRelateValSize, runsToV3Val, List.length_map]; omega
      have hkLe := stepN_le_maxSteps rfl hstep hcost hszLe
      have hrun := runUntilHaltAux_of_stepN k _ _ _ hkLe hcodeNone hstep hpc
      rw [hrun]; dsimp only; rw [hdec]
      change some (.bytes (expandRuns runs)) = rleInv (runsToV3Val runs)
      simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb,
                 hrunsLen, (canonicalRuns255Bool_iff runs).mpr hcan, hexpLe,
                 decide_true, Bool.and_self, ↓reduceIte]
    · have hvtF : validTail 256 0 0 runs = false := Bool.eq_false_iff.mpr hvt
      simp only [hvtF, Bool.false_eq_true, ↓reduceIte] at hall
      obtain ⟨k, s', hstep, hpc, hcost, hdec⟩ := hall
      have hszLe : runs.length ≤ max (extRelateValSize (runsToV3Val runs)) (max 511 511) := by
        simp only [extRelateValSize, runsToV3Val, List.length_map]; omega
      have hkLe := stepN_le_maxSteps rfl hstep hcost hszLe
      have hrun := runUntilHaltAux_of_stepN k _ _ _ hkLe hcodeNone hstep hpc
      rw [hrun]; dsimp only; rw [hdec]
      change none = rleInv (runsToV3Val runs)
      have hcondF : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        exact hvt ((validTail_init_iff runs hrb).mpr ⟨(canonicalRuns255Bool_iff runs).mp ht.1.2, ht.2⟩)
      simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb, hcondF, Bool.false_eq_true, ↓reduceIte]
  · have htyF : ExtVal.hasTypeBool rleRelateSpec.structs rleRelateSpec.enums EXT_TYPE_FUEL v rleRelateSpec.rhs.ty = false :=
      Bool.eq_false_iff.mpr hty
    simp only [htyF, Bool.not_false, ↓reduceIte]
    unfold rleInv
    cases htr : v3ValToRuns? v with
    | none => rfl
    | some runs =>
      by_cases hcond : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases v with
        | arr xs =>
          obtain ⟨hxs, hrb⟩ := v3ValToRunsAux_sound xs runs htr
          exact absurd ((hasType_rleRuns_iff (.arr xs)).mpr ⟨runs, by simp [runsToV3Val, hxs], hcond.1.1, hrb⟩) hty
        | _ => simp [v3ValToRuns?] at htr
      · have hcondF : (decide (runs.length ≤ 511) && canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]

private theorem v3ValEqAux_runs_refl (runs : List (Nat × UInt8))
    (hrb : ∀ r ∈ runs, r.1 < 256) :
    extValEqAux 32 (runsToV3Val runs) (runsToV3Val runs) = some true := by
  unfold runsToV3Val extValEqAux
  induction runs with
  | nil => simp [extValEqAux.extValListEqAux]
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    have hn : n < 256 := hrb (n, b) (by simp)
    have hb : b.toNat < 256 := b.toNat_lt
    have hhd : extValEqAux 31 (rleRunVal (n, b)) (rleRunVal (n, b)) = some true := by
      unfold rleRunVal extValEqAux
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      unfold extValEqAux.extFieldListEqAux
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : extValEqAux 30 (.u8 n) (.u8 n) = some true := by
        unfold extValEqAux; simp [hn]
      have h2 : extValEqAux 30 (.u8 b.toNat) (.u8 b.toNat) = some true := by
        unfold extValEqAux; simp [hb]
      rw [h1]
      unfold extValEqAux.extFieldListEqAux
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h2]
      simp [extValEqAux.extFieldListEqAux]
    simp only [List.map_cons]
    unfold extValEqAux.extValListEqAux
    rw [hhd]
    exact ih (fun r hr => hrb r (by simp [hr]))

private theorem rle_total_correct :
    TotalCorrectExtSpec (.relate rleRelateSpec) candidateWords candidateCostBound := by
  apply totalCorrectExtSpec_relate_of_noSeed (d := rleRelateSpec) (by decide) (by decide) rfl candidateWords_noSeed
  · -- 1. Forward & inverse execution on all related pairs
    intro a b hrel
    obtain ⟨bs, runs, rfl, rfl, hbsLen, hrunsLen, hcanon, hexp⟩ := (v3RelateHolds_rle_iff a b).mp hrel
    have hrb : ∀ r ∈ runs, r.1 < 256 := by
      intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have := canonicalRuns255_all_bounds runs hcanon i hi; omega
    have henc : rleEncode255 bs = runs := by rw [← hexp]; exact rleEncode255_expandRuns runs hcanon
    have hsz : max (extRelateValSize (.bytes bs)) (extRelateValSize (runsToV3Val runs)) =
        max bs.length runs.length := by
      simp [extRelateValSize, runsToV3Val]
    rw [hsz]
    have hdec := rv64_decode_all runs hrunsLen hrb
    have hvt : validTail 256 0 0 runs = true :=
      (validTail_init_iff runs hrb).mpr ⟨hcanon, by rw [← expandRuns_length, hexp]; exact hbsLen⟩
    simp only [hvt, ↓reduceIte, hexp] at hdec
    exact ⟨rv64_encode_exec bs runs hbsLen hrunsLen hrb henc, hdec⟩
  · -- 2a. Reject invalid LHS (vacuous: every Bytes[0..511] has a canonical encoding in Array<RleRun>[0..511])
    intro a haTy hno
    obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff a).mp haTy
    obtain ⟨hcan, hexp, hlenR⟩ := rleEncode255_canonical_and_expand bs
    exact absurd ⟨runsToV3Val (rleEncode255 bs),
      (v3RelateHolds_rle_iff _ _).mpr ⟨bs, rleEncode255 bs, rfl, rfl, hbsLen, by omega, hcan, hexp⟩⟩ hno
  · -- 2b. Reject invalid / non-canonical RHS with status = 1#64 within cb
    intro b hbTy hno
    obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff b).mp hbTy
    have hvtF : validTail 256 0 0 runs = false := by
      apply Bool.eq_false_iff.mpr; intro hvt
      obtain ⟨hcan, hexpLe⟩ := (validTail_init_iff runs hrb).mp hvt
      exact hno ⟨.bytes (expandRuns runs),
        (v3RelateHolds_rle_iff _ _).mpr ⟨expandRuns runs, runs, rfl, rfl, by rw [expandRuns_length]; exact hexpLe, hrunsLen, hcan, rfl⟩⟩
    have hdec := rv64_decode_all runs hrunsLen hrb
    simp only [hvtF, Bool.false_eq_true, ↓reduceIte] at hdec
    simpa [extRelateValSize, runsToV3Val] using hdec
  · -- 3. Binary-backed RoundTripSound
    rw [v3RelateRunBin_fwd_eq, v3RelateRunBin_inv_eq]
    exact rle_roundTripSound
  · -- 4. Declared roundtrip clauses (encode_then_decode & decode_then_encode)
    intro rt hrt
    dsimp only
    rw [v3RelateRunBin_fwd_eq, v3RelateRunBin_inv_eq]
    let envRt : ExtEnv :=
      {{ vars := [], oldVars := [], defs := rleRelateSpec.defs, structs := rleRelateSpec.structs,
         enums := [], relateFwd := some rleFwd, relateInv := some rleInv }}
    change evalExtPred envRt rt.body
    simp only [rleRelateSpec, List.mem_cons, List.not_mem_nil, or_false] at hrt
    rcases hrt with rfl | rfl
    · -- encode_then_decode: forall b : Bytes[0..511]: decode(encode(b)) == b
      unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      simp only [↓reduceIte]
      intro v hv
      obtain ⟨bs, rfl, hbsLen⟩ := (hasType_rleBytes_iff v).mp hv
      unfold evalExtPredValAux
      change evalExtExpr 255 (envRt.bind "b" (.bytes bs)) (.binOp .eq (.call "decode" [.call "encode" [.var "b"]]) (.var "b")) = .bool true
      obtain ⟨hcan, hexp, hlenR⟩ := rleEncode255_canonical_and_expand bs
      have hrb : ∀ r ∈ rleEncode255 bs, r.1 < 256 := by
        intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
        have := canonicalRuns255_all_bounds _ hcan i hi; omega
      have hfwd : rleFwd (.bytes bs) = some (runsToV3Val (rleEncode255 bs)) := by simp [rleFwd, hbsLen]
      have hinv : rleInv (runsToV3Val (rleEncode255 bs)) = some (.bytes bs) := by
        have hlenE : expandedLen (rleEncode255 bs) ≤ 511 := by rw [← expandRuns_length, hexp]; exact hbsLen
        simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs _ hrb,
                   show (rleEncode255 bs).length ≤ 511 by omega, (canonicalRuns255Bool_iff _).mpr hcan,
                   hlenE, decide_true, Bool.and_self, ↓reduceIte, hexp]
      let envB := envRt.bind "b" (.bytes bs)
      have hvarB : ∀ f, evalExtExpr (f + 1) envB (.var "b") = .bytes bs := fun _ => rfl
      have hencE : evalExtExpr 253 envB (.call "encode" [.var "b"]) = runsToV3Val (rleEncode255 bs) := by
        change (match evalExtExpr 252 envB (.var "b") with | ExtVal.err => ExtVal.err | v => (rleFwd v).getD ExtVal.err) = _
        rw [hvarB 251]; dsimp only; rw [hfwd]; rfl
      have hdecE : evalExtExpr 254 envB (.call "decode" [.call "encode" [.var "b"]]) = .bytes bs := by
        change (match evalExtExpr 253 envB (.call "encode" [.var "b"]) with | ExtVal.err => ExtVal.err | v => (rleInv v).getD ExtVal.err) = _
        rw [hencE]; dsimp only [runsToV3Val]; rw [show ExtVal.arr ((rleEncode255 bs).map rleRunVal) = runsToV3Val (rleEncode255 bs) from rfl, hinv]; rfl
      change evalExtExpr 255 envB (.binOp .eq (.call "decode" [.call "encode" [.var "b"]]) (.var "b")) = .bool true
      unfold evalExtExpr
      rw [hdecE, hvarB 253]
      simp [extValEqAux]
    · -- decode_then_encode: forall r : Array<RleRun>[0..511]: (canonical_runs(r) && expanded_len(r) <= 511) -> encode(decode(r)) == r
      unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
      simp only [↓reduceIte]
      intro v hv
      obtain ⟨runs, rfl, hrunsLen, hrb⟩ := (hasType_rleRuns_iff v).mp hv
      unfold evalExtPredValAux
      simp only [↓reduceIte]
      let envR := envRt.bind "r" (runsToV3Val runs)
      have hvarR : ∀ f, evalExtExpr (f + 1) envR (.var "r") = runsToV3Val runs := fun _ => rfl
      have hcanE : evalExtExpr 253 envR (.call "canonical_runs" [.var "r"]) = .bool (canonicalRuns255Bool runs) :=
        eval_canonical_runs_call 242 envR runs (.var "r") rfl rfl rfl rfl hrunsLen hrb
      have hexpE : evalExtExpr 252 envR (.call "expanded_len" [.var "r"]) = .u64 (BitVec.ofNat 64 (expandedLen runs)) :=
        eval_expanded_len_call 246 envR runs (.var "r") rfl rfl rfl rfl hrunsLen hrb
      have hleE : evalExtExpr 253 envR (.binOp .le (.call "expanded_len" [.var "r"]) (.u64Lit 511#64)) =
          .bool (decide (expandedLen runs ≤ 511)) := by
        change evalExtExpr 253 envR _ = _
        unfold evalExtExpr; rw [hexpE]
        have h511 : evalExtExpr 252 envR (.u64Lit 511#64) = .u64 511#64 := rfl
        rw [h511]; unfold extValOrd; dsimp only
        have hexpBound := expandedLen_le_of_lt256 runs hrb
        simp only [BitVec.toNat_ofNat, Int.ofNat_eq_natCast, Nat.mod_eq_of_lt (by omega : expandedLen runs < 2 ^ 64)]
        apply congrArg ExtVal.bool; apply decide_eq_decide.mpr; omega
      have hguardE : evalExtExpr 254 envR
          (.binOp .and (.call "canonical_runs" [.var "r"]) (.binOp .le (.call "expanded_len" [.var "r"]) (.u64Lit 511#64))) =
          .bool (canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511)) := by
        change evalExtExpr 254 envR _ = _
        unfold evalExtExpr; rw [hcanE, hleE]
        cases canonicalRuns255Bool runs <;> rfl
      change evalExtExpr 255 envR _ = .bool true
      unfold evalExtExpr
      rw [hguardE]
      cases hgb : (canonicalRuns255Bool runs && decide (expandedLen runs ≤ 511))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hgb
        have hcan : canonicalRuns255 runs := (canonicalRuns255Bool_iff runs).mp hgb.1
        have hexpLe : expandedLen runs ≤ 511 := hgb.2
        have hinv : rleInv (runsToV3Val runs) = some (.bytes (expandRuns runs)) := by
          simp only [rleInv, v3ValToRuns?, runsToV3Val, v3ValToRunsAux_runs runs hrb,
                     hrunsLen, hgb.1, hexpLe, decide_true, Bool.and_self, ↓reduceIte]
        have hfwd : rleFwd (.bytes (expandRuns runs)) = some (runsToV3Val runs) := by
          simp only [rleFwd, expandRuns_length, hexpLe, ↓reduceIte, rleEncode255_expandRuns runs hcan]
        have hdecE : evalExtExpr 252 envR (.call "decode" [.var "r"]) = .bytes (expandRuns runs) := by
          change (match evalExtExpr 251 envR (.var "r") with | ExtVal.err => ExtVal.err | v => (rleInv v).getD ExtVal.err) = _
          rw [hvarR 250]; dsimp only [runsToV3Val]; rw [show ExtVal.arr (runs.map rleRunVal) = runsToV3Val runs from rfl, hinv]; rfl
        have hencE : evalExtExpr 253 envR (.call "encode" [.call "decode" [.var "r"]]) = runsToV3Val runs := by
          change (match evalExtExpr 252 envR (.call "decode" [.var "r"]) with | ExtVal.err => ExtVal.err | v => (rleFwd v).getD ExtVal.err) = _
          rw [hdecE]; dsimp only; rw [hfwd]; rfl
        have hrhsE : evalExtExpr 254 envR (.binOp .eq (.call "encode" [.call "decode" [.var "r"]]) (.var "r")) = .bool true := by
          change evalExtExpr 254 envR _ = _
          unfold evalExtExpr; rw [hencE, hvarR 252, v3ValEqAux_runs_refl runs hrb]
        rw [hrhsE]

private theorem rle_budget_ok :
    WithinBudgetExtSpec (.relate rleRelateSpec) rleDeploy candidateCostBound := by
  refine ⟨by decide, by decide, by decide, ?_, trivial, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, trivial, trivial, trivial⟩
  all_goals
    intro n _ _
    unfold CostBound.totalSteps
    rw [candidateCostBound_eval]
    unfold CostVec.total BudgetExpr.eval ceilDiv
    dsimp only [rleDeploy]
    have h10 : ((1 : Nat) == 0) = false := rfl
    simp only [h10, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one,
               Nat.zero_mul, Nat.add_zero]
    omega

private theorem rle_non_vacuous :
    NonVacuousExt (.relate rleRelateSpec) := by
  refine ⟨by decide,
          (fun _ _ _ _ _ hr => by cases hr),
          ⟨.bytes [], runsToV3Val [],
            (v3RelateHolds_rle_iff _ _).mpr ⟨[], [], rfl, rfl, by decide, by decide, trivial, rfl⟩⟩,
          ⟨.bytes [0], runsToV3Val [],
            (fun _ hp => by cases hp),
            (hasType_rleBytes_iff _).mpr ⟨[0], rfl, by decide⟩,
            (hasType_rleRuns_iff _).mpr ⟨[], rfl, by decide, fun _ h => by cases h⟩,
            (fun _ hr => by cases hr),
            fun hrel => by
              obtain ⟨bs, runs, h1, h2, _, _, _, hexp⟩ := (v3RelateHolds_rle_iff _ _).mp hrel
              cases h1
              have hrunsNil : runs = [] := by
                have := ExtVal.arr.inj h2
                exact List.eq_nil_of_length_eq_zero (by simpa [runsToV3Val] using (congrArg List.length this).symm)
              subst hrunsNil
              cases hexp⟩⟩

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) candidateWords candidateCostBound :=
  rle_total_correct

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ({spec_term}) ({deploy_term}) candidateCostBound :=
  rle_budget_ok

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ({spec_term}) :=
  rle_non_vacuous
"""


def _pack_bytes_u64(bs: bytes) -> List[int]:
    words = [len(bs)]
    for off in range(0, len(bs), 8):
        chunk = bs[off:off + 8].ljust(8, b"\x00")
        words.append(struct.unpack("<Q", chunk)[0])
    return words


def _unpack_bytes_u64(words: Sequence[int]) -> bytes:
    n = words[0]
    raw = b"".join(struct.pack("<Q", w & MASK64) for w in words[1:])
    return raw[:n]


def _ref_rle_encode_255(bs: bytes) -> List[Tuple[int, int]]:
    if not bs:
        return []
    runs: List[Tuple[int, int]] = []
    cur, cnt = bs[0], 1
    for b in bs[1:]:
        if b == cur and cnt < 255:
            cnt += 1
        else:
            runs.append((cnt, cur))
            cur, cnt = b, 1
    runs.append((cnt, cur))
    return runs


def verify_rle_codec_qemu(words: Sequence[int]) -> str:
    test_vectors: List[bytes] = [
        b"",
        b"\x42",
        b"AAABBBCCDDDD",
        bytes([0xAB]) * 255,
        bytes([0xAB]) * 256,
        bytes([0x5A]) * 255 + bytes([0x11]) * 200 + bytes([0xFF]) * 56,  # 511B max
        bytes(i % 256 for i in range(256)) + bytes((i + 1) % 256 for i in range(255)),  # 511 alternating runs (max!)
    ]
    for raw in test_vectors:
        expected_runs = _ref_rle_encode_255(raw)
        assert len(raw) <= 511 and len(expected_runs) <= 511
        # Encode (cmd = 0)
        enc_in = _pack_bytes_u64(raw)
        out_w = 1 + 2 * len(expected_runs)
        st, _, _, enc_out, _ = run_machine_qemu(words, enc_in, cmd=0, out_words=out_w)
        assert st == 0, f"encode failed status={st}"
        assert enc_out[0] == len(expected_runs)
        got_runs = [(enc_out[1 + 2 * i], enc_out[2 + 2 * i]) for i in range(enc_out[0])]
        assert got_runs == expected_runs, f"encode mismatch: {got_runs[:5]} != {expected_runs[:5]}"

        # Decode (cmd = 1)
        dec_out_w = 1 + (len(raw) + 7) // 8
        st2, _, _, dec_out, _ = run_machine_qemu(words, enc_out, cmd=1, out_words=dec_out_w)
        assert st2 == 0, f"decode failed status={st2}"
        got_raw = _unpack_bytes_u64(dec_out)
        assert got_raw == raw, f"decode roundtrip mismatch len={len(raw)}"

    # Invalid / non-canonical decode rejections (status == 1)
    invalid_runs: List[Tuple[str, List[int]]] = [
        ("zero_run_len", [1, 0, 65]),
        ("unmerged_adjacent", [2, 2, 65, 3, 65]),
        ("expanded_overflow_512", [3, 255, 1, 255, 2, 2, 3]),
    ]
    for label, bad_in in invalid_runs:
        st_bad, _, _, _, _ = run_machine_qemu(words, bad_in, cmd=1, out_words=1)
        assert st_bad == 1, f"invalid decode {label} expected status=1, got {st_bad}"

    total = len(test_vectors) * 2 + len(invalid_runs)
    return (
        f"{total} live QEMU checks ({len(test_vectors)} encode + {len(test_vectors)} decode round-trips "
        f"incl. 0B, 255/256B split, 511B max, 511-run max + {len(invalid_runs)} invalid decode rejections)"
    )


# ---------------------------------------------------------------------------
# Target 3: `optics_pbr_cel_pixel` (`cas_seed/e2e_proofs/domains/optics_pbr_cel_pixel.wrela`)
# ---------------------------------------------------------------------------
# 130-word straight-line branchless RV64IM fixed-point PBR + Cel-Shaded pixel stream:
#   Inputs at IN_BASE (39 words = 312 B):
#     [0..2]   prev_band, prev_lum, frame_index
#     [3..5]   sample.normal.(x,y,z)
#     [6..8]   sample.view_dir.(x,y,z)
#     [9..11]  sample.light_dir.(x,y,z)
#     [12..14] sample.light_rad.(r,g,b)
#     [15..17] sample.mat.albedo.(r,g,b)
#     [18..19] sample.mat.roughness, sample.mat.metallic
#     [20]     palette.band_count
#     [21..24] palette.thresholds[0..3]
#     [25..36] palette.palette[0..3].(r,g,b)
#     [37..38] palette.rim_edge_cutoff, palette.hysteresis
#   Outputs at OUT_BASE (12 words = 96 B):
#     [0..2]   next prev_band, next prev_lum, next frame_index
#     [3..5]   radiance.(r,g,b)
#     [6..8]   pixel.(r,g,b)
#     [9]      band
#     [10..11] lum_real.(num=lum, den=65536)

OPTICS_PIXEL_COST = LinearCost(0, 61, 0, 40, 0, 1, 0, 28)  # total = 130 <= 512


def build_optics_pixel_words() -> List[int]:
    w: List[int] = [
        # Stage 1 (PC 0..19): constants, ndotl = dot3(normal, light_dir), cosPos in x12
        LUI(31, 16),              # 0:  x31 = 65536
        ADDI(30, 0, 625),         # 1:  x30 = 625
        SLLI(30, 30, 4),          # 2:  x30 = 10000
        LD(5, 10, 24),            # 3:  x5  = nx
        LD(6, 10, 32),            # 4:  x6  = ny
        LD(7, 10, 40),            # 5:  x7  = nz
        LD(28, 10, 72),           # 6:  x28 = lx
        LD(29, 10, 80),           # 7:  x29 = ly
        LD(11, 10, 88),           # 8:  x11 = lz
        MUL(28, 5, 28),           # 9:  nx*lx
        DIV(28, 28, 31),          # 10: (nx*lx)/65536
        MUL(29, 6, 29),           # 11: ny*ly
        DIV(29, 29, 31),          # 12: (ny*ly)/65536
        MUL(11, 7, 11),           # 13: nz*lz
        DIV(11, 11, 31),          # 14: (nz*lz)/65536
        ADD(12, 28, 29),          # 15: t0 + t1
        ADD(12, 12, 11),          # 16: x12 = ndotl
        SLT(28, 12, 0),           # 17: x28 = (ndotl < 0)
        ADDI(28, 28, -1),         # 18: 0 if neg else -1
        AND(12, 12, 28),          # 19: x12 = cosPos

        # Stage 2 (PC 20..35): ndotv = dot3(normal, view_dir), mask_not_sil in x17
        LD(28, 10, 48),           # 20: x28 = vx
        LD(29, 10, 56),           # 21: x29 = vy
        LD(11, 10, 64),           # 22: x11 = vz
        MUL(28, 5, 28),           # 23: nx*vx
        DIV(28, 28, 31),          # 24: (nx*vx)/65536
        MUL(29, 6, 29),           # 25: ny*vy
        DIV(29, 29, 31),          # 26: (ny*vy)/65536
        MUL(11, 7, 11),           # 27: nz*vz
        DIV(11, 11, 31),          # 28: (nz*vz)/65536
        ADD(13, 28, 29),          # 29: v0 + v1
        ADD(13, 13, 11),          # 30: x13 = ndotv
        LD(28, 10, 296),          # 31: x28 = rim
        SLT(29, 13, 0),           # 32: ndotv < 0
        SLT(28, 28, 13),          # 33: rim < ndotv
        OR(28, 29, 28),           # 34: not_sil
        SUB(17, 0, 28),           # 35: x17 = -1 if not_sil else 0

        # Stage 3 (PC 36..56): lambert_radiance -> x5,x6,x7 and OUT+24,32,40
        LD(5, 10, 120),           # 36: ar
        LD(28, 10, 96),           # 37: lr
        MUL(5, 5, 28),            # 38: ar*lr
        DIV(5, 5, 31),            # 39: (ar*lr)/65536
        MUL(5, 5, 12),            # 40: * cosPos
        DIV(5, 5, 31),            # 41: x5 = rad.r
        SD(16, 5, 24),            # 42: OUT+24 = rad.r
        LD(6, 10, 128),           # 43: ag
        LD(28, 10, 104),          # 44: lg
        MUL(6, 6, 28),            # 45: ag*lg
        DIV(6, 6, 31),            # 46: (ag*lg)/65536
        MUL(6, 6, 12),            # 47: * cosPos
        DIV(6, 6, 31),            # 48: x6 = rad.g
        SD(16, 6, 32),            # 49: OUT+32 = rad.g
        LD(7, 10, 136),           # 50: ab
        LD(28, 10, 112),          # 51: lb
        MUL(7, 7, 28),            # 52: ab*lb
        DIV(7, 7, 31),            # 53: (ab*lb)/65536
        MUL(7, 7, 12),            # 54: * cosPos
        DIV(7, 7, 31),            # 55: x7 = rad.b
        SD(16, 7, 40),            # 56: OUT+40 = rad.b

        # Stage 4 (PC 57..70): luminance -> x18 and OUT+8,80,88
        ADDI(28, 0, 1063),        # 57: 1063
        SLLI(28, 28, 1),          # 58: 2126
        MUL(5, 5, 28),            # 59: rad.r * 2126
        ADDI(28, 0, 447),         # 60: 447
        SLLI(28, 28, 4),          # 61: 7152
        MUL(6, 6, 28),            # 62: rad.g * 7152
        ADDI(28, 0, 722),         # 63: 722
        MUL(7, 7, 28),            # 64: rad.b * 722
        ADD(18, 5, 6),            # 65: r*2126 + g*7152
        ADD(18, 18, 7),           # 66: + b*722
        DIV(18, 18, 30),          # 67: x18 = lum
        SD(16, 18, 8),            # 68: OUT+8  = next prev_lum
        SD(16, 18, 80),           # 69: OUT+80 = lum_real.num
        SD(16, 31, 88),           # 70: OUT+88 = lum_real.den (65536)

        # Stage 5 (PC 71..95): quantize_band + clamp -> x19
        LD(14, 10, 160),          # 71: x14 = bc
        LD(28, 10, 168),          # 72: th0
        SLT(28, 18, 28),          # 73: lum < th0
        XORI(19, 28, 1),          # 74: ge0
        LD(28, 10, 176),          # 75: th1
        SLT(28, 18, 28),          # 76: lum < th1
        XORI(28, 28, 1),          # 77: ge1
        ADD(19, 19, 28),          # 78: ge0 + ge1
        LD(28, 10, 184),          # 79: th2
        SLT(28, 18, 28),          # 80: lum < th2
        XORI(28, 28, 1),          # 81: ge2
        ADDI(29, 0, 2),           # 82: 2
        SLTU(29, 29, 14),         # 83: 2 < bc
        AND(28, 28, 29),          # 84: ge2 & (2 < bc)
        ADD(19, 19, 28),          # 85: + term2
        LD(28, 10, 192),          # 86: th3
        SLT(28, 18, 28),          # 87: lum < th3
        XORI(28, 28, 1),          # 88: ge3
        ADDI(29, 0, 3),           # 89: 3
        SLTU(29, 29, 14),         # 90: 3 < bc
        AND(28, 28, 29),          # 91: ge3 & (3 < bc)
        ADD(19, 19, 28),          # 92: x19 = raw_band
        SLTU(28, 19, 14),         # 93: raw_band < bc
        XORI(28, 28, 1),          # 94: raw_band >= bc
        SUB(19, 19, 28),          # 95: x19 = clamped_band

        # Stage 6 (PC 96..110): temporal hysteresis -> x21 and OUT+0,72
        LD(20, 10, 0),            # 96:  x20 = prev_band
        LD(28, 10, 8),            # 97:  x28 = prev_lum
        SUB(28, 18, 28),          # 98:  delta = lum - prev_lum
        SLT(29, 28, 0),           # 99:  delta < 0
        SUB(29, 0, 29),           # 100: neg mask (-1 if neg else 0)
        XOR(28, 28, 29),          # 101: delta ^ neg
        SUB(28, 28, 29),          # 102: abs_delta
        LD(29, 10, 304),          # 103: hyst
        SLT(28, 28, 29),          # 104: abs_delta < hyst
        SUB(28, 0, 28),           # 105: keep mask
        XOR(21, 20, 19),          # 106: prev_band ^ clamped
        AND(21, 21, 28),          # 107: & keep_mask
        XOR(21, 19, 21),          # 108: x21 = band
        SD(16, 21, 0),            # 109: OUT+0  = next prev_band
        SD(16, 21, 72),           # 110: OUT+72 = out band

        # Stage 7 (PC 111..128): pixel = sil ? 0 : palette[band], frame_index+1, ret 0
        SLLI(28, 21, 4),          # 111: 16 * band
        SLLI(29, 21, 3),          # 112: 8 * band
        ADD(28, 28, 29),          # 113: 24 * band
        ADD(28, 10, 28),          # 114: IN_BASE + 24 * band
        LD(5, 28, 200),           # 115: pal[band].r
        LD(6, 28, 208),           # 116: pal[band].g
        LD(7, 28, 216),           # 117: pal[band].b
        AND(5, 5, 17),            # 118: pix.r
        AND(6, 6, 17),            # 119: pix.g
        AND(7, 7, 17),            # 120: pix.b
        SD(16, 5, 48),            # 121: OUT+48 = pix.r
        SD(16, 6, 56),            # 122: OUT+56 = pix.g
        SD(16, 7, 64),            # 123: OUT+64 = pix.b
        LD(28, 10, 16),           # 124: frame_index
        ADDI(28, 28, 1),          # 125: frame_index + 1
        SD(16, 28, 16),           # 126: OUT+16 = next frame_index
        ADDI(10, 0, 0),           # 127: x10 = 0
        ADDI(12, 0, 0),           # 128: x12 = 0 (effect-free stream ABI)
        JALR(0, 1, 0),            # 129: return to HALT_ADDR
    ]
    assert len(w) == 130
    return w


def generate_optics_pixel_solution(spec_term: str, deploy_term: str, words: Sequence[int]) -> str:
    prefix = "WrelaCore.Constitution.ExtendedSpec.ExtSpec.stream "
    assert spec_term.startswith(prefix), f"unexpected stream spec_term: {spec_term[:80]}"
    stream_body = spec_term[len(prefix):]
    words_lit = fmt_words_lean(words)
    cost_lit = OPTICS_PIXEL_COST.to_lean_literal()
    return f"""import WrelaCore.Constitution.ExtendedSpec
import WrelaTargets.Domains.PhysicsBridge

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaTargets.Domains.PhysicsBridge
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.DataAndStreams

def candidateWords : List (BitVec 32) := {words_lit}

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lit}

theorem candidate_words_exact :
    candidateWords = {words_lit} := rfl

theorem candidate_cost_exact :
    candidateCostBound = {cost_lit} := rfl

private def opticsStreamSpec : ExtStreamSpec := {stream_body}

private def opticsDeploy : DeployBudgetExtSpec := {deploy_term}

/-! ## 1. Domain Model, Exact Fixed-Point Math, & ABI Layout -/

private def vec3Val (x y z : Int) : ExtVal :=
  .structVal "Vec3" [("x", .fixed 65536 x), ("y", .fixed 65536 y), ("z", .fixed 65536 z)]

private def rgbVal (r g b : Int) : ExtVal :=
  .structVal "SpectrumRGB" [("r", .fixed 65536 r), ("g", .fixed 65536 g), ("b", .fixed 65536 b)]

private def matVal (ar ag ab rough met : Int) : ExtVal :=
  .structVal "MaterialPBR" [("albedo", rgbVal ar ag ab), ("roughness", .fixed 65536 rough), ("metallic", .fixed 65536 met)]

private structure OpticsIn where
  pb : Word
  pl : Int
  fi : Word
  nx : Int
  ny : Int
  nz : Int
  vx : Int
  vy : Int
  vz : Int
  lx : Int
  ly : Int
  lz : Int
  lr : Int
  lg : Int
  lb : Int
  ar : Int
  ag : Int
  ab : Int
  rough : Int
  met : Int
  bc : Word
  t0 : Int
  t1 : Int
  t2 : Int
  t3 : Int
  p0r : Int
  p0g : Int
  p0b : Int
  p1r : Int
  p1g : Int
  p1b : Int
  p2r : Int
  p2g : Int
  p2b : Int
  p3r : Int
  p3g : Int
  p3b : Int
  rim : Int
  hyst : Int

namespace OpticsIn

def sampleVal (x : OpticsIn) : ExtVal :=
  .structVal "SurfaceSample"
    [("normal", vec3Val x.nx x.ny x.nz),
     ("view_dir", vec3Val x.vx x.vy x.vz),
     ("light_dir", vec3Val x.lx x.ly x.lz),
     ("light_rad", rgbVal x.lr x.lg x.lb),
     ("mat", matVal x.ar x.ag x.ab x.rough x.met)]

def paletteVal (x : OpticsIn) : ExtVal :=
  .structVal "CelPalette"
    [("band_count", .u64 x.bc),
     ("thresholds", .arr [.fixed 65536 x.t0, .fixed 65536 x.t1, .fixed 65536 x.t2, .fixed 65536 x.t3]),
     ("palette", .arr [rgbVal x.p0r x.p0g x.p0b, rgbVal x.p1r x.p1g x.p1b,
                       rgbVal x.p2r x.p2g x.p2b, rgbVal x.p3r x.p3g x.p3b]),
     ("rim_edge_cutoff", .fixed 65536 x.rim),
     ("hysteresis", .fixed 65536 x.hyst)]

def stVals (x : OpticsIn) : List ExtVal :=
  [.u64 x.pb, .fixed 65536 x.pl, .u64 x.fi]

def inVals (x : OpticsIn) : List ExtVal :=
  [x.sampleVal, x.paletteVal]

def encodeWords (x : OpticsIn) : List Word :=
  [ x.pb, I64.ofSignedInt x.pl, x.fi,
    I64.ofSignedInt x.nx, I64.ofSignedInt x.ny, I64.ofSignedInt x.nz,
    I64.ofSignedInt x.vx, I64.ofSignedInt x.vy, I64.ofSignedInt x.vz,
    I64.ofSignedInt x.lx, I64.ofSignedInt x.ly, I64.ofSignedInt x.lz,
    I64.ofSignedInt x.lr, I64.ofSignedInt x.lg, I64.ofSignedInt x.lb,
    I64.ofSignedInt x.ar, I64.ofSignedInt x.ag, I64.ofSignedInt x.ab,
    I64.ofSignedInt x.rough, I64.ofSignedInt x.met,
    x.bc,
    I64.ofSignedInt x.t0, I64.ofSignedInt x.t1, I64.ofSignedInt x.t2, I64.ofSignedInt x.t3,
    I64.ofSignedInt x.p0r, I64.ofSignedInt x.p0g, I64.ofSignedInt x.p0b,
    I64.ofSignedInt x.p1r, I64.ofSignedInt x.p1g, I64.ofSignedInt x.p1b,
    I64.ofSignedInt x.p2r, I64.ofSignedInt x.p2g, I64.ofSignedInt x.p2b,
    I64.ofSignedInt x.p3r, I64.ofSignedInt x.p3g, I64.ofSignedInt x.p3b,
    I64.ofSignedInt x.rim, I64.ofSignedInt x.hyst ]

def ndotl (x : OpticsIn) : Int :=
  (x.nx * x.lx).tdiv 65536 + (x.ny * x.ly).tdiv 65536 + (x.nz * x.lz).tdiv 65536

def cosPos (x : OpticsIn) : Int :=
  if x.ndotl < 0 then 0 else x.ndotl

def ndotv (x : OpticsIn) : Int :=
  (x.nx * x.vx).tdiv 65536 + (x.ny * x.vy).tdiv 65536 + (x.nz * x.vz).tdiv 65536

def isSil (x : OpticsIn) : Bool :=
  decide (0 ≤ x.ndotv ∧ x.ndotv ≤ x.rim)

def radR (x : OpticsIn) : Int := (((x.ar * x.lr).tdiv 65536) * x.cosPos).tdiv 65536
def radG (x : OpticsIn) : Int := (((x.ag * x.lg).tdiv 65536) * x.cosPos).tdiv 65536
def radB (x : OpticsIn) : Int := (((x.ab * x.lb).tdiv 65536) * x.cosPos).tdiv 65536

def lum (x : OpticsIn) : Int :=
  (x.radR * 2126 + x.radG * 7152 + x.radB * 722).tdiv 10000

def rawBand (x : OpticsIn) : Nat :=
  (if x.t0 ≤ x.lum then 1 else 0) +
  (if x.t1 ≤ x.lum then 1 else 0) +
  (if x.t2 ≤ x.lum ∧ 2 < x.bc.toNat then 1 else 0) +
  (if x.t3 ≤ x.lum ∧ 3 < x.bc.toNat then 1 else 0)

def clampedBand (x : OpticsIn) : Nat :=
  if x.bc.toNat ≤ x.rawBand then x.bc.toNat - 1 else x.rawBand

def band (x : OpticsIn) : Nat :=
  if Int.ofNat (x.lum - x.pl).natAbs < x.hyst then x.pb.toNat else x.clampedBand

def palR (x : OpticsIn) : Nat → Int
  | 0 => x.p0r | 1 => x.p1r | 2 => x.p2r | _ => x.p3r

def palG (x : OpticsIn) : Nat → Int
  | 0 => x.p0g | 1 => x.p1g | 2 => x.p2g | _ => x.p3g

def palB (x : OpticsIn) : Nat → Int
  | 0 => x.p0b | 1 => x.p1b | 2 => x.p2b | _ => x.p3b

def pixR (x : OpticsIn) : Int := if x.isSil then 0 else x.palR x.band
def pixG (x : OpticsIn) : Int := if x.isSil then 0 else x.palG x.band
def pixB (x : OpticsIn) : Int := if x.isSil then 0 else x.palB x.band

def postStVals (x : OpticsIn) : List ExtVal :=
  [.u64 (BitVec.ofNat 64 x.band), .fixed 65536 x.lum, .u64 (x.fi + 1#64)]

def outVals (x : OpticsIn) : List ExtVal :=
  [rgbVal x.radR x.radG x.radB, rgbVal x.pixR x.pixG x.pixB,
   .u64 (BitVec.ofNat 64 x.band), .rat x.lum 65536]

structure Valid (x : OpticsIn) : Prop where
  hpb4   : x.pb.toNat < 4
  hpbBc  : x.pb.toNat < x.bc.toNat
  hpl    : 0 ≤ x.pl ∧ x.pl ≤ 1048576
  hnx    : -65536 ≤ x.nx ∧ x.nx ≤ 65536
  hny    : -65536 ≤ x.ny ∧ x.ny ≤ 65536
  hnz    : -65536 ≤ x.nz ∧ x.nz ≤ 65536
  hvx    : -65536 ≤ x.vx ∧ x.vx ≤ 65536
  hvy    : -65536 ≤ x.vy ∧ x.vy ≤ 65536
  hvz    : -65536 ≤ x.vz ∧ x.vz ≤ 65536
  hlx    : -65536 ≤ x.lx ∧ x.lx ≤ 65536
  hly    : -65536 ≤ x.ly ∧ x.ly ≤ 65536
  hlz    : -65536 ≤ x.lz ∧ x.lz ≤ 65536
  hlr    : 0 ≤ x.lr ∧ x.lr ≤ 65536
  hlg    : 0 ≤ x.lg ∧ x.lg ≤ 65536
  hlb    : 0 ≤ x.lb ∧ x.lb ≤ 65536
  har    : 0 ≤ x.ar ∧ x.ar ≤ 65536
  hag    : 0 ≤ x.ag ∧ x.ag ≤ 65536
  hab    : 0 ≤ x.ab ∧ x.ab ≤ 65536
  hrough : 1024 ≤ x.rough ∧ x.rough ≤ 65536
  hmet   : 0 ≤ x.met ∧ x.met ≤ 65536
  hbc    : 2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4
  ht0    : I64.inSignedRange x.t0
  ht1    : I64.inSignedRange x.t1
  ht2    : I64.inSignedRange x.t2
  ht3    : I64.inSignedRange x.t3
  hp0r   : 0 ≤ x.p0r ∧ x.p0r ≤ 65536
  hp0g   : 0 ≤ x.p0g ∧ x.p0g ≤ 65536
  hp0b   : 0 ≤ x.p0b ∧ x.p0b ≤ 65536
  hp1r   : 0 ≤ x.p1r ∧ x.p1r ≤ 65536
  hp1g   : 0 ≤ x.p1g ∧ x.p1g ≤ 65536
  hp1b   : 0 ≤ x.p1b ∧ x.p1b ≤ 65536
  hp2r   : 0 ≤ x.p2r ∧ x.p2r ≤ 65536
  hp2g   : 0 ≤ x.p2g ∧ x.p2g ≤ 65536
  hp2b   : 0 ≤ x.p2b ∧ x.p2b ≤ 65536
  hp3r   : 0 ≤ x.p3r ∧ x.p3r ≤ 65536
  hp3g   : 0 ≤ x.p3g ∧ x.p3g ≤ 65536
  hp3b   : 0 ≤ x.p3b ∧ x.p3b ≤ 65536
  hrim   : 0 < x.rim ∧ x.rim < 32768
  hhyst  : 0 ≤ x.hyst ∧ x.hyst ≤ 4096

theorem encodeWords_length (x : OpticsIn) : x.encodeWords.length = 39 := rfl

end OpticsIn

private theorem encode_optics_eq (x : OpticsIn) :
    encodeExtState opticsStreamSpec.structs [] opticsStreamSpec.states x.stVals ++
    encodeExtChunk opticsStreamSpec x.inVals = x.encodeWords := rfl

private theorem tdiv_abs_le (a b : Int) (hb : 0 < b) (k : Int) (hk : 0 ≤ k)
    (hlo : -(k * b) ≤ a) (hhi : a ≤ k * b) : -k ≤ a.tdiv b ∧ a.tdiv b ≤ k := by
  have hna : a.natAbs ≤ (k * b).natAbs := by omega
  have hnb : (a.tdiv b).natAbs ≤ k.natAbs := by
    rw [Int.natAbs_tdiv]
    have hmul : (k * b).natAbs = k.natAbs * b.natAbs := Int.natAbs_mul k b
    rw [hmul] at hna
    have hbpos : 0 < b.natAbs := by omega
    calc a.natAbs / b.natAbs ≤ (k.natAbs * b.natAbs) / b.natAbs := Nat.div_le_div_right hna
      _ = k.natAbs := Nat.mul_div_cancel k.natAbs hbpos
  omega

private theorem tdiv_nonneg_le (a b k : Int) (hb : 0 < b) (hk0 : 0 ≤ k) (ha0 : 0 ≤ a) (hhi : a ≤ k * b) :
    0 ≤ a.tdiv b ∧ a.tdiv b ≤ k := by
  have h0 : 0 ≤ a.tdiv b := Int.tdiv_nonneg ha0 (by omega)
  have hna : a.natAbs ≤ k.natAbs * b.natAbs := by
    have hmul : (k * b).natAbs = k.natAbs * b.natAbs := Int.natAbs_mul k b
    omega
  have hbpos : 0 < b.natAbs := by omega
  have hle : (a.tdiv b).natAbs ≤ k.natAbs := by
    rw [Int.natAbs_tdiv]
    calc a.natAbs / b.natAbs ≤ (k.natAbs * b.natAbs) / b.natAbs := Nat.div_le_div_right hna
      _ = k.natAbs := Nat.mul_div_cancel k.natAbs hbpos
  omega

private theorem mul_bound_65536 (a b : Int) (ha : -65536 ≤ a ∧ a ≤ 65536) (hb : -65536 ≤ b ∧ b ≤ 65536) :
    -(65536 * 65536 : Int) ≤ a * b ∧ a * b ≤ (65536 * 65536 : Int) := by
  have hna : a.natAbs ≤ 65536 := by omega
  have hnb : b.natAbs ≤ 65536 := by omega
  have hm : (a * b).natAbs ≤ 65536 * 65536 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hna hnb
  omega

private theorem mul_nonneg_bound (a b A B : Int) (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B := by
  refine ⟨Int.mul_nonneg ha.1 hb.1, ?_⟩
  have hna : a.natAbs ≤ A.natAbs := by omega
  have hnb : b.natAbs ≤ B.natAbs := by omega
  have hm : (a * b).natAbs ≤ A.natAbs * B.natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hna hnb
  have hAB : (A * B).natAbs = A.natAbs * B.natAbs := Int.natAbs_mul A B
  have hAB0 : 0 ≤ A * B := Int.mul_nonneg (by omega) (by omega)
  have hab0 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  omega

private theorem tdiv_65536_bound (a b : Int) (ha : -65536 ≤ a ∧ a ≤ 65536) (hb : -65536 ≤ b ∧ b ≤ 65536) :
    -65536 ≤ (a * b).tdiv 65536 ∧ (a * b).tdiv 65536 ≤ 65536 := by
  have hm := mul_bound_65536 a b ha hb
  exact tdiv_abs_le (a * b) 65536 (by decide) 65536 (by decide) hm.1 hm.2

private theorem inSignedRange_of_bounds (n : Int) (hlo : -(2 ^ 62 : Int) ≤ n) (hhi : n ≤ 2 ^ 62) :
    I64.inSignedRange n := by
  unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT; omega

private theorem optics_ndotl_bounds (x : OpticsIn) (hv : x.Valid) :
    -196608 ≤ x.ndotl ∧ x.ndotl ≤ 196608 := by
  have h1 := tdiv_65536_bound x.nx x.lx hv.hnx hv.hlx
  have h2 := tdiv_65536_bound x.ny x.ly hv.hny hv.hly
  have h3 := tdiv_65536_bound x.nz x.lz hv.hnz hv.hlz
  unfold OpticsIn.ndotl; omega

private theorem optics_cosPos_bounds (x : OpticsIn) (hv : x.Valid) :
    0 ≤ x.cosPos ∧ x.cosPos ≤ 196608 := by
  have h := optics_ndotl_bounds x hv
  unfold OpticsIn.cosPos; split <;> omega

private theorem optics_ndotv_bounds (x : OpticsIn) (hv : x.Valid) :
    -196608 ≤ x.ndotv ∧ x.ndotv ≤ 196608 := by
  have h1 := tdiv_65536_bound x.nx x.vx hv.hnx hv.hvx
  have h2 := tdiv_65536_bound x.ny x.vy hv.hny hv.hvy
  have h3 := tdiv_65536_bound x.nz x.vz hv.hnz hv.hvz
  unfold OpticsIn.ndotv; omega

private theorem optics_rad_ch_bounds (a l cp : Int)
    (ha : 0 ≤ a ∧ a ≤ 65536) (hl : 0 ≤ l ∧ l ≤ 65536) (hc : 0 ≤ cp ∧ cp ≤ 196608) :
    0 ≤ (a * l).tdiv 65536 ∧ (a * l).tdiv 65536 ≤ 65536 ∧
    0 ≤ (((a * l).tdiv 65536) * cp).tdiv 65536 ∧ (((a * l).tdiv 65536) * cp).tdiv 65536 ≤ 196608 := by
  have hm1 := mul_nonneg_bound a l 65536 65536 ha hl
  have hd1 := tdiv_nonneg_le (a * l) 65536 65536 (by decide) (by decide) hm1.1 (by omega)
  have hm2 := mul_nonneg_bound ((a * l).tdiv 65536) cp 65536 196608 hd1 hc
  have hd2 := tdiv_nonneg_le (((a * l).tdiv 65536) * cp) 65536 196608 (by decide) (by decide) hm2.1 (by omega)
  exact ⟨hd1.1, hd1.2, hd2.1, hd2.2⟩

private theorem optics_rad_bounds (x : OpticsIn) (hv : x.Valid) :
    (0 ≤ x.radR ∧ x.radR ≤ 196608) ∧
    (0 ≤ x.radG ∧ x.radG ≤ 196608) ∧
    (0 ≤ x.radB ∧ x.radB ≤ 196608) := by
  have hc := optics_cosPos_bounds x hv
  have hr := optics_rad_ch_bounds x.ar x.lr x.cosPos hv.har hv.hlr hc
  have hg := optics_rad_ch_bounds x.ag x.lg x.cosPos hv.hag hv.hlg hc
  have hb := optics_rad_ch_bounds x.ab x.lb x.cosPos hv.hab hv.hlb hc
  exact ⟨⟨hr.2.2.1, hr.2.2.2⟩, ⟨hg.2.2.1, hg.2.2.2⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩

private theorem optics_lum_bounds (x : OpticsIn) (hv : x.Valid) :
    0 ≤ x.lum ∧ x.lum ≤ 196608 := by
  obtain ⟨hr, hg, hb⟩ := optics_rad_bounds x hv
  unfold OpticsIn.lum
  exact tdiv_nonneg_le (x.radR * 2126 + x.radG * 7152 + x.radB * 722) 10000 196608
    (by decide) (by decide) (by omega) (by omega)

private theorem optics_rawBand_le_bc (x : OpticsIn) (hv : x.Valid) :
    x.rawBand ≤ x.bc.toNat := by
  unfold OpticsIn.rawBand
  have hbc := hv.hbc
  by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;>
    by_cases h2 : x.t2 ≤ x.lum ∧ 2 < x.bc.toNat <;> by_cases h3 : x.t3 ≤ x.lum ∧ 3 < x.bc.toNat <;>
    simp [h0, h1, h2, h3] <;> omega

private theorem optics_clampedBand_lt (x : OpticsIn) (hv : x.Valid) :
    x.clampedBand < x.bc.toNat := by
  have hr := optics_rawBand_le_bc x hv
  have hbc := hv.hbc
  unfold OpticsIn.clampedBand
  by_cases h : x.bc.toNat ≤ x.rawBand <;> simp only [h, ↓reduceIte] <;> omega

private theorem optics_band_lt (x : OpticsIn) (hv : x.Valid) :
    x.band < x.bc.toNat ∧ x.band < 4 := by
  have hc := optics_clampedBand_lt x hv
  have hbc := hv.hbc
  have hpb := hv.hpbBc
  unfold OpticsIn.band
  by_cases h : Int.ofNat (x.lum - x.pl).natAbs < x.hyst <;> simp only [h, ↓reduceIte] <;> omega

private theorem optics_pal_bounds (x : OpticsIn) (hv : x.Valid) (b : Nat) :
    (0 ≤ x.palR b ∧ x.palR b ≤ 65536) ∧
    (0 ≤ x.palG b ∧ x.palG b ≤ 65536) ∧
    (0 ≤ x.palB b ∧ x.palB b ≤ 65536) := by
  rcases b with _ | _ | _ | b
  · exact ⟨hv.hp0r, hv.hp0g, hv.hp0b⟩
  · exact ⟨hv.hp1r, hv.hp1g, hv.hp1b⟩
  · exact ⟨hv.hp2r, hv.hp2g, hv.hp2b⟩
  · exact ⟨hv.hp3r, hv.hp3g, hv.hp3b⟩

private theorem optics_pix_bounds (x : OpticsIn) (hv : x.Valid) :
    (0 ≤ x.pixR ∧ x.pixR ≤ 65536) ∧
    (0 ≤ x.pixG ∧ x.pixG ≤ 65536) ∧
    (0 ≤ x.pixB ∧ x.pixB ≤ 65536) := by
  have hp := optics_pal_bounds x hv x.band
  unfold OpticsIn.pixR OpticsIn.pixG OpticsIn.pixB
  cases x.isSil
  · simpa using hp
  · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-! ## 2. RV64IM Signed Arithmetic, Bitwise Mask, Memory, & Step Combinators -/

private theorem if_t {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private theorem step_DIV (s : MachineState) (rd rs1 rs2 : Reg)
    (h : s.code s.pc = some (encode (.DIV rd rs1 rs2))) :
    step s = some (((s.setReg rd (rvDiv64 (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4#64)).addCost {{ mulDiv := 1 }}) := by
  rw [step_encode s (.DIV rd rs1 rs2) h trivial]; rfl

private theorem ofInt_add (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hab : I64.inSignedRange (a + b)) :
    I64.ofSignedInt a + I64.ofSignedInt b = I64.ofSignedInt (a + b) := by
  have h1 := I64.sadd_exact (I64.ofSignedInt a) (I64.ofSignedInt b)
    (by rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb]; exact hab)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h1
  have h2 := congrArg I64.ofSignedInt h1
  simpa [I64.sadd, I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_sub (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hab : I64.inSignedRange (a - b)) :
    I64.ofSignedInt a - I64.ofSignedInt b = I64.ofSignedInt (a - b) := by
  have h1 := I64.ssub_exact (I64.ofSignedInt a) (I64.ofSignedInt b)
    (by rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb]; exact hab)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h1
  have h2 := congrArg I64.ofSignedInt h1
  simpa [I64.ssub, I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_mul (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hab : I64.inSignedRange (a * b)) :
    I64.ofSignedInt a * I64.ofSignedInt b = I64.ofSignedInt (a * b) := by
  have h1 := I64.smul_exact (I64.ofSignedInt a) (I64.ofSignedInt b)
    (by rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb]; exact hab)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h1
  have h2 := congrArg I64.ofSignedInt h1
  simpa [I64.smul, I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_div_pos (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b)
    (hbPos : 0 < b) :
    rvDiv64 (I64.ofSignedInt a) (I64.ofSignedInt b) = I64.ofSignedInt (Int.tdiv a b) := by
  have hbNe0 : I64.ofSignedInt b ≠ 0#64 := by
    intro h
    have ht := congrArg I64.toSignedInt h
    rw [I64.toSignedInt_ofSignedInt b hb] at ht
    have h0 : I64.toSignedInt 0#64 = 0 := rfl
    rw [h0] at ht; omega
  have hbNeM1 : I64.ofSignedInt b ≠ 0xffffffffffffffff#64 := by
    intro h
    have ht := congrArg I64.toSignedInt h
    rw [I64.toSignedInt_ofSignedInt b hb] at ht
    have hm1 : I64.toSignedInt 0xffffffffffffffff#64 = -1 := by decide
    rw [hm1] at ht; omega
  have h4 := (I64.sdiv_rv64_exact (I64.ofSignedInt a) (I64.ofSignedInt b)).2.2.2 hbNe0 (fun h => hbNeM1 h.2)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h4
  have h2 := congrArg I64.ofSignedInt h4
  rw [← I64.sdiv_eq_rvDiv64_of_ne_zero (I64.ofSignedInt a) (I64.ofSignedInt b) hbNe0]
  simpa [I64.ofSignedInt_toSignedInt] using h2

private theorem ofInt_slt (a b : Int) (ha : I64.inSignedRange a) (hb : I64.inSignedRange b) :
    BitVec.slt (I64.ofSignedInt a) (I64.ofSignedInt b) = decide (a < b) := by
  have h := I64.slt_iff (I64.ofSignedInt a) (I64.ofSignedInt b)
  rw [I64.toSignedInt_ofSignedInt a ha, I64.toSignedInt_ofSignedInt b hb] at h
  unfold I64.slt at h
  cases hs : BitVec.slt (I64.ofSignedInt a) (I64.ofSignedInt b)
  · rw [hs] at h; symm; exact decide_eq_false (fun hlt => by have := h.mpr hlt; cases this)
  · rw [hs] at h; symm; exact decide_eq_true (h.mp rfl)

private theorem ofInt_zero : I64.ofSignedInt 0 = 0#64 := rfl

private theorem clamp_nonneg_mask (a : Int) (_ha : I64.inSignedRange a) :
    I64.ofSignedInt a &&& ((if decide (a < 0) then 1#64 else 0#64) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1))) =
      I64.ofSignedInt (if a < 0 then 0 else a) := by
  by_cases h : a < 0
  · simp only [h, decide_true, ↓reduceIte]
    have h0 : (1#64 : Word) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = 0#64 := by decide
    rw [h0, BitVec.and_zero]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hm : (0#64 : Word) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]

private theorem abs_mask (a : Int) (ha : I64.inSignedRange a) (hna : I64.inSignedRange (-a)) :
    let m : Word := 0#64 - (if decide (a < 0) then 1#64 else 0#64)
    (I64.ofSignedInt a ^^^ m) - m = I64.ofSignedInt (Int.ofNat a.natAbs) := by
  dsimp only
  by_cases h : a < 0
  · simp only [h, decide_true, ↓reduceIte]
    have hm1 : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := by decide
    have hneg : ∀ w : Word, (w ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = 0#64 - w := by
      intro w
      have hnot : w ^^^ BitVec.allOnes 64 = ~~~w := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [BitVec.getElem_xor, BitVec.getElem_allOnes, BitVec.getElem_not, Bool.xor_true]
      rw [hnot]
      have hsub : ~~~w - BitVec.allOnes 64 = ~~~w + 1#64 := by
        have : -(BitVec.allOnes 64) = (1#64 : Word) := by decide
        rw [BitVec.sub_eq_add_neg, this]
      have hnegw : 0#64 - w = -w := by simp
      have htwos : ~~~w + 1#64 = -w := (BitVec.neg_eq_not_add w).symm
      rw [hsub, hnegw, htwos]
    rw [hm1, hneg, ← ofInt_zero, ofInt_sub 0 a (inSignedRange_of_bounds 0 (by decide) (by decide)) ha (by rw [Int.zero_sub]; exact hna)]
    congr 1
    cases a with
    | ofNat n => exact absurd h (Int.not_lt.mpr (Int.natCast_nonneg n))
    | negSucc n => simp [Int.natAbs]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    rw [h0, BitVec.xor_zero, BitVec.sub_zero]
    congr 1
    cases a with
    | ofNat n => rfl
    | negSucc n => exact absurd (Int.negSucc_lt_zero n) h

private theorem select_mask (x y : Word) (c : Bool) :
    y ^^^ ((x ^^^ y) &&& (0#64 - (if c then 1#64 else 0#64))) = if c then x else y := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    rw [h0, BitVec.and_zero, BitVec.xor_zero]
  · simp only [↓reduceIte]
    have hm : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [BitVec.getLsbD_xor]
    cases y.getLsbD i <;> cases x.getLsbD i <;> rfl

private theorem and_not_sil_mask (x : Word) (c : Bool) :
    x &&& (0#64 - (if c then 1#64 else 0#64)) = if c then x else 0#64 := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : (0#64 : Word) - 0#64 = 0#64 := rfl
    rw [h0, BitVec.and_zero]
  · simp only [↓reduceIte]
    have hm : (0#64 : Word) - 1#64 = BitVec.allOnes 64 := by decide
    rw [hm, BitVec.and_allOnes]

private theorem xori_one_bool (c : Bool) :
    (if c then 1#64 else 0#64) ^^^ BitVec.signExtend 64 1#12 = if !c then 1#64 else 0#64 := by
  cases c <;> decide

private theorem or_bool_word (a b : Bool) :
    (if a then 1#64 else 0#64) ||| (if b then 1#64 else 0#64) = if (a || b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem and_bool_word (a b : Bool) :
    (if a then 1#64 else 0#64) &&& (if b then 1#64 else 0#64) = if (a && b) then 1#64 else 0#64 := by
  cases a <;> cases b <;> decide

private theorem in_valid_dword (idx : Nat) (h : idx < 39) :
    isValidAlignedAddr (IN_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have hi : IN_BASE.toNat = 0x40000000 := rfl
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hi, hr, he]
  exact ⟨by omega, by omega, by omega⟩

private theorem out_valid_dword (idx : Nat) (h : idx < 12) :
    isValidAlignedAddr (OUT_BASE + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  rw [isValidAlignedAddr_eq_true]
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  have hr : RAM_BASE.toNat = 0x40000000 := rfl
  have he : RAM_END.toNat = 0x40010000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho, hr, he]
  exact ⟨by omega, by omega, by omega⟩

private theorem readDword_writeDword_disj (m : Word → BitVec 8) (a b v : Word)
    (hdisj : a.toNat + 8 ≤ 2 ^ 64 ∧ b.toNat + 8 ≤ 2 ^ 64 ∧ (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)) :
    readDword (writeDword m a v) b = readDword m b :=
  readDword_writeDword_disjoint m a b v hdisj.1 hdisj.2.1 hdisj.2.2

private theorem out_in_disj (oi ii : Nat) (ho : oi < 12) (hi : ii < 39) :
    (OUT_BASE + BitVec.ofNat 64 (8 * oi)).toNat + 8 ≤ 2 ^ 64 ∧
    (IN_BASE + BitVec.ofNat 64 (8 * ii)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * oi)).toNat + 8 ≤ (IN_BASE + BitVec.ofNat 64 (8 * ii)).toNat ∨
     (IN_BASE + BitVec.ofNat 64 (8 * ii)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * oi)).toNat) := by
  have hoB : OUT_BASE.toNat = 0x40004000 := rfl
  have hiB : IN_BASE.toNat = 0x40000000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hoB, hiB]
  exact ⟨by omega, by omega, Or.inr (by omega)⟩

private theorem out_out_disj (o1 o2 : Nat) (h1 : o1 < 12) (h2 : o2 < 12) (hne : o1 ≠ o2) :
    (OUT_BASE + BitVec.ofNat 64 (8 * o1)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * o2)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * o1)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * o2)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * o2)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * o1)).toNat) := by
  have hoB : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hoB]
  refine ⟨by omega, by omega, ?_⟩
  by_cases hlt : o1 < o2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem readDword_initMemWords_in (ws : List Word) (hlen : ws.length = 39) (k : Nat) (hk : k < 39) :
    readDword (initMemWords IN_BASE ws) (IN_BASE + BitVec.ofNat 64 (8 * k)) = ws[k]'(by omega) :=
  readDword_initMemWords IN_BASE ws k (by omega) (by omega)

private theorem pc_inc (idx : Nat) (_h : idx < 200) :
    CODE_BASE + BitVec.ofNat 64 (4 * idx) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (idx + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem fetch_at (s : MachineState) (idx : Nat) (i : Instr)
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (hpc : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * idx))
    (hword : candidateWords[idx]? = some (encode i)) (hlt : idx < 130) :
    s.code s.pc = some (encode i) := by
  rw [hcode, hpc, loadWords_at CODE_BASE candidateWords idx (by omega), hword]

private def StepRegC (s : MachineState) (rd : Reg) (val nextPC : Word) (dc : CostVec) : Prop :=
  ∃ s', step s = some s' ∧ s'.pc = nextPC ∧ s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = s.mem ∧ s'.cost = s.cost + dc ∧
        (∀ r, s'.getReg r = if r = rd then val else s.getReg r)

private def StepMemC (s : MachineState) (newMem : Word → BitVec 8) (nextPC : Word) (dc : CostVec) : Prop :=
  ∃ s', step s = some s' ∧ s'.pc = nextPC ∧ s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = newMem ∧ s'.cost = s.cost + dc ∧ (∀ r, s'.getReg r = s.getReg r)

private def StepPCC (s : MachineState) (nextPC : Word) (dc : CostVec) : Prop :=
  ∃ s', step s = some s' ∧ s'.pc = nextPC ∧ s'.code = loadWords CODE_BASE candidateWords ∧
        s'.mem = s.mem ∧ s'.cost = s.cost + dc ∧ (∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{val nextPC : Word}} {{dc : CostVec}}
    (hcode : s.code = loadWords CODE_BASE candidateWords) (hrd : rd ≠ .x0)
    (h : step s = some (((s.setReg rd val).setPC nextPC).addCost dc)) :
    StepRegC s rd val nextPC dc :=
  ⟨_, h, rfl, by simp [hcode], by simp, by simp, fun r => by by_cases h' : r = rd <;> simp [h', hrd]⟩

private theorem mk_step_mem {{s : MachineState}} {{newMem : Word → BitVec 8}} {{nextPC : Word}} {{dc : CostVec}}
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (h : step s = some (((s.setMem newMem).setPC nextPC).addCost dc)) :
    StepMemC s newMem nextPC dc :=
  ⟨_, h, rfl, hcode, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_pc {{s : MachineState}} {{nextPC : Word}} {{dc : CostVec}}
    (hcode : s.code = loadWords CODE_BASE candidateWords)
    (h : step s = some ((s.setPC nextPC).addCost dc)) :
    StepPCC s nextPC dc :=
  ⟨_, h, rfl, hcode, rfl, rfl, fun _ => rfl⟩

private theorem stepN_cons {{s s1 s2 : MachineState}} {{k : Nat}}
    (h1 : step s = some s1) (h2 : stepN k s1 = some s2) :
    stepN (k + 1) s = some s2 := by
  unfold stepN; rw [h1]; exact h2

private theorem stepN_add {{s s1 s2 : MachineState}} {{k1 k2 : Nat}}
    (h1 : stepN k1 s = some s1) (h2 : stepN k2 s1 = some s2) :
    stepN (k1 + k2) s = some s2 := by
  induction k1 generalizing s with
  | zero =>
    simp only [stepN_zero, Option.some.injEq] at h1; subst h1
    simpa [Nat.zero_add] using h2
  | succ m ih =>
    unfold stepN at h1
    cases hs : step s with
    | none => rw [hs] at h1; cases h1
    | some s' =>
      rw [hs] at h1; dsimp only at h1
      have hsucc : (m + 1) + k2 = (m + k2) + 1 := by omega
      rw [hsucc]
      exact stepN_cons hs (ih h1)

/-! ## 3. Modular Straight-Line RV64IM Execution Proof (7 Phases, 129 Steps) -/

private theorem phase1_ndotl (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0))
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 20 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := 8, mem := 6, branch := 0, mulDiv := 6 }} ∧
      s'.getReg .x31 = I64.ofSignedInt 65536 ∧
      s'.getReg .x30 = I64.ofSignedInt 10000 ∧
      s'.getReg .x5 = I64.ofSignedInt x.nx ∧
      s'.getReg .x6 = I64.ofSignedInt x.ny ∧
      s'.getReg .x7 = I64.ofSignedInt x.nz ∧
      s'.getReg .x12 = I64.ofSignedInt x.cosPos ∧
      s'.getReg .x1 = s0.getReg .x1 ∧
      s'.getReg .x10 = IN_BASE ∧
      s'.getReg .x16 = s0.getReg .x16 := by
  have hr65 : I64.inSignedRange 65536 := inSignedRange_of_bounds 65536 (by decide) (by decide)
  have hnxr : I64.inSignedRange x.nx := inSignedRange_of_bounds x.nx (by have := hv.hnx; omega) (by have := hv.hnx; omega)
  have hnyr : I64.inSignedRange x.ny := inSignedRange_of_bounds x.ny (by have := hv.hny; omega) (by have := hv.hny; omega)
  have hnzr : I64.inSignedRange x.nz := inSignedRange_of_bounds x.nz (by have := hv.hnz; omega) (by have := hv.hnz; omega)
  have hlxr : I64.inSignedRange x.lx := inSignedRange_of_bounds x.lx (by have := hv.hlx; omega) (by have := hv.hlx; omega)
  have hlyr : I64.inSignedRange x.ly := inSignedRange_of_bounds x.ly (by have := hv.hly; omega) (by have := hv.hly; omega)
  have hlzr : I64.inSignedRange x.lz := inSignedRange_of_bounds x.lz (by have := hv.hlz; omega) (by have := hv.hlz; omega)
  have hmx := mul_bound_65536 x.nx x.lx hv.hnx hv.hlx
  have hmy := mul_bound_65536 x.ny x.ly hv.hny hv.hly
  have hmz := mul_bound_65536 x.nz x.lz hv.hnz hv.hlz
  have hmxr : I64.inSignedRange (x.nx * x.lx) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmyr : I64.inSignedRange (x.ny * x.ly) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmzr : I64.inSignedRange (x.nz * x.lz) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htx := tdiv_65536_bound x.nx x.lx hv.hnx hv.hlx
  have hty := tdiv_65536_bound x.ny x.ly hv.hny hv.hly
  have htz := tdiv_65536_bound x.nz x.lz hv.hnz hv.hlz
  have htxr : I64.inSignedRange ((x.nx * x.lx).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htyr : I64.inSignedRange ((x.ny * x.ly).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htzr : I64.inSignedRange ((x.nz * x.lz).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hsum12r : I64.inSignedRange ((x.nx * x.lx).tdiv 65536 + (x.ny * x.ly).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hndb := optics_ndotl_bounds x hv
  have hndr : I64.inSignedRange x.ndotl := inSignedRange_of_bounds _ (by omega) (by omega)
  -- 0: LUI x31, 16
  have h0 : StepRegC s0 .x31 (I64.ofSignedInt 65536) (CODE_BASE + BitVec.ofNat 64 (4 * 1)) {{ alu := 1 }} := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LUI s0 .x31 16#20 (fetch_at s0 0 (.LUI .x31 16#20) hcode0 hpc0 rfl (by decide))
    have hu : immU64 16#20 = I64.ofSignedInt 65536 := by decide
    rw [hu, hpc0, pc_inc 0 (by decide)] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 1: ADDI x30, x0, 625
  have h1 : StepRegC s1 .x30 (BitVec.signExtend 64 625#12) (CODE_BASE + BitVec.ofNat 64 (4 * 2)) {{ alu := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_ADDI s1 .x30 .x0 625#12 (fetch_at s1 1 (.ADDI .x30 .x0 625#12) hcode1 hpc1 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc1, pc_inc 1 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 2: SLLI x30, x30, 4
  have h2 : StepRegC s2 .x30 (I64.ofSignedInt 10000) (CODE_BASE + BitVec.ofNat 64 (4 * 3)) {{ alu := 1 }} := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_SLLI s2 .x30 .x30 4#6 (fetch_at s2 2 (.SLLI .x30 .x30 4#6) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_t rfl, hpc2, pc_inc 2 (by decide)] at hs
    have hv10 : BitVec.signExtend 64 625#12 <<< (4#6 : BitVec 6).toNat = I64.ofSignedInt 10000 := by decide
    rw [hv10] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  have hx10_3 : s3.getReg .x10 = IN_BASE := by rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hmem3_eq : s3.mem = s0.mem := hmem3.trans (hmem2.trans hmem1)
  -- 3..8: LD nx, ny, nz, lx, ly, lz
  have h3 : StepRegC s3 .x5 (I64.ofSignedInt x.nx) (CODE_BASE + BitVec.ofNat 64 (4 * 4)) {{ mem := 1 }} := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_LD s3 .x5 .x10 24#12 (fetch_at s3 3 (.LD .x5 .x10 24#12) hcode3 hpc3 rfl (by decide))
      (by rw [hx10_3]; exact in_valid_dword 3 (by decide))
    have ha : BitVec.signExtend 64 24#12 = BitVec.ofNat 64 (8 * 3) := rfl
    rw [hx10_3, ha, hmem3_eq, hmemIn 3 (by decide), hpc3, pc_inc 3 (by decide)] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h4 : StepRegC s4 .x6 (I64.ofSignedInt x.ny) (CODE_BASE + BitVec.ofNat 64 (4 * 5)) {{ mem := 1 }} := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_LD s4 .x6 .x10 32#12 (fetch_at s4 4 (.LD .x6 .x10 32#12) hcode4 hpc4 rfl (by decide))
      (by rw [hreg4, if_f (by decide), hx10_3]; exact in_valid_dword 4 (by decide))
    have ha : BitVec.signExtend 64 32#12 = BitVec.ofNat 64 (8 * 4) := rfl
    rw [hreg4, if_f (by decide), hx10_3, ha, hmem4, hmem3_eq, hmemIn 4 (by decide), hpc4, pc_inc 4 (by decide)] at hs; exact hs
  rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h5 : StepRegC s5 .x7 (I64.ofSignedInt x.nz) (CODE_BASE + BitVec.ofNat 64 (4 * 6)) {{ mem := 1 }} := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_LD s5 .x7 .x10 40#12 (fetch_at s5 5 (.LD .x7 .x10 40#12) hcode5 hpc5 rfl (by decide))
      (by rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hx10_3]; exact in_valid_dword 5 (by decide))
    have ha : BitVec.signExtend 64 40#12 = BitVec.ofNat 64 (8 * 5) := rfl
    rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hx10_3, ha, hmem5, hmem4, hmem3_eq, hmemIn 5 (by decide), hpc5, pc_inc 5 (by decide)] at hs; exact hs
  rcases h5 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have hx10_6 : s6.getReg .x10 = IN_BASE := by rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hx10_3]
  have hmem6_eq : s6.mem = s0.mem := hmem6.trans (hmem5.trans (hmem4.trans hmem3_eq))
  have h6 : StepRegC s6 .x28 (I64.ofSignedInt x.lx) (CODE_BASE + BitVec.ofNat 64 (4 * 7)) {{ mem := 1 }} := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_LD s6 .x28 .x10 72#12 (fetch_at s6 6 (.LD .x28 .x10 72#12) hcode6 hpc6 rfl (by decide))
      (by rw [hx10_6]; exact in_valid_dword 9 (by decide))
    have ha : BitVec.signExtend 64 72#12 = BitVec.ofNat 64 (8 * 9) := rfl
    rw [hx10_6, ha, hmem6_eq, hmemIn 9 (by decide), hpc6, pc_inc 6 (by decide)] at hs; exact hs
  rcases h6 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h7 : StepRegC s7 .x29 (I64.ofSignedInt x.ly) (CODE_BASE + BitVec.ofNat 64 (4 * 8)) {{ mem := 1 }} := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_LD s7 .x29 .x10 80#12 (fetch_at s7 7 (.LD .x29 .x10 80#12) hcode7 hpc7 rfl (by decide))
      (by rw [hreg7, if_f (by decide), hx10_6]; exact in_valid_dword 10 (by decide))
    have ha : BitVec.signExtend 64 80#12 = BitVec.ofNat 64 (8 * 10) := rfl
    rw [hreg7, if_f (by decide), hx10_6, ha, hmem7, hmem6_eq, hmemIn 10 (by decide), hpc7, pc_inc 7 (by decide)] at hs; exact hs
  rcases h7 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h8 : StepRegC s8 .x11 (I64.ofSignedInt x.lz) (CODE_BASE + BitVec.ofNat 64 (4 * 9)) {{ mem := 1 }} := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_LD s8 .x11 .x10 88#12 (fetch_at s8 8 (.LD .x11 .x10 88#12) hcode8 hpc8 rfl (by decide))
      (by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hx10_6]; exact in_valid_dword 11 (by decide))
    have ha : BitVec.signExtend 64 88#12 = BitVec.ofNat 64 (8 * 11) := rfl
    rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hx10_6, ha, hmem8, hmem7, hmem6_eq, hmemIn 11 (by decide), hpc8, pc_inc 8 (by decide)] at hs; exact hs
  rcases h8 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have hx5_9 : s9.getReg .x5 = I64.ofSignedInt x.nx := by rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl]
  have hx6_9 : s9.getReg .x6 = I64.ofSignedInt x.ny := by rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl]
  have hx7_9 : s9.getReg .x7 = I64.ofSignedInt x.nz := by rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl]
  have hx31_9 : s9.getReg .x31 = I64.ofSignedInt 65536 := by
    rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide),
        hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl]
  -- 9..14: MUL/DIV x28, x29, x11
  have h9 : StepRegC s9 .x28 (I64.ofSignedInt (x.nx * x.lx)) (CODE_BASE + BitVec.ofNat 64 (4 * 10)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_MUL s9 .x28 .x5 .x28 (fetch_at s9 9 (.MUL .x28 .x5 .x28) hcode9 hpc9 rfl (by decide))
    rw [hx5_9, hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl, ofInt_mul _ _ hnxr hlxr hmxr, hpc9, pc_inc 9 (by decide)] at hs; exact hs
  rcases h9 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h10 : StepRegC s10 .x28 (I64.ofSignedInt ((x.nx * x.lx).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 11)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_DIV s10 .x28 .x28 .x31 (fetch_at s10 10 (.DIV .x28 .x28 .x31) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, hreg10, if_f (by decide), hx31_9, ofInt_div_pos _ _ hmxr hr65 (by decide), hpc10, pc_inc 10 (by decide)] at hs; exact hs
  rcases h10 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h11 : StepRegC s11 .x29 (I64.ofSignedInt (x.ny * x.ly)) (CODE_BASE + BitVec.ofNat 64 (4 * 12)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_MUL s11 .x29 .x6 .x29 (fetch_at s11 11 (.MUL .x29 .x6 .x29) hcode11 hpc11 rfl (by decide))
    rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hx6_9,
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl,
        ofInt_mul _ _ hnyr hlyr hmyr, hpc11, pc_inc 11 (by decide)] at hs; exact hs
  rcases h11 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h12 : StepRegC s12 .x29 (I64.ofSignedInt ((x.ny * x.ly).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 13)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode12 (by decide)
    have hs := step_DIV s12 .x29 .x29 .x31 (fetch_at s12 12 (.DIV .x29 .x29 .x31) hcode12 hpc12 rfl (by decide))
    rw [hreg12, if_t rfl, hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx31_9,
        ofInt_div_pos _ _ hmyr hr65 (by decide), hpc12, pc_inc 12 (by decide)] at hs; exact hs
  rcases h12 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h13 : StepRegC s13 .x11 (I64.ofSignedInt (x.nz * x.lz)) (CODE_BASE + BitVec.ofNat 64 (4 * 14)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode13 (by decide)
    have hs := step_MUL s13 .x11 .x7 .x11 (fetch_at s13 13 (.MUL .x11 .x7 .x11) hcode13 hpc13 rfl (by decide))
    rw [hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx7_9,
        hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_t rfl,
        ofInt_mul _ _ hnzr hlzr hmzr, hpc13, pc_inc 13 (by decide)] at hs; exact hs
  rcases h13 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h14 : StepRegC s14 .x11 (I64.ofSignedInt ((x.nz * x.lz).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 15)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_DIV s14 .x11 .x11 .x31 (fetch_at s14 14 (.DIV .x11 .x11 .x31) hcode14 hpc14 rfl (by decide))
    rw [hreg14, if_t rfl, hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hx31_9,
        ofInt_div_pos _ _ hmzr hr65 (by decide), hpc14, pc_inc 14 (by decide)] at hs; exact hs
  rcases h14 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  -- 15..16: ADD x12
  have h15 : StepRegC s15 .x12 (I64.ofSignedInt ((x.nx * x.lx).tdiv 65536 + (x.ny * x.ly).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 16)) {{ alu := 1 }} := by
    apply mk_step_reg hcode15 (by decide)
    have hs := step_ADD s15 .x12 .x28 .x29 (fetch_at s15 15 (.ADD .x12 .x28 .x29) hcode15 hpc15 rfl (by decide))
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_t rfl,
        hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_t rfl,
        ofInt_add _ _ htxr htyr hsum12r, hpc15, pc_inc 15 (by decide)] at hs; exact hs
  rcases h15 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  have h16 : StepRegC s16 .x12 (I64.ofSignedInt x.ndotl) (CODE_BASE + BitVec.ofNat 64 (4 * 17)) {{ alu := 1 }} := by
    apply mk_step_reg hcode16 (by decide)
    have hs := step_ADD s16 .x12 .x12 .x11 (fetch_at s16 16 (.ADD .x12 .x12 .x11) hcode16 hpc16 rfl (by decide))
    rw [hreg16, if_t rfl, hreg16, if_f (by decide), hreg15, if_t rfl,
        ofInt_add _ _ hsum12r htzr hndr, hpc16, pc_inc 16 (by decide)] at hs; exact hs
  rcases h16 with ⟨s17, hs17, hpc17, hcode17, hmem17, hcost17, hreg17⟩
  -- 17..19: clamp ndotl to cosPos
  have h17 : StepRegC s17 .x28 (if decide (x.ndotl < 0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 18)) {{ alu := 1 }} := by
    apply mk_step_reg hcode17 (by decide)
    have hs := step_SLT s17 .x28 .x12 .x0 (fetch_at s17 17 (.SLT .x28 .x12 .x0) hcode17 hpc17 rfl (by decide))
    rw [hreg17, if_t rfl, MachineState.getReg_x0, ← ofInt_zero,
        ofInt_slt x.ndotl 0 hndr (inSignedRange_of_bounds 0 (by decide) (by decide)), hpc17, pc_inc 17 (by decide)] at hs; exact hs
  rcases h17 with ⟨s18, hs18, hpc18, hcode18, hmem18, hcost18, hreg18⟩
  have h18 : StepRegC s18 .x28 ((if decide (x.ndotl < 0) then 1#64 else 0#64) + BitVec.signExtend 64 (BitVec.ofInt 12 (-1))) (CODE_BASE + BitVec.ofNat 64 (4 * 19)) {{ alu := 1 }} := by
    apply mk_step_reg hcode18 (by decide)
    have hs := step_ADDI s18 .x28 .x28 (BitVec.ofInt 12 (-1)) (fetch_at s18 18 (.ADDI .x28 .x28 (BitVec.ofInt 12 (-1))) hcode18 hpc18 rfl (by decide))
    rw [hreg18, if_t rfl, hpc18, pc_inc 18 (by decide)] at hs; exact hs
  rcases h18 with ⟨s19, hs19, hpc19, hcode19, hmem19, hcost19, hreg19⟩
  have h19 : StepRegC s19 .x12 (I64.ofSignedInt x.cosPos) (CODE_BASE + BitVec.ofNat 64 (4 * 20)) {{ alu := 1 }} := by
    apply mk_step_reg hcode19 (by decide)
    have hs := step_AND s19 .x12 .x12 .x28 (fetch_at s19 19 (.AND .x12 .x12 .x28) hcode19 hpc19 rfl (by decide))
    rw [hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_t rfl,
        hreg19, if_t rfl, clamp_nonneg_mask x.ndotl hndr, hpc19, pc_inc 19 (by decide)] at hs; exact hs
  rcases h19 with ⟨s20, hs20, hpc20, hcode20, hmem20, hcost20, hreg20⟩
  have hpres : ∀ r, r ≠ .x31 → r ≠ .x30 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x11 → r ≠ .x12 →
      s20.getReg r = s0.getReg r := by
    intro r h31 h30 h5' h6' h7' h28 h29 h11 h12
    rw [hreg20, if_f h12, hreg19, if_f h28, hreg18, if_f h28, hreg17, if_f h12, hreg16, if_f h12,
        hreg15, if_f h11, hreg14, if_f h11, hreg13, if_f h29, hreg12, if_f h29, hreg11, if_f h28,
        hreg10, if_f h28, hreg9, if_f h11, hreg8, if_f h29, hreg7, if_f h28, hreg6, if_f h7',
        hreg5, if_f h6', hreg4, if_f h5', hreg3, if_f h30, hreg2, if_f h30, hreg1, if_f h31]
  refine ⟨s20, ?_, hpc20, hcode20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
      (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
      (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15
      (stepN_cons hs16 (stepN_cons hs17 (stepN_cons hs18 (stepN_cons hs19 (by rw [stepN_one, hs20])))))))))))))))))))
  · rw [hmem20, hmem19, hmem18, hmem17, hmem16, hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6_eq]
  · rw [hcost20, hcost19, hcost18, hcost17, hcost16, hcost15, hcost14, hcost13, hcost12, hcost11,
        hcost10, hcost9, hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx31_9]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide),
        hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide),
        hreg4, if_f (by decide), hreg3, if_t rfl]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx5_9]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx6_9]
  · rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide),
        hreg16, if_f (by decide), hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide),
        hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hx7_9]
  · rw [hreg20, if_t rfl]
  · exact hpres .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [hpres .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx10]
  · exact hpres .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem phase2_ndotv (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 20))
    (hx5 : s0.getReg .x5 = I64.ofSignedInt x.nx)
    (hx6 : s0.getReg .x6 = I64.ofSignedInt x.ny)
    (hx7 : s0.getReg .x7 = I64.ofSignedInt x.nz)
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 16 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := 6, mem := 4, branch := 0, mulDiv := 6 }} ∧
      s'.getReg .x17 = (0#64 - (if (!x.isSil) then 1#64 else 0#64)) ∧
      (∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x11 → r ≠ .x13 → r ≠ .x17 → s'.getReg r = s0.getReg r) := by
  have hr65 : I64.inSignedRange 65536 := inSignedRange_of_bounds 65536 (by decide) (by decide)
  have hnxr : I64.inSignedRange x.nx := inSignedRange_of_bounds x.nx (by have := hv.hnx; omega) (by have := hv.hnx; omega)
  have hnyr : I64.inSignedRange x.ny := inSignedRange_of_bounds x.ny (by have := hv.hny; omega) (by have := hv.hny; omega)
  have hnzr : I64.inSignedRange x.nz := inSignedRange_of_bounds x.nz (by have := hv.hnz; omega) (by have := hv.hnz; omega)
  have hvxr : I64.inSignedRange x.vx := inSignedRange_of_bounds x.vx (by have := hv.hvx; omega) (by have := hv.hvx; omega)
  have hvyr : I64.inSignedRange x.vy := inSignedRange_of_bounds x.vy (by have := hv.hvy; omega) (by have := hv.hvy; omega)
  have hvzr : I64.inSignedRange x.vz := inSignedRange_of_bounds x.vz (by have := hv.hvz; omega) (by have := hv.hvz; omega)
  have hmx := mul_bound_65536 x.nx x.vx hv.hnx hv.hvx
  have hmy := mul_bound_65536 x.ny x.vy hv.hny hv.hvy
  have hmz := mul_bound_65536 x.nz x.vz hv.hnz hv.hvz
  have hmxr : I64.inSignedRange (x.nx * x.vx) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmyr : I64.inSignedRange (x.ny * x.vy) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmzr : I64.inSignedRange (x.nz * x.vz) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htx := tdiv_65536_bound x.nx x.vx hv.hnx hv.hvx
  have hty := tdiv_65536_bound x.ny x.vy hv.hny hv.hvy
  have htz := tdiv_65536_bound x.nz x.vz hv.hnz hv.hvz
  have htxr : I64.inSignedRange ((x.nx * x.vx).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htyr : I64.inSignedRange ((x.ny * x.vy).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have htzr : I64.inSignedRange ((x.nz * x.vz).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hsum12r : I64.inSignedRange ((x.nx * x.vx).tdiv 65536 + (x.ny * x.vy).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hndb := optics_ndotv_bounds x hv
  have hndr : I64.inSignedRange x.ndotv := inSignedRange_of_bounds _ (by omega) (by omega)
  have hrimr : I64.inSignedRange x.rim := inSignedRange_of_bounds _ (by have := hv.hrim; omega) (by have := hv.hrim; omega)
  -- 20..22: LD vx, vy, vz
  have h20 : StepRegC s0 .x28 (I64.ofSignedInt x.vx) (CODE_BASE + BitVec.ofNat 64 (4 * 21)) {{ mem := 1 }} := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LD s0 .x28 .x10 48#12 (fetch_at s0 20 (.LD .x28 .x10 48#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10]; exact in_valid_dword 6 (by decide))
    have ha : BitVec.signExtend 64 48#12 = BitVec.ofNat 64 (8 * 6) := rfl
    rw [hx10, ha, hmemIn 6 (by decide), hpc0, pc_inc 20 (by decide)] at hs; exact hs
  rcases h20 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  have h21 : StepRegC s1 .x29 (I64.ofSignedInt x.vy) (CODE_BASE + BitVec.ofNat 64 (4 * 22)) {{ mem := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x29 .x10 56#12 (fetch_at s1 21 (.LD .x29 .x10 56#12) hcode1 hpc1 rfl (by decide))
      (by rw [hreg1, if_f (by decide), hx10]; exact in_valid_dword 7 (by decide))
    have ha : BitVec.signExtend 64 56#12 = BitVec.ofNat 64 (8 * 7) := rfl
    rw [hreg1, if_f (by decide), hx10, ha, hmem1, hmemIn 7 (by decide), hpc1, pc_inc 21 (by decide)] at hs; exact hs
  rcases h21 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h22 : StepRegC s2 .x11 (I64.ofSignedInt x.vz) (CODE_BASE + BitVec.ofNat 64 (4 * 23)) {{ mem := 1 }} := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_LD s2 .x11 .x10 64#12 (fetch_at s2 22 (.LD .x11 .x10 64#12) hcode2 hpc2 rfl (by decide))
      (by rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]; exact in_valid_dword 8 (by decide))
    have ha : BitVec.signExtend 64 64#12 = BitVec.ofNat 64 (8 * 8) := rfl
    rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx10, ha, hmem2, hmem1, hmemIn 8 (by decide), hpc2, pc_inc 22 (by decide)] at hs; exact hs
  rcases h22 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 23..28: MUL/DIV
  have h23 : StepRegC s3 .x28 (I64.ofSignedInt (x.nx * x.vx)) (CODE_BASE + BitVec.ofNat 64 (4 * 24)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_MUL s3 .x28 .x5 .x28 (fetch_at s3 23 (.MUL .x28 .x5 .x28) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx5,
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl,
        ofInt_mul _ _ hnxr hvxr hmxr, hpc3, pc_inc 23 (by decide)] at hs; exact hs
  rcases h23 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h24 : StepRegC s4 .x28 (I64.ofSignedInt ((x.nx * x.vx).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 25)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_DIV s4 .x28 .x28 .x31 (fetch_at s4 24 (.DIV .x28 .x28 .x31) hcode4 hpc4 rfl (by decide))
    rw [hreg4, if_t rfl, hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx31,
        ofInt_div_pos _ _ hmxr hr65 (by decide), hpc4, pc_inc 24 (by decide)] at hs; exact hs
  rcases h24 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h25 : StepRegC s5 .x29 (I64.ofSignedInt (x.ny * x.vy)) (CODE_BASE + BitVec.ofNat 64 (4 * 26)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_MUL s5 .x29 .x6 .x29 (fetch_at s5 25 (.MUL .x29 .x6 .x29) hcode5 hpc5 rfl (by decide))
    rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx6,
        hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_t rfl,
        ofInt_mul _ _ hnyr hvyr hmyr, hpc5, pc_inc 25 (by decide)] at hs; exact hs
  rcases h25 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h26 : StepRegC s6 .x29 (I64.ofSignedInt ((x.ny * x.vy).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 27)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_DIV s6 .x29 .x29 .x31 (fetch_at s6 26 (.DIV .x29 .x29 .x31) hcode6 hpc6 rfl (by decide))
    rw [hreg6, if_t rfl, hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx31,
        ofInt_div_pos _ _ hmyr hr65 (by decide), hpc6, pc_inc 26 (by decide)] at hs; exact hs
  rcases h26 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h27 : StepRegC s7 .x11 (I64.ofSignedInt (x.nz * x.vz)) (CODE_BASE + BitVec.ofNat 64 (4 * 28)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_MUL s7 .x11 .x7 .x11 (fetch_at s7 27 (.MUL .x11 .x7 .x11) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx7,
        hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_t rfl,
        ofInt_mul _ _ hnzr hvzr hmzr, hpc7, pc_inc 27 (by decide)] at hs; exact hs
  rcases h27 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h28 : StepRegC s8 .x11 (I64.ofSignedInt ((x.nz * x.vz).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 29)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_DIV s8 .x11 .x11 .x31 (fetch_at s8 28 (.DIV .x11 .x11 .x31) hcode8 hpc8 rfl (by decide))
    rw [hreg8, if_t rfl, hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide),
        hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx31,
        ofInt_div_pos _ _ hmzr hr65 (by decide), hpc8, pc_inc 28 (by decide)] at hs; exact hs
  rcases h28 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  -- 29..30: ADD x13 = ndotv
  have h29 : StepRegC s9 .x13 (I64.ofSignedInt ((x.nx * x.vx).tdiv 65536 + (x.ny * x.vy).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * 30)) {{ alu := 1 }} := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_ADD s9 .x13 .x28 .x29 (fetch_at s9 29 (.ADD .x13 .x28 .x29) hcode9 hpc9 rfl (by decide))
    rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl,
        hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl,
        ofInt_add _ _ htxr htyr hsum12r, hpc9, pc_inc 29 (by decide)] at hs; exact hs
  rcases h29 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h30 : StepRegC s10 .x13 (I64.ofSignedInt x.ndotv) (CODE_BASE + BitVec.ofNat 64 (4 * 31)) {{ alu := 1 }} := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_ADD s10 .x13 .x13 .x11 (fetch_at s10 30 (.ADD .x13 .x13 .x11) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, hreg10, if_f (by decide), hreg9, if_t rfl,
        ofInt_add _ _ hsum12r htzr hndr, hpc10, pc_inc 30 (by decide)] at hs; exact hs
  rcases h30 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have hx10_11 : s11.getReg .x10 = IN_BASE := by
    rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide),
        hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hmem11_eq : s11.mem = s0.mem := by
    rw [hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  -- 31..35: LD rim, SLT ndotv < 0, SLT rim < ndotv, OR, SUB mask
  have h31 : StepRegC s11 .x28 (I64.ofSignedInt x.rim) (CODE_BASE + BitVec.ofNat 64 (4 * 32)) {{ mem := 1 }} := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_LD s11 .x28 .x10 296#12 (fetch_at s11 31 (.LD .x28 .x10 296#12) hcode11 hpc11 rfl (by decide))
      (by rw [hx10_11]; exact in_valid_dword 37 (by decide))
    have ha : BitVec.signExtend 64 296#12 = BitVec.ofNat 64 (8 * 37) := rfl
    rw [hx10_11, ha, hmem11_eq, hmemIn 37 (by decide), hpc11, pc_inc 31 (by decide)] at hs; exact hs
  rcases h31 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h32 : StepRegC s12 .x29 (if decide (x.ndotv < 0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 33)) {{ alu := 1 }} := by
    apply mk_step_reg hcode12 (by decide)
    have hr1 : s12.getReg .x13 = I64.ofSignedInt x.ndotv := by rw [hreg12, if_f (by decide), hreg11, if_t rfl]
    have hs := step_SLT s12 .x29 .x13 .x0 (fetch_at s12 32 (.SLT .x29 .x13 .x0) hcode12 hpc12 rfl (by decide))
    rw [hr1, MachineState.getReg_x0, ← ofInt_zero,
        ofInt_slt x.ndotv 0 hndr (inSignedRange_of_bounds 0 (by decide) (by decide)), hpc12, pc_inc 32 (by decide)] at hs; exact hs
  rcases h32 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h33 : StepRegC s13 .x28 (if decide (x.rim < x.ndotv) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 34)) {{ alu := 1 }} := by
    apply mk_step_reg hcode13 (by decide)
    have hr1 : s13.getReg .x28 = I64.ofSignedInt x.rim := by rw [hreg13, if_f (by decide), hreg12, if_t rfl]
    have hr2 : s13.getReg .x13 = I64.ofSignedInt x.ndotv := by rw [hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_t rfl]
    have hs := step_SLT s13 .x28 .x28 .x13 (fetch_at s13 33 (.SLT .x28 .x28 .x13) hcode13 hpc13 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.rim x.ndotv hrimr hndr, hpc13, pc_inc 33 (by decide)] at hs; exact hs
  rcases h33 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have hnotSil : (decide (x.ndotv < 0) || decide (x.rim < x.ndotv)) = !x.isSil := by
    unfold OpticsIn.isSil
    by_cases h1 : x.ndotv < 0 <;> by_cases h2 : x.rim < x.ndotv <;> simp [h1, h2] <;> omega
  have h34 : StepRegC s14 .x28 (if (!x.isSil) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 35)) {{ alu := 1 }} := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_OR s14 .x28 .x29 .x28 (fetch_at s14 34 (.OR .x28 .x29 .x28) hcode14 hpc14 rfl (by decide))
    rw [hreg14, if_f (by decide), hreg13, if_t rfl, hreg14, if_t rfl, or_bool_word, hnotSil, hpc14, pc_inc 34 (by decide)] at hs; exact hs
  rcases h34 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  have h35 : StepRegC s15 .x17 (0#64 - (if (!x.isSil) then 1#64 else 0#64)) (CODE_BASE + BitVec.ofNat 64 (4 * 36)) {{ alu := 1 }} := by
    apply mk_step_reg hcode15 (by decide)
    have hs := step_SUB s15 .x17 .x0 .x28 (fetch_at s15 35 (.SUB .x17 .x0 .x28) hcode15 hpc15 rfl (by decide))
    rw [MachineState.getReg_x0, hreg15, if_t rfl, hpc15, pc_inc 35 (by decide)] at hs; exact hs
  rcases h35 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  refine ⟨s16, ?_, hpc16, hcode16, ?_, ?_, by rw [hreg16, if_t rfl], ?_⟩
  · exact stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
      (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
      (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15 (by rw [stepN_one, hs16])))))))))))))))
  · rw [hmem16, hmem15, hmem14, hmem13, hmem12, hmem11_eq]
  · rw [hcost16, hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9,
        hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro r h28 h29 h11 h13 h17
    rw [hreg16, if_f h17, hreg15, if_f h28, hreg14, if_f h28, hreg13, if_f h29, hreg12, if_f h28,
        hreg11, if_f h13, hreg10, if_f h13, hreg9, if_f h11, hreg8, if_f h11, hreg7, if_f h29,
        hreg6, if_f h29, hreg5, if_f h28, hreg4, if_f h28, hreg3, if_f h11, hreg2, if_f h29, hreg1, if_f h28]

private theorem phase3_channel (pc0 inA inL outOff : Nat) (rd : Reg) (a l cp : Int) (s0 : MachineState)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * pc0))
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx12 : s0.getReg .x12 = I64.ofSignedInt cp) (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536)
    (ha : 0 ≤ a ∧ a ≤ 65536) (hl : 0 ≤ l ∧ l ≤ 65536) (hc : 0 ≤ cp ∧ cp ≤ 196608)
    (hrd : rd ≠ .x0 ∧ rd ≠ .x28 ∧ rd ≠ .x10 ∧ rd ≠ .x16 ∧ rd ≠ .x12 ∧ rd ≠ .x31)
    (hinA : inA < 39) (hinL : inL < 39) (hout : outOff < 12) (hpcB : pc0 + 7 ≤ 129)
    (hmemA : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * inA)) = I64.ofSignedInt a)
    (hmemL : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * inL)) = I64.ofSignedInt l)
    (hw0 : candidateWords[pc0]? = some (encode (.LD rd .x10 (BitVec.ofNat 12 (8 * inA)))))
    (hw1 : candidateWords[pc0 + 1]? = some (encode (.LD .x28 .x10 (BitVec.ofNat 12 (8 * inL)))))
    (hw2 : candidateWords[pc0 + 2]? = some (encode (.MUL rd rd .x28)))
    (hw3 : candidateWords[pc0 + 3]? = some (encode (.DIV rd rd .x31)))
    (hw4 : candidateWords[pc0 + 4]? = some (encode (.MUL rd rd .x12)))
    (hw5 : candidateWords[pc0 + 5]? = some (encode (.DIV rd rd .x31)))
    (hw6 : candidateWords[pc0 + 6]? = some (encode (.SD .x16 rd (BitVec.ofNat 12 (8 * outOff))))) :
    let res := (((a * l).tdiv 65536) * cp).tdiv 65536
    ∃ s',
      stepN 7 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 7)) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * outOff)) (I64.ofSignedInt res) ∧
      s'.cost = s0.cost + {{ alu := 0, mem := 3, branch := 0, mulDiv := 4 }} ∧
      s'.getReg rd = I64.ofSignedInt res ∧
      (∀ r, r ≠ rd → r ≠ .x28 → s'.getReg r = s0.getReg r) := by
  dsimp only
  have hr65 : I64.inSignedRange 65536 := inSignedRange_of_bounds 65536 (by decide) (by decide)
  have har : I64.inSignedRange a := inSignedRange_of_bounds a (by omega) (by omega)
  have hlr : I64.inSignedRange l := inSignedRange_of_bounds l (by omega) (by omega)
  have hcr : I64.inSignedRange cp := inSignedRange_of_bounds cp (by omega) (by omega)
  have hm1 := mul_nonneg_bound a l 65536 65536 ha hl
  have hm1r : I64.inSignedRange (a * l) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hcb := optics_rad_ch_bounds a l cp ha hl hc
  have hd1r : I64.inSignedRange ((a * l).tdiv 65536) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hm2 := mul_nonneg_bound ((a * l).tdiv 65536) cp 65536 196608 ⟨hcb.1, hcb.2.1⟩ hc
  have hm2r : I64.inSignedRange (((a * l).tdiv 65536) * cp) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hsext : ∀ n : Nat, n < 2048 → BitVec.signExtend 64 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
    intro n hn
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 64 12 = 12 by rfl]
    have h1 : (BitVec.ofNat 12 n).toInt = (n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
    have h2 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
    rw [h1, h2]
    unfold Int.bmod; dsimp only
    have hm : (n : Int) % ((2 ^ 12 : Nat) : Int) = (n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; split <;> omega
  have hsA := hsext (8 * inA) (by omega)
  have hsL := hsext (8 * inL) (by omega)
  have hsO := hsext (8 * outOff) (by omega)
  -- 0: LD rd, x10, 8*inA
  have h0 : StepRegC s0 rd (I64.ofSignedInt a) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 1))) {{ mem := 1 }} := by
    apply mk_step_reg hcode0 hrd.1
    have hs := step_LD s0 rd .x10 (BitVec.ofNat 12 (8 * inA)) (fetch_at s0 pc0 _ hcode0 hpc0 hw0 (by omega))
      (by rw [hx10, hsA]; exact in_valid_dword inA hinA)
    rw [hx10, hsA, hmemA, hpc0, pc_inc pc0 (by omega)] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 1: LD x28, x10, 8*inL
  have h1 : StepRegC s1 .x28 (I64.ofSignedInt l) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 2))) {{ mem := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x28 .x10 (BitVec.ofNat 12 (8 * inL)) (fetch_at s1 (pc0 + 1) _ hcode1 hpc1 hw1 (by omega))
      (by rw [hreg1, if_f hrd.2.2.1.symm, hx10, hsL]; exact in_valid_dword inL hinL)
    rw [hreg1, if_f hrd.2.2.1.symm, hx10, hsL, hmem1, hmemL, hpc1, pc_inc (pc0 + 1) (by omega)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 2: MUL rd, rd, x28
  have h2 : StepRegC s2 rd (I64.ofSignedInt (a * l)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 3))) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode2 hrd.1
    have hs := step_MUL s2 rd rd .x28 (fetch_at s2 (pc0 + 2) _ hcode2 hpc2 hw2 (by omega))
    rw [hreg2, if_f hrd.2.1, hreg1, if_t rfl, hreg2, if_t rfl, ofInt_mul _ _ har hlr hm1r, hpc2, pc_inc (pc0 + 2) (by omega)] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 3: DIV rd, rd, x31
  have h3 : StepRegC s3 rd (I64.ofSignedInt ((a * l).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 4))) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode3 hrd.1
    have hs := step_DIV s3 rd rd .x31 (fetch_at s3 (pc0 + 3) _ hcode3 hpc3 hw3 (by omega))
    rw [hreg3, if_t rfl, hreg3, if_f hrd.2.2.2.2.2.symm, hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.2.2.symm, hx31,
        ofInt_div_pos _ _ hm1r hr65 (by decide), hpc3, pc_inc (pc0 + 3) (by omega)] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  -- 4: MUL rd, rd, x12
  have h4 : StepRegC s4 rd (I64.ofSignedInt (((a * l).tdiv 65536) * cp)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 5))) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode4 hrd.1
    have hs := step_MUL s4 rd rd .x12 (fetch_at s4 (pc0 + 4) _ hcode4 hpc4 hw4 (by omega))
    rw [hreg4, if_t rfl, hreg4, if_f hrd.2.2.2.2.1.symm, hreg3, if_f hrd.2.2.2.2.1.symm, hreg2, if_f (by decide),
        hreg1, if_f hrd.2.2.2.2.1.symm, hx12, ofInt_mul _ _ hd1r hcr hm2r, hpc4, pc_inc (pc0 + 4) (by omega)] at hs; exact hs
  rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  -- 5: DIV rd, rd, x31
  have h5 : StepRegC s5 rd (I64.ofSignedInt ((((a * l).tdiv 65536) * cp).tdiv 65536)) (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 6))) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode5 hrd.1
    have hs := step_DIV s5 rd rd .x31 (fetch_at s5 (pc0 + 5) _ hcode5 hpc5 hw5 (by omega))
    rw [hreg5, if_t rfl, hreg5, if_f hrd.2.2.2.2.2.symm, hreg4, if_f hrd.2.2.2.2.2.symm, hreg3, if_f hrd.2.2.2.2.2.symm,
        hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.2.2.symm, hx31,
        ofInt_div_pos _ _ hm2r hr65 (by decide), hpc5, pc_inc (pc0 + 5) (by omega)] at hs; exact hs
  rcases h5 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  -- 6: SD x16, rd, 8*outOff
  have h6 : StepMemC s6 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * outOff)) (I64.ofSignedInt ((((a * l).tdiv 65536) * cp).tdiv 65536)))
      (CODE_BASE + BitVec.ofNat 64 (4 * (pc0 + 7))) {{ mem := 1 }} := by
    apply mk_step_mem hcode6
    have hs := step_SD s6 .x16 rd (BitVec.ofNat 12 (8 * outOff)) (fetch_at s6 (pc0 + 6) _ hcode6 hpc6 hw6 (by omega))
      (by rw [hreg6, if_f hrd.2.2.2.1.symm, hreg5, if_f hrd.2.2.2.1.symm, hreg4, if_f hrd.2.2.2.1.symm,
              hreg3, if_f hrd.2.2.2.1.symm, hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.1.symm, hx16, hsO]
          exact out_valid_dword outOff hout)
    rw [hreg6, if_f hrd.2.2.2.1.symm, hreg5, if_f hrd.2.2.2.1.symm, hreg4, if_f hrd.2.2.2.1.symm,
        hreg3, if_f hrd.2.2.2.1.symm, hreg2, if_f (by decide), hreg1, if_f hrd.2.2.2.1.symm, hx16, hsO,
        hreg6, if_t rfl, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1, hpc6, pc_inc (pc0 + 6) (by omega)] at hs; exact hs
  rcases h6 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  refine ⟨s7, stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5 (stepN_cons hs6 (by rw [stepN_one, hs7])))))),
          hpc7, hcode7, hmem7, ?_, by rw [hreg7, hreg6, if_t rfl], ?_⟩
  · rw [hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ x y : CostVec, x + y = ⟨x.alu + y.alu, x.mem + y.mem, x.branch + y.branch, x.mulDiv + y.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro r h1 h2
    rw [hreg7, hreg6, if_f h1, hreg5, if_f h1, hreg4, if_f h1, hreg3, if_f h1, hreg2, if_f h2, hreg1, if_f h1]

private theorem phase3_lambert (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 36))
    (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx12 : s0.getReg .x12 = I64.ofSignedInt x.cosPos) (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 21 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s0.cost + {{ alu := 0, mem := 9, branch := 0, mulDiv := 12 }} ∧
      s'.getReg .x5 = I64.ofSignedInt x.radR ∧
      s'.getReg .x6 = I64.ofSignedInt x.radG ∧
      s'.getReg .x7 = I64.ofSignedInt x.radB ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → s'.getReg r = s0.getReg r) ∧
      (∀ k (hk : k < 39), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = I64.ofSignedInt x.radR ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = I64.ofSignedInt x.radG ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 5)) = I64.ofSignedInt x.radB := by
  have hc := optics_cosPos_bounds x hv
  obtain ⟨s1, hr1, hpc1, hcode1, hmem1, hcost1, hx5_1, hreg1⟩ :=
    phase3_channel 36 15 12 3 .x5 x.ar x.lr x.cosPos s0 hpc0 hcode0 hx10 hx16 hx12 hx31
      hv.har hv.hlr hc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (hmemIn 15 (by decide)) (hmemIn 12 (by decide))
      rfl rfl rfl rfl rfl rfl rfl
  have hmemIn1 : ∀ k (hk : k < 39), readDword s1.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) := by
    intro k hk; rw [hmem1, readDword_writeDword_disj _ _ _ _ (out_in_disj 3 k (by decide) hk)]; exact hmemIn k hk
  obtain ⟨s2, hr2, hpc2, hcode2, hmem2, hcost2, hx6_2, hreg2⟩ :=
    phase3_channel 43 16 13 4 .x6 x.ag x.lg x.cosPos s1 hpc1 hcode1
      (by rw [hreg1 .x10 (by decide) (by decide), hx10]) (by rw [hreg1 .x16 (by decide) (by decide), hx16])
      (by rw [hreg1 .x12 (by decide) (by decide), hx12]) (by rw [hreg1 .x31 (by decide) (by decide), hx31])
      hv.hag hv.hlg hc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (hmemIn1 16 (by decide)) (hmemIn1 13 (by decide))
      rfl rfl rfl rfl rfl rfl rfl
  have hmemIn2 : ∀ k (hk : k < 39), readDword s2.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) := by
    intro k hk; rw [hmem2, readDword_writeDword_disj _ _ _ _ (out_in_disj 4 k (by decide) hk)]; exact hmemIn1 k hk
  obtain ⟨s3, hr3, hpc3, hcode3, hmem3, hcost3, hx7_3, hreg3⟩ :=
    phase3_channel 50 17 14 5 .x7 x.ab x.lb x.cosPos s2 hpc2 hcode2
      (by rw [hreg2 .x10 (by decide) (by decide), hreg1 .x10 (by decide) (by decide), hx10])
      (by rw [hreg2 .x16 (by decide) (by decide), hreg1 .x16 (by decide) (by decide), hx16])
      (by rw [hreg2 .x12 (by decide) (by decide), hreg1 .x12 (by decide) (by decide), hx12])
      (by rw [hreg2 .x31 (by decide) (by decide), hreg1 .x31 (by decide) (by decide), hx31])
      hv.hab hv.hlb hc ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
      (by decide) (by decide) (by decide) (by decide) (hmemIn2 17 (by decide)) (hmemIn2 14 (by decide))
      rfl rfl rfl rfl rfl rfl rfl
  refine ⟨s3, stepN_add (stepN_add hr1 hr2) hr3, hpc3, hcode3, ?_,
          by rw [hreg3 .x5 (by decide) (by decide), hreg2 .x5 (by decide) (by decide), hx5_1]; rfl,
          by rw [hreg3 .x6 (by decide) (by decide), hx6_2]; rfl,
          hx7_3,
          fun r h5 h6 h7 h28 => by rw [hreg3 r h7 h28, hreg2 r h6 h28, hreg1 r h5 h28],
          fun k hk => by rw [hmem3, readDword_writeDword_disj _ _ _ _ (out_in_disj 5 k (by decide) hk)]; exact hmemIn2 k hk,
          ?_, ?_, ?_⟩
  · rw [hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · rw [hmem3, readDword_writeDword_disj _ _ _ _ (out_out_disj 5 3 (by decide) (by decide) (by decide)),
        hmem2, readDword_writeDword_disj _ _ _ _ (out_out_disj 4 3 (by decide) (by decide) (by decide)),
        hmem1, readDword_writeDword_same]; rfl
  · rw [hmem3, readDword_writeDword_disj _ _ _ _ (out_out_disj 5 4 (by decide) (by decide) (by decide)),
        hmem2, readDword_writeDword_same]; rfl
  · rw [hmem3, readDword_writeDword_same]; rfl

private theorem phase4_lum (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 57))
    (hx5 : s0.getReg .x5 = I64.ofSignedInt x.radR)
    (hx6 : s0.getReg .x6 = I64.ofSignedInt x.radG)
    (hx7 : s0.getReg .x7 = I64.ofSignedInt x.radB)
    (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx30 : s0.getReg .x30 = I64.ofSignedInt 10000)
    (hx31 : s0.getReg .x31 = I64.ofSignedInt 65536) :
    ∃ s',
      stepN 14 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s0.cost + {{ alu := 7, mem := 3, branch := 0, mulDiv := 4 }} ∧
      s'.getReg .x18 = I64.ofSignedInt x.lum ∧
      (∀ r, r ≠ .x28 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x18 → s'.getReg r = s0.getReg r) ∧
      (∀ k (_hk : k < 39), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k))) ∧
      (∀ j (_hj : j < 12), j ≠ 1 → j ≠ 10 → j ≠ 11 → readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = readDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * j))) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = I64.ofSignedInt x.lum ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 10)) = I64.ofSignedInt x.lum ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 11)) = I64.ofSignedInt 65536 := by
  obtain ⟨hr, hg, hb⟩ := optics_rad_bounds x hv
  have hrr : I64.inSignedRange x.radR := inSignedRange_of_bounds _ (by omega) (by omega)
  have hgr : I64.inSignedRange x.radG := inSignedRange_of_bounds _ (by omega) (by omega)
  have hbr : I64.inSignedRange x.radB := inSignedRange_of_bounds _ (by omega) (by omega)
  have hr2126 : I64.inSignedRange 2126 := inSignedRange_of_bounds 2126 (by decide) (by decide)
  have hr7152 : I64.inSignedRange 7152 := inSignedRange_of_bounds 7152 (by decide) (by decide)
  have hr722 : I64.inSignedRange 722 := inSignedRange_of_bounds 722 (by decide) (by decide)
  have hr10000 : I64.inSignedRange 10000 := inSignedRange_of_bounds 10000 (by decide) (by decide)
  have hmr : I64.inSignedRange (x.radR * 2126) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmg : I64.inSignedRange (x.radG * 7152) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hmb : I64.inSignedRange (x.radB * 722) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hrg : I64.inSignedRange (x.radR * 2126 + x.radG * 7152) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hrgb : I64.inSignedRange (x.radR * 2126 + x.radG * 7152 + x.radB * 722) := inSignedRange_of_bounds _ (by omega) (by omega)
  -- 57..59: 2126, MUL x5
  have h57 : StepRegC s0 .x28 (BitVec.signExtend 64 1063#12) (CODE_BASE + BitVec.ofNat 64 (4 * 58)) {{ alu := 1 }} := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_ADDI s0 .x28 .x0 1063#12 (fetch_at s0 57 (.ADDI .x28 .x0 1063#12) hcode0 hpc0 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc0, pc_inc 57 (by decide)] at hs; exact hs
  rcases h57 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  have h58 : StepRegC s1 .x28 (I64.ofSignedInt 2126) (CODE_BASE + BitVec.ofNat 64 (4 * 59)) {{ alu := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_SLLI s1 .x28 .x28 1#6 (fetch_at s1 58 (.SLLI .x28 .x28 1#6) hcode1 hpc1 rfl (by decide))
    have hc : BitVec.signExtend 64 1063#12 <<< (1#6 : BitVec 6).toNat = I64.ofSignedInt 2126 := by decide
    rw [hreg1, if_t rfl, hc, hpc1, pc_inc 58 (by decide)] at hs; exact hs
  rcases h58 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h59 : StepRegC s2 .x5 (I64.ofSignedInt (x.radR * 2126)) (CODE_BASE + BitVec.ofNat 64 (4 * 60)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_MUL s2 .x5 .x5 .x28 (fetch_at s2 59 (.MUL .x5 .x5 .x28) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx5, hreg2, if_t rfl, ofInt_mul _ _ hrr hr2126 hmr, hpc2, pc_inc 59 (by decide)] at hs; exact hs
  rcases h59 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 60..62: 7152, MUL x6
  have h60 : StepRegC s3 .x28 (BitVec.signExtend 64 447#12) (CODE_BASE + BitVec.ofNat 64 (4 * 61)) {{ alu := 1 }} := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_ADDI s3 .x28 .x0 447#12 (fetch_at s3 60 (.ADDI .x28 .x0 447#12) hcode3 hpc3 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc3, pc_inc 60 (by decide)] at hs; exact hs
  rcases h60 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h61 : StepRegC s4 .x28 (I64.ofSignedInt 7152) (CODE_BASE + BitVec.ofNat 64 (4 * 62)) {{ alu := 1 }} := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_SLLI s4 .x28 .x28 4#6 (fetch_at s4 61 (.SLLI .x28 .x28 4#6) hcode4 hpc4 rfl (by decide))
    have hc : BitVec.signExtend 64 447#12 <<< (4#6 : BitVec 6).toNat = I64.ofSignedInt 7152 := by decide
    rw [hreg4, if_t rfl, hc, hpc4, pc_inc 61 (by decide)] at hs; exact hs
  rcases h61 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h62 : StepRegC s5 .x6 (I64.ofSignedInt (x.radG * 7152)) (CODE_BASE + BitVec.ofNat 64 (4 * 63)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_MUL s5 .x6 .x6 .x28 (fetch_at s5 62 (.MUL .x6 .x6 .x28) hcode5 hpc5 rfl (by decide))
    rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx6,
        hreg5, if_t rfl, ofInt_mul _ _ hgr hr7152 hmg, hpc5, pc_inc 62 (by decide)] at hs; exact hs
  rcases h62 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  -- 63..64: 722, MUL x7
  have h63 : StepRegC s6 .x28 (I64.ofSignedInt 722) (CODE_BASE + BitVec.ofNat 64 (4 * 64)) {{ alu := 1 }} := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_ADDI s6 .x28 .x0 722#12 (fetch_at s6 63 (.ADDI .x28 .x0 722#12) hcode6 hpc6 rfl (by decide))
    have hc : BitVec.signExtend 64 722#12 = I64.ofSignedInt 722 := by decide
    rw [MachineState.getReg_x0, BitVec.zero_add, hc, hpc6, pc_inc 63 (by decide)] at hs; exact hs
  rcases h63 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h64 : StepRegC s7 .x7 (I64.ofSignedInt (x.radB * 722)) (CODE_BASE + BitVec.ofNat 64 (4 * 65)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_MUL s7 .x7 .x7 .x28 (fetch_at s7 64 (.MUL .x7 .x7 .x28) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx7,
        hreg7, if_t rfl, ofInt_mul _ _ hbr hr722 hmb, hpc7, pc_inc 64 (by decide)] at hs; exact hs
  rcases h64 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  -- 65..67: ADD, ADD, DIV x18 = lum
  have h65 : StepRegC s8 .x18 (I64.ofSignedInt (x.radR * 2126 + x.radG * 7152)) (CODE_BASE + BitVec.ofNat 64 (4 * 66)) {{ alu := 1 }} := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_ADD s8 .x18 .x5 .x6 (fetch_at s8 65 (.ADD .x18 .x5 .x6) hcode8 hpc8 rfl (by decide))
    rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_t rfl,
        hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl,
        ofInt_add _ _ hmr hmg hrg, hpc8, pc_inc 65 (by decide)] at hs; exact hs
  rcases h65 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h66 : StepRegC s9 .x18 (I64.ofSignedInt (x.radR * 2126 + x.radG * 7152 + x.radB * 722)) (CODE_BASE + BitVec.ofNat 64 (4 * 67)) {{ alu := 1 }} := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_ADD s9 .x18 .x18 .x7 (fetch_at s9 66 (.ADD .x18 .x18 .x7) hcode9 hpc9 rfl (by decide))
    rw [hreg9, if_t rfl, hreg9, if_f (by decide), hreg8, if_t rfl,
        ofInt_add _ _ hrg hmb hrgb, hpc9, pc_inc 66 (by decide)] at hs; exact hs
  rcases h66 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h67 : StepRegC s10 .x18 (I64.ofSignedInt x.lum) (CODE_BASE + BitVec.ofNat 64 (4 * 68)) {{ mulDiv := 1 }} := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_DIV s10 .x18 .x18 .x30 (fetch_at s10 67 (.DIV .x18 .x18 .x30) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide),
        hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx30,
        ofInt_div_pos _ _ hrgb hr10000 (by decide), hpc10, pc_inc 67 (by decide)] at hs; exact hs
  rcases h67 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have hpres11 : ∀ r, r ≠ .x28 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x18 → s11.getReg r = s0.getReg r := by
    intro r h28 h5 h6 h7 h18
    rw [hreg11, if_f h18, hreg10, if_f h18, hreg9, if_f h18, hreg8, if_f h7, hreg7, if_f h28,
        hreg6, if_f h6, hreg5, if_f h28, hreg4, if_f h28, hreg3, if_f h5, hreg2, if_f h28, hreg1, if_f h28]
  have hmem11_eq : s11.mem = s0.mem := by
    rw [hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hx16_11 : s11.getReg .x16 = OUT_BASE := by rw [hpres11 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16]
  have hx31_11 : s11.getReg .x31 = I64.ofSignedInt 65536 := by rw [hpres11 .x31 (by decide) (by decide) (by decide) (by decide) (by decide), hx31]
  -- 68..70: SD OUT+8, OUT+80, OUT+88
  have h68 : StepMemC s11 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) (I64.ofSignedInt x.lum))
      (CODE_BASE + BitVec.ofNat 64 (4 * 69)) {{ mem := 1 }} := by
    apply mk_step_mem hcode11
    have hs := step_SD s11 .x16 .x18 8#12 (fetch_at s11 68 (.SD .x16 .x18 8#12) hcode11 hpc11 rfl (by decide))
      (by rw [hx16_11]; exact out_valid_dword 1 (by decide))
    have ha : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 * 1) := rfl
    rw [hx16_11, ha, hreg11, if_t rfl, hmem11_eq, hpc11, pc_inc 68 (by decide)] at hs; exact hs
  rcases h68 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h69 : StepMemC s12 (writeDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 10)) (I64.ofSignedInt x.lum))
      (CODE_BASE + BitVec.ofNat 64 (4 * 70)) {{ mem := 1 }} := by
    apply mk_step_mem hcode12
    have hs := step_SD s12 .x16 .x18 80#12 (fetch_at s12 69 (.SD .x16 .x18 80#12) hcode12 hpc12 rfl (by decide))
      (by rw [hreg12, hx16_11]; exact out_valid_dword 10 (by decide))
    have ha : BitVec.signExtend 64 80#12 = BitVec.ofNat 64 (8 * 10) := rfl
    rw [hreg12, hx16_11, ha, hreg12, hreg11, if_t rfl, hpc12, pc_inc 69 (by decide)] at hs; exact hs
  rcases h69 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h70 : StepMemC s13 (writeDword s13.mem (OUT_BASE + BitVec.ofNat 64 (8 * 11)) (I64.ofSignedInt 65536))
      (CODE_BASE + BitVec.ofNat 64 (4 * 71)) {{ mem := 1 }} := by
    apply mk_step_mem hcode13
    have hs := step_SD s13 .x16 .x31 88#12 (fetch_at s13 70 (.SD .x16 .x31 88#12) hcode13 hpc13 rfl (by decide))
      (by rw [hreg13, hreg12, hx16_11]; exact out_valid_dword 11 (by decide))
    have ha : BitVec.signExtend 64 88#12 = BitVec.ofNat 64 (8 * 11) := rfl
    rw [hreg13, hreg12, hx16_11, ha, hreg13, hreg12, hx31_11, hpc13, pc_inc 70 (by decide)] at hs; exact hs
  rcases h70 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  refine ⟨s14,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (by rw [stepN_one, hs14]))))))))))))),
          hpc14, hcode14, ?_, by rw [hreg14, hreg13, hreg12, hreg11, if_t rfl],
          fun r h28 h5 h6 h7 h18 => by rw [hreg14, hreg13, hreg12, hpres11 r h28 h5 h6 h7 h18],
          ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcost14, hcost13, hcost12, hcost11, hcost10, hcost9, hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro k _hk
    rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_in_disj 11 k (by decide) _hk),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_in_disj 10 k (by decide) _hk),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_in_disj 1 k (by decide) _hk)]
  · intro j _hj h1 h10 h11
    rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 11 j (by decide) _hj h11.symm),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 10 j (by decide) _hj h10.symm),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_out_disj 1 j (by decide) _hj h1.symm)]
  · rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 11 1 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 10 1 (by decide) (by decide) (by decide)),
        hmem12, readDword_writeDword_same]
  · rw [hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 11 10 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_same]
  · rw [hmem14, readDword_writeDword_same]

private theorem phase5_quantize (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 71))
    (hx10 : s0.getReg .x10 = IN_BASE)
    (hx18 : s0.getReg .x18 = I64.ofSignedInt x.lum)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 25 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.mem = s0.mem ∧
      s'.cost = s0.cost + {{ alu := 20, mem := 5, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x19 = BitVec.ofNat 64 x.clampedBand ∧
      (∀ r, r ≠ .x14 → r ≠ .x19 → r ≠ .x28 → r ≠ .x29 → s'.getReg r = s0.getReg r) := by
  have hlumb := optics_lum_bounds x hv
  have hlumr : I64.inSignedRange x.lum := inSignedRange_of_bounds _ (by omega) (by omega)
  have hge_iff : ∀ t : Int, (!decide (x.lum < t)) = decide (t ≤ x.lum) := fun t => by
    by_cases h : x.lum < t <;> simp [h] <;> omega
  have hult_nat : ∀ (a : Nat) (b : Word), a < 10 →
      BitVec.ult (BitVec.ofNat 64 a) b = decide (a < b.toNat) := by
    intro a b ha; unfold BitVec.ult; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  have hadd_nat : ∀ a b : Nat, BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := fun a b => by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- 71: LD x14 = bc
  have h71 : StepRegC s0 .x14 x.bc (CODE_BASE + BitVec.ofNat 64 (4 * 72)) {{ mem := 1 }} := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LD s0 .x14 .x10 160#12 (fetch_at s0 71 (.LD .x14 .x10 160#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10]; exact in_valid_dword 20 (by decide))
    have ha : BitVec.signExtend 64 160#12 = BitVec.ofNat 64 (8 * 20) := rfl
    rw [hx10, ha, hmemIn 20 (by decide), hpc0, pc_inc 71 (by decide)] at hs; exact hs
  rcases h71 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 72..74: th0 -> x19 = g0
  let g0 : Nat := if x.t0 ≤ x.lum then 1 else 0
  let g1 : Nat := if x.t1 ≤ x.lum then 1 else 0
  let g2 : Nat := if x.t2 ≤ x.lum ∧ 2 < x.bc.toNat then 1 else 0
  let g3 : Nat := if x.t3 ≤ x.lum ∧ 3 < x.bc.toNat then 1 else 0
  have h72 : StepRegC s1 .x28 (I64.ofSignedInt x.t0) (CODE_BASE + BitVec.ofNat 64 (4 * 73)) {{ mem := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x28 .x10 168#12 (fetch_at s1 72 (.LD .x28 .x10 168#12) hcode1 hpc1 rfl (by decide))
      (by rw [hreg1, if_f (by decide), hx10]; exact in_valid_dword 21 (by decide))
    have ha : BitVec.signExtend 64 168#12 = BitVec.ofNat 64 (8 * 21) := rfl
    rw [hreg1, if_f (by decide), hx10, ha, hmem1, hmemIn 21 (by decide), hpc1, pc_inc 72 (by decide)] at hs; exact hs
  rcases h72 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h73 : StepRegC s2 .x28 (if decide (x.lum < x.t0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 74)) {{ alu := 1 }} := by
    apply mk_step_reg hcode2 (by decide)
    have hr1 : s2.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx18]
    have hr2 : s2.getReg .x28 = I64.ofSignedInt x.t0 := by rw [hreg2, if_t rfl]
    have hs := step_SLT s2 .x28 .x18 .x28 (fetch_at s2 73 (.SLT .x28 .x18 .x28) hcode2 hpc2 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t0 hlumr hv.ht0, hpc2, pc_inc 73 (by decide)] at hs; exact hs
  rcases h73 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  have h74 : StepRegC s3 .x19 (BitVec.ofNat 64 g0) (CODE_BASE + BitVec.ofNat 64 (4 * 75)) {{ alu := 1 }} := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_XORI s3 .x19 .x28 1#12 (fetch_at s3 74 (.XORI .x19 .x28 1#12) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_t rfl, xori_one_bool, hge_iff, hpc3, pc_inc 74 (by decide)] at hs
    have hv0 : (if decide (x.t0 ≤ x.lum) then 1#64 else 0#64) = BitVec.ofNat 64 g0 := by
      dsimp [g0]; by_cases h : x.t0 ≤ x.lum <;> simp [h]
    rw [hv0] at hs; exact hs
  rcases h74 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have hx10_4 : s4.getReg .x10 = IN_BASE := by rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hx18_4 : s4.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx18]
  have hx14_4 : s4.getReg .x14 = x.bc := by rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl]
  have hmem4_eq : s4.mem = s0.mem := by rw [hmem4, hmem3, hmem2, hmem1]
  -- 75..78: th1 -> x19 = g0 + g1
  have h75 : StepRegC s4 .x28 (I64.ofSignedInt x.t1) (CODE_BASE + BitVec.ofNat 64 (4 * 76)) {{ mem := 1 }} := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_LD s4 .x28 .x10 176#12 (fetch_at s4 75 (.LD .x28 .x10 176#12) hcode4 hpc4 rfl (by decide))
      (by rw [hx10_4]; exact in_valid_dword 22 (by decide))
    have ha : BitVec.signExtend 64 176#12 = BitVec.ofNat 64 (8 * 22) := rfl
    rw [hx10_4, ha, hmem4_eq, hmemIn 22 (by decide), hpc4, pc_inc 75 (by decide)] at hs; exact hs
  rcases h75 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h76 : StepRegC s5 .x28 (if decide (x.lum < x.t1) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 77)) {{ alu := 1 }} := by
    apply mk_step_reg hcode5 (by decide)
    have hr1 : s5.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg5, if_f (by decide), hx18_4]
    have hr2 : s5.getReg .x28 = I64.ofSignedInt x.t1 := by rw [hreg5, if_t rfl]
    have hs := step_SLT s5 .x28 .x18 .x28 (fetch_at s5 76 (.SLT .x28 .x18 .x28) hcode5 hpc5 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t1 hlumr hv.ht1, hpc5, pc_inc 76 (by decide)] at hs; exact hs
  rcases h76 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h77 : StepRegC s6 .x28 (BitVec.ofNat 64 g1) (CODE_BASE + BitVec.ofNat 64 (4 * 78)) {{ alu := 1 }} := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_XORI s6 .x28 .x28 1#12 (fetch_at s6 77 (.XORI .x28 .x28 1#12) hcode6 hpc6 rfl (by decide))
    rw [hreg6, if_t rfl, xori_one_bool, hge_iff, hpc6, pc_inc 77 (by decide)] at hs
    have hv1 : (if decide (x.t1 ≤ x.lum) then 1#64 else 0#64) = BitVec.ofNat 64 g1 := by
      dsimp [g1]; by_cases h : x.t1 ≤ x.lum <;> simp [h]
    rw [hv1] at hs; exact hs
  rcases h77 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have h78 : StepRegC s7 .x19 (BitVec.ofNat 64 (g0 + g1)) (CODE_BASE + BitVec.ofNat 64 (4 * 79)) {{ alu := 1 }} := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_ADD s7 .x19 .x19 .x28 (fetch_at s7 78 (.ADD .x19 .x19 .x28) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl,
        hreg7, if_t rfl, hadd_nat, hpc7, pc_inc 78 (by decide)] at hs; exact hs
  rcases h78 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have hx10_8 : s8.getReg .x10 = IN_BASE := by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hx10_4]
  have hx18_8 : s8.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hx18_4]
  have hx14_8 : s8.getReg .x14 = x.bc := by rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hx14_4]
  have hmem8_eq : s8.mem = s0.mem := by rw [hmem8, hmem7, hmem6, hmem5, hmem4_eq]
  -- 79..85: th2 -> x19 = g0 + g1 + g2
  have h79 : StepRegC s8 .x28 (I64.ofSignedInt x.t2) (CODE_BASE + BitVec.ofNat 64 (4 * 80)) {{ mem := 1 }} := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_LD s8 .x28 .x10 184#12 (fetch_at s8 79 (.LD .x28 .x10 184#12) hcode8 hpc8 rfl (by decide))
      (by rw [hx10_8]; exact in_valid_dword 23 (by decide))
    have ha : BitVec.signExtend 64 184#12 = BitVec.ofNat 64 (8 * 23) := rfl
    rw [hx10_8, ha, hmem8_eq, hmemIn 23 (by decide), hpc8, pc_inc 79 (by decide)] at hs; exact hs
  rcases h79 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h80 : StepRegC s9 .x28 (if decide (x.lum < x.t2) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 81)) {{ alu := 1 }} := by
    apply mk_step_reg hcode9 (by decide)
    have hr1 : s9.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg9, if_f (by decide), hx18_8]
    have hr2 : s9.getReg .x28 = I64.ofSignedInt x.t2 := by rw [hreg9, if_t rfl]
    have hs := step_SLT s9 .x28 .x18 .x28 (fetch_at s9 80 (.SLT .x28 .x18 .x28) hcode9 hpc9 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t2 hlumr hv.ht2, hpc9, pc_inc 80 (by decide)] at hs; exact hs
  rcases h80 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have h81 : StepRegC s10 .x28 (if decide (x.t2 ≤ x.lum) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 82)) {{ alu := 1 }} := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_XORI s10 .x28 .x28 1#12 (fetch_at s10 81 (.XORI .x28 .x28 1#12) hcode10 hpc10 rfl (by decide))
    rw [hreg10, if_t rfl, xori_one_bool, hge_iff, hpc10, pc_inc 81 (by decide)] at hs; exact hs
  rcases h81 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h82 : StepRegC s11 .x29 (BitVec.ofNat 64 2) (CODE_BASE + BitVec.ofNat 64 (4 * 83)) {{ alu := 1 }} := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_ADDI s11 .x29 .x0 2#12 (fetch_at s11 82 (.ADDI .x29 .x0 2#12) hcode11 hpc11 rfl (by decide))
    have h2v : BitVec.signExtend 64 2#12 = BitVec.ofNat 64 2 := rfl
    rw [MachineState.getReg_x0, BitVec.zero_add, h2v, hpc11, pc_inc 82 (by decide)] at hs; exact hs
  rcases h82 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h83 : StepRegC s12 .x29 (if decide (2 < x.bc.toNat) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 84)) {{ alu := 1 }} := by
    apply mk_step_reg hcode12 (by decide)
    have hr1 : s12.getReg .x29 = BitVec.ofNat 64 2 := by rw [hreg12, if_t rfl]
    have hr2 : s12.getReg .x14 = x.bc := by rw [hreg12, if_f (by decide), hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx14_8]
    have hs := step_SLTU s12 .x29 .x29 .x14 (fetch_at s12 83 (.SLTU .x29 .x29 .x14) hcode12 hpc12 rfl (by decide))
    rw [hr1, hr2, hult_nat 2 x.bc (by decide), hpc12, pc_inc 83 (by decide)] at hs; exact hs
  rcases h83 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have h84 : StepRegC s13 .x28 (BitVec.ofNat 64 g2) (CODE_BASE + BitVec.ofNat 64 (4 * 85)) {{ alu := 1 }} := by
    apply mk_step_reg hcode13 (by decide)
    have hs := step_AND s13 .x28 .x28 .x29 (fetch_at s13 84 (.AND .x28 .x28 .x29) hcode13 hpc13 rfl (by decide))
    rw [hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_t rfl, hreg13, if_t rfl, and_bool_word, hpc13, pc_inc 84 (by decide)] at hs
    have hv2 : (if (decide (x.t2 ≤ x.lum) && decide (2 < x.bc.toNat)) then 1#64 else 0#64) = BitVec.ofNat 64 g2 := by
      dsimp [g2]; by_cases ha : x.t2 ≤ x.lum <;> by_cases hb : 2 < x.bc.toNat <;> simp [ha, hb]
    rw [hv2] at hs; exact hs
  rcases h84 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h85 : StepRegC s14 .x19 (BitVec.ofNat 64 (g0 + g1 + g2)) (CODE_BASE + BitVec.ofNat 64 (4 * 86)) {{ alu := 1 }} := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_ADD s14 .x19 .x19 .x28 (fetch_at s14 85 (.ADD .x19 .x19 .x28) hcode14 hpc14 rfl (by decide))
    rw [hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide), hreg11, if_f (by decide),
        hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl,
        hreg14, if_t rfl, hadd_nat, hpc14, pc_inc 85 (by decide)] at hs; exact hs
  rcases h85 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  have hx10_15 : s15.getReg .x10 = IN_BASE := by
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx10_8]
  have hx18_15 : s15.getReg .x18 = I64.ofSignedInt x.lum := by
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx18_8]
  have hx14_15 : s15.getReg .x14 = x.bc := by
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, if_f (by decide), hreg12, if_f (by decide),
        hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide), hx14_8]
  have hmem15_eq : s15.mem = s0.mem := by rw [hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hmem8_eq]
  -- 86..92: th3 -> x19 = rawBand
  have h86 : StepRegC s15 .x28 (I64.ofSignedInt x.t3) (CODE_BASE + BitVec.ofNat 64 (4 * 87)) {{ mem := 1 }} := by
    apply mk_step_reg hcode15 (by decide)
    have hs := step_LD s15 .x28 .x10 192#12 (fetch_at s15 86 (.LD .x28 .x10 192#12) hcode15 hpc15 rfl (by decide))
      (by rw [hx10_15]; exact in_valid_dword 24 (by decide))
    have ha : BitVec.signExtend 64 192#12 = BitVec.ofNat 64 (8 * 24) := rfl
    rw [hx10_15, ha, hmem15_eq, hmemIn 24 (by decide), hpc15, pc_inc 86 (by decide)] at hs; exact hs
  rcases h86 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  have h87 : StepRegC s16 .x28 (if decide (x.lum < x.t3) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 88)) {{ alu := 1 }} := by
    apply mk_step_reg hcode16 (by decide)
    have hr1 : s16.getReg .x18 = I64.ofSignedInt x.lum := by rw [hreg16, if_f (by decide), hx18_15]
    have hr2 : s16.getReg .x28 = I64.ofSignedInt x.t3 := by rw [hreg16, if_t rfl]
    have hs := step_SLT s16 .x28 .x18 .x28 (fetch_at s16 87 (.SLT .x28 .x18 .x28) hcode16 hpc16 rfl (by decide))
    rw [hr1, hr2, ofInt_slt x.lum x.t3 hlumr hv.ht3, hpc16, pc_inc 87 (by decide)] at hs; exact hs
  rcases h87 with ⟨s17, hs17, hpc17, hcode17, hmem17, hcost17, hreg17⟩
  have h88 : StepRegC s17 .x28 (if decide (x.t3 ≤ x.lum) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 89)) {{ alu := 1 }} := by
    apply mk_step_reg hcode17 (by decide)
    have hs := step_XORI s17 .x28 .x28 1#12 (fetch_at s17 88 (.XORI .x28 .x28 1#12) hcode17 hpc17 rfl (by decide))
    rw [hreg17, if_t rfl, xori_one_bool, hge_iff, hpc17, pc_inc 88 (by decide)] at hs; exact hs
  rcases h88 with ⟨s18, hs18, hpc18, hcode18, hmem18, hcost18, hreg18⟩
  have h89 : StepRegC s18 .x29 (BitVec.ofNat 64 3) (CODE_BASE + BitVec.ofNat 64 (4 * 90)) {{ alu := 1 }} := by
    apply mk_step_reg hcode18 (by decide)
    have hs := step_ADDI s18 .x29 .x0 3#12 (fetch_at s18 89 (.ADDI .x29 .x0 3#12) hcode18 hpc18 rfl (by decide))
    have h3v : BitVec.signExtend 64 3#12 = BitVec.ofNat 64 3 := rfl
    rw [MachineState.getReg_x0, BitVec.zero_add, h3v, hpc18, pc_inc 89 (by decide)] at hs; exact hs
  rcases h89 with ⟨s19, hs19, hpc19, hcode19, hmem19, hcost19, hreg19⟩
  have h90 : StepRegC s19 .x29 (if decide (3 < x.bc.toNat) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 91)) {{ alu := 1 }} := by
    apply mk_step_reg hcode19 (by decide)
    have hr1 : s19.getReg .x29 = BitVec.ofNat 64 3 := by rw [hreg19, if_t rfl]
    have hr2 : s19.getReg .x14 = x.bc := by rw [hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide), hreg16, if_f (by decide), hx14_15]
    have hs := step_SLTU s19 .x29 .x29 .x14 (fetch_at s19 90 (.SLTU .x29 .x29 .x14) hcode19 hpc19 rfl (by decide))
    rw [hr1, hr2, hult_nat 3 x.bc (by decide), hpc19, pc_inc 90 (by decide)] at hs; exact hs
  rcases h90 with ⟨s20, hs20, hpc20, hcode20, hmem20, hcost20, hreg20⟩
  have h91 : StepRegC s20 .x28 (BitVec.ofNat 64 g3) (CODE_BASE + BitVec.ofNat 64 (4 * 92)) {{ alu := 1 }} := by
    apply mk_step_reg hcode20 (by decide)
    have hs := step_AND s20 .x28 .x28 .x29 (fetch_at s20 91 (.AND .x28 .x28 .x29) hcode20 hpc20 rfl (by decide))
    rw [hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_t rfl, hreg20, if_t rfl, and_bool_word, hpc20, pc_inc 91 (by decide)] at hs
    have hv3 : (if (decide (x.t3 ≤ x.lum) && decide (3 < x.bc.toNat)) then 1#64 else 0#64) = BitVec.ofNat 64 g3 := by
      dsimp [g3]; by_cases ha : x.t3 ≤ x.lum <;> by_cases hb : 3 < x.bc.toNat <;> simp [ha, hb]
    rw [hv3] at hs; exact hs
  rcases h91 with ⟨s21, hs21, hpc21, hcode21, hmem21, hcost21, hreg21⟩
  have h92 : StepRegC s21 .x19 (BitVec.ofNat 64 x.rawBand) (CODE_BASE + BitVec.ofNat 64 (4 * 93)) {{ alu := 1 }} := by
    apply mk_step_reg hcode21 (by decide)
    have hs := step_ADD s21 .x19 .x19 .x28 (fetch_at s21 92 (.ADD .x19 .x19 .x28) hcode21 hpc21 rfl (by decide))
    rw [hreg21, if_f (by decide), hreg20, if_f (by decide), hreg19, if_f (by decide), hreg18, if_f (by decide),
        hreg17, if_f (by decide), hreg16, if_f (by decide), hreg15, if_t rfl,
        hreg21, if_t rfl, hadd_nat, hpc21, pc_inc 92 (by decide)] at hs; exact hs
  rcases h92 with ⟨s22, hs22, hpc22, hcode22, hmem22, hcost22, hreg22⟩
  -- 93..95: clamp rawBand to clampedBand
  have hrawLe := optics_rawBand_le_bc x hv
  have hbcB := hv.hbc
  have h93 : StepRegC s22 .x28 (if decide (x.rawBand < x.bc.toNat) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 94)) {{ alu := 1 }} := by
    apply mk_step_reg hcode22 (by decide)
    have hr1 : s22.getReg .x19 = BitVec.ofNat 64 x.rawBand := by rw [hreg22, if_t rfl]
    have hr2 : s22.getReg .x14 = x.bc := by
      rw [hreg22, if_f (by decide), hreg21, if_f (by decide), hreg20, if_f (by decide),
          hreg19, if_f (by decide), hreg18, if_f (by decide), hreg17, if_f (by decide), hreg16, if_f (by decide), hx14_15]
    have hs := step_SLTU s22 .x28 .x19 .x14 (fetch_at s22 93 (.SLTU .x28 .x19 .x14) hcode22 hpc22 rfl (by decide))
    rw [hr1, hr2, hult_nat x.rawBand x.bc (by omega), hpc22, pc_inc 93 (by decide)] at hs; exact hs
  rcases h93 with ⟨s23, hs23, hpc23, hcode23, hmem23, hcost23, hreg23⟩
  have h94 : StepRegC s23 .x28 (if decide (x.bc.toNat ≤ x.rawBand) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 95)) {{ alu := 1 }} := by
    apply mk_step_reg hcode23 (by decide)
    have hs := step_XORI s23 .x28 .x28 1#12 (fetch_at s23 94 (.XORI .x28 .x28 1#12) hcode23 hpc23 rfl (by decide))
    have hnot : (!decide (x.rawBand < x.bc.toNat)) = decide (x.bc.toNat ≤ x.rawBand) := by
      by_cases h : x.rawBand < x.bc.toNat <;> simp [h] <;> omega
    rw [hreg23, if_t rfl, xori_one_bool, hnot, hpc23, pc_inc 94 (by decide)] at hs; exact hs
  rcases h94 with ⟨s24, hs24, hpc24, hcode24, hmem24, hcost24, hreg24⟩
  have h95 : StepRegC s24 .x19 (BitVec.ofNat 64 x.clampedBand) (CODE_BASE + BitVec.ofNat 64 (4 * 96)) {{ alu := 1 }} := by
    apply mk_step_reg hcode24 (by decide)
    have hs := step_SUB s24 .x19 .x19 .x28 (fetch_at s24 95 (.SUB .x19 .x19 .x28) hcode24 hpc24 rfl (by decide))
    rw [hreg24, if_f (by decide), hreg23, if_f (by decide), hreg22, if_t rfl, hreg24, if_t rfl, hpc24, pc_inc 95 (by decide)] at hs
    have hsub : BitVec.ofNat 64 x.rawBand - (if decide (x.bc.toNat ≤ x.rawBand) then 1#64 else 0#64) = BitVec.ofNat 64 x.clampedBand := by
      unfold OpticsIn.clampedBand
      by_cases hge : x.bc.toNat ≤ x.rawBand
      · have heq : x.rawBand = x.bc.toNat := by omega
        simp only [hge, decide_true, ↓reduceIte]
        rw [heq]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero]
    rw [hsub] at hs; exact hs
  rcases h95 with ⟨s25, hs25, hpc25, hcode25, hmem25, hcost25, hreg25⟩
  refine ⟨s25,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15
          (stepN_cons hs16 (stepN_cons hs17 (stepN_cons hs18 (stepN_cons hs19 (stepN_cons hs20
          (stepN_cons hs21 (stepN_cons hs22 (stepN_cons hs23 (stepN_cons hs24 (by rw [stepN_one, hs25])))))))))))))))))))))))),
          hpc25, hcode25,
          by rw [hmem25, hmem24, hmem23, hmem22, hmem21, hmem20, hmem19, hmem18, hmem17, hmem16, hmem15_eq],
          ?_, by rw [hreg25, if_t rfl], ?_⟩
  · rw [hcost25, hcost24, hcost23, hcost22, hcost21, hcost20, hcost19, hcost18, hcost17, hcost16,
        hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9, hcost8, hcost7, hcost6,
        hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro r h14 h19 h28 h29
    rw [hreg25, if_f h19, hreg24, if_f h28, hreg23, if_f h28, hreg22, if_f h19, hreg21, if_f h28,
        hreg20, if_f h29, hreg19, if_f h29, hreg18, if_f h28, hreg17, if_f h28, hreg16, if_f h28,
        hreg15, if_f h19, hreg14, if_f h28, hreg13, if_f h29, hreg12, if_f h29, hreg11, if_f h28,
        hreg10, if_f h28, hreg9, if_f h28, hreg8, if_f h19, hreg7, if_f h28, hreg6, if_f h28,
        hreg5, if_f h28, hreg4, if_f h19, hreg3, if_f h28, hreg2, if_f h28, hreg1, if_f h14]

private theorem phase6_hyst (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 96))
    (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx18 : s0.getReg .x18 = I64.ofSignedInt x.lum)
    (hx19 : s0.getReg .x19 = BitVec.ofNat 64 x.clampedBand)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 15 s0 = some s' ∧
      s'.pc = CODE_BASE + BitVec.ofNat 64 (4 * 111) ∧
      s'.code = loadWords CODE_BASE candidateWords ∧
      s'.cost = s0.cost + {{ alu := 10, mem := 5, branch := 0, mulDiv := 0 }} ∧
      s'.getReg .x21 = BitVec.ofNat 64 x.band ∧
      (∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → s'.getReg r = s0.getReg r) ∧
      (∀ k (_hk : k < 39), readDword s'.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k))) ∧
      (∀ j (hj : j < 12), j ≠ 0 → j ≠ 9 → readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = readDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * j))) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 x.band ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 9)) = BitVec.ofNat 64 x.band := by
  have hlumb := optics_lum_bounds x hv
  have hplb := hv.hpl
  have hhystb := hv.hhyst
  have hlumr : I64.inSignedRange x.lum := inSignedRange_of_bounds _ (by omega) (by omega)
  have hplr : I64.inSignedRange x.pl := inSignedRange_of_bounds _ (by omega) (by omega)
  have hdelr : I64.inSignedRange (x.lum - x.pl) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hndelr : I64.inSignedRange (-(x.lum - x.pl)) := inSignedRange_of_bounds _ (by omega) (by omega)
  have habsB : 0 ≤ Int.ofNat (x.lum - x.pl).natAbs ∧ Int.ofNat (x.lum - x.pl).natAbs ≤ 1048576 := by
    cases hd : x.lum - x.pl with
    | ofNat n =>
      dsimp [Int.natAbs]; change 0 ≤ (n : Int) ∧ (n : Int) ≤ 1048576
      have h' : x.lum - x.pl = (n : Int) := hd; omega
    | negSucc n =>
      dsimp [Int.natAbs]; change 0 ≤ ((n + 1 : Nat) : Int) ∧ ((n + 1 : Nat) : Int) ≤ 1048576
      have h' : x.lum - x.pl = -((n + 1 : Nat) : Int) := hd; omega
  have habsr : I64.inSignedRange (Int.ofNat (x.lum - x.pl).natAbs) := inSignedRange_of_bounds _ (by omega) (by omega)
  have hhystr : I64.inSignedRange x.hyst := inSignedRange_of_bounds _ (by omega) (by omega)
  -- 96: LD x20, x10, 0 (prev_band)
  have h96 : StepRegC s0 .x20 x.pb (CODE_BASE + BitVec.ofNat 64 (4 * 97)) {{ mem := 1 }} := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_LD s0 .x20 .x10 0#12 (fetch_at s0 96 (.LD .x20 .x10 0#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10]; exact in_valid_dword 0 (by decide))
    have ha : BitVec.signExtend 64 0#12 = BitVec.ofNat 64 (8 * 0) := rfl
    rw [hx10, ha, hmemIn 0 (by decide), hpc0, pc_inc 96 (by decide)] at hs; exact hs
  rcases h96 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  -- 97: LD x28, x10, 8 (prev_lum)
  have h97 : StepRegC s1 .x28 (I64.ofSignedInt x.pl) (CODE_BASE + BitVec.ofNat 64 (4 * 98)) {{ mem := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_LD s1 .x28 .x10 8#12 (fetch_at s1 97 (.LD .x28 .x10 8#12) hcode1 hpc1 rfl (by decide))
      (by rw [hreg1, if_f (by decide), hx10]; exact in_valid_dword 1 (by decide))
    have ha : BitVec.signExtend 64 8#12 = BitVec.ofNat 64 (8 * 1) := rfl
    rw [hreg1, if_f (by decide), hx10, ha, hmem1, hmemIn 1 (by decide), hpc1, pc_inc 97 (by decide)] at hs; exact hs
  rcases h97 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  -- 98: SUB x28, x18, x28 (delta)
  have h98 : StepRegC s2 .x28 (I64.ofSignedInt (x.lum - x.pl)) (CODE_BASE + BitVec.ofNat 64 (4 * 99)) {{ alu := 1 }} := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_SUB s2 .x28 .x18 .x28 (fetch_at s2 98 (.SUB .x28 .x18 .x28) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx18, hreg2, if_t rfl,
        ofInt_sub _ _ hlumr hplr hdelr, hpc2, pc_inc 98 (by decide)] at hs; exact hs
  rcases h98 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  -- 99..102: abs_delta
  have h99 : StepRegC s3 .x29 (if decide (x.lum - x.pl < 0) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 100)) {{ alu := 1 }} := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_SLT s3 .x29 .x28 .x0 (fetch_at s3 99 (.SLT .x29 .x28 .x0) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_t rfl, MachineState.getReg_x0, ← ofInt_zero,
        ofInt_slt (x.lum - x.pl) 0 hdelr (inSignedRange_of_bounds 0 (by decide) (by decide)), hpc3, pc_inc 99 (by decide)] at hs; exact hs
  rcases h99 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have h100 : StepRegC s4 .x29 (0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64)) (CODE_BASE + BitVec.ofNat 64 (4 * 101)) {{ alu := 1 }} := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_SUB s4 .x29 .x0 .x29 (fetch_at s4 100 (.SUB .x29 .x0 .x29) hcode4 hpc4 rfl (by decide))
    rw [MachineState.getReg_x0, hreg4, if_t rfl, hpc4, pc_inc 100 (by decide)] at hs; exact hs
  rcases h100 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h101 : StepRegC s5 .x28 (I64.ofSignedInt (x.lum - x.pl) ^^^ (0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64))) (CODE_BASE + BitVec.ofNat 64 (4 * 102)) {{ alu := 1 }} := by
    apply mk_step_reg hcode5 (by decide)
    have hr1 : s5.getReg .x28 = I64.ofSignedInt (x.lum - x.pl) := by rw [hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_t rfl]
    have hr2 : s5.getReg .x29 = 0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64) := by rw [hreg5, if_t rfl]
    have hs := step_XOR s5 .x28 .x28 .x29 (fetch_at s5 101 (.XOR .x28 .x28 .x29) hcode5 hpc5 rfl (by decide))
    rw [hr1, hr2, hpc5, pc_inc 101 (by decide)] at hs; exact hs
  rcases h101 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h102 : StepRegC s6 .x28 (I64.ofSignedInt (Int.ofNat (x.lum - x.pl).natAbs)) (CODE_BASE + BitVec.ofNat 64 (4 * 103)) {{ alu := 1 }} := by
    apply mk_step_reg hcode6 (by decide)
    have hr1 : s6.getReg .x28 = I64.ofSignedInt (x.lum - x.pl) ^^^ (0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64)) := by rw [hreg6, if_t rfl]
    have hr2 : s6.getReg .x29 = 0#64 - (if decide (x.lum - x.pl < 0) then 1#64 else 0#64) := by rw [hreg6, if_f (by decide), hreg5, if_t rfl]
    have hs := step_SUB s6 .x28 .x28 .x29 (fetch_at s6 102 (.SUB .x28 .x28 .x29) hcode6 hpc6 rfl (by decide))
    rw [hr1, hr2, abs_mask (x.lum - x.pl) hdelr hndelr, hpc6, pc_inc 102 (by decide)] at hs; exact hs
  rcases h102 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have hx10_7 : s7.getReg .x10 = IN_BASE := by
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10]
  have hmem7_eq : s7.mem = s0.mem := by rw [hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  -- 103..108: LD hyst, SLT, mask, branchless select x21 = band
  have h103 : StepRegC s7 .x29 (I64.ofSignedInt x.hyst) (CODE_BASE + BitVec.ofNat 64 (4 * 104)) {{ mem := 1 }} := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_LD s7 .x29 .x10 304#12 (fetch_at s7 103 (.LD .x29 .x10 304#12) hcode7 hpc7 rfl (by decide))
      (by rw [hx10_7]; exact in_valid_dword 38 (by decide))
    have ha : BitVec.signExtend 64 304#12 = BitVec.ofNat 64 (8 * 38) := rfl
    rw [hx10_7, ha, hmem7_eq, hmemIn 38 (by decide), hpc7, pc_inc 103 (by decide)] at hs; exact hs
  rcases h103 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h104 : StepRegC s8 .x28 (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) then 1#64 else 0#64) (CODE_BASE + BitVec.ofNat 64 (4 * 105)) {{ alu := 1 }} := by
    apply mk_step_reg hcode8 (by decide)
    have hr1 : s8.getReg .x28 = I64.ofSignedInt (Int.ofNat (x.lum - x.pl).natAbs) := by rw [hreg8, if_f (by decide), hreg7, if_t rfl]
    have hr2 : s8.getReg .x29 = I64.ofSignedInt x.hyst := by rw [hreg8, if_t rfl]
    have hs := step_SLT s8 .x28 .x28 .x29 (fetch_at s8 104 (.SLT .x28 .x28 .x29) hcode8 hpc8 rfl (by decide))
    rw [hr1, hr2, ofInt_slt _ _ habsr hhystr, hpc8, pc_inc 104 (by decide)] at hs; exact hs
  rcases h104 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h105 : StepRegC s9 .x28 (0#64 - (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) then 1#64 else 0#64)) (CODE_BASE + BitVec.ofNat 64 (4 * 106)) {{ alu := 1 }} := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_SUB s9 .x28 .x0 .x28 (fetch_at s9 105 (.SUB .x28 .x0 .x28) hcode9 hpc9 rfl (by decide))
    rw [MachineState.getReg_x0, hreg9, if_t rfl, hpc9, pc_inc 105 (by decide)] at hs; exact hs
  rcases h105 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have hx19_10 : s10.getReg .x19 = BitVec.ofNat 64 x.clampedBand := by
    rw [hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide),
        hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide),
        hreg2, if_f (by decide), hreg1, if_f (by decide), hx19]
  have hx20_10 : s10.getReg .x20 = x.pb := by
    rw [hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_f (by decide),
        hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide), hreg3, if_f (by decide),
        hreg2, if_f (by decide), hreg1, if_t rfl]
  have h106 : StepRegC s10 .x21 (x.pb ^^^ BitVec.ofNat 64 x.clampedBand) (CODE_BASE + BitVec.ofNat 64 (4 * 107)) {{ alu := 1 }} := by
    apply mk_step_reg hcode10 (by decide)
    have hs := step_XOR s10 .x21 .x20 .x19 (fetch_at s10 106 (.XOR .x21 .x20 .x19) hcode10 hpc10 rfl (by decide))
    rw [hx20_10, hx19_10, hpc10, pc_inc 106 (by decide)] at hs; exact hs
  rcases h106 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h107 : StepRegC s11 .x21 ((x.pb ^^^ BitVec.ofNat 64 x.clampedBand) &&& (0#64 - (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) then 1#64 else 0#64)))
      (CODE_BASE + BitVec.ofNat 64 (4 * 108)) {{ alu := 1 }} := by
    apply mk_step_reg hcode11 (by decide)
    have hs := step_AND s11 .x21 .x21 .x28 (fetch_at s11 107 (.AND .x21 .x21 .x28) hcode11 hpc11 rfl (by decide))
    rw [hreg11, if_t rfl, hreg11, if_f (by decide), hreg10, if_t rfl, hpc11, pc_inc 107 (by decide)] at hs; exact hs
  rcases h107 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h108 : StepRegC s12 .x21 (BitVec.ofNat 64 x.band) (CODE_BASE + BitVec.ofNat 64 (4 * 109)) {{ alu := 1 }} := by
    apply mk_step_reg hcode12 (by decide)
    have hs := step_XOR s12 .x21 .x19 .x21 (fetch_at s12 108 (.XOR .x21 .x19 .x21) hcode12 hpc12 rfl (by decide))
    rw [hreg12, if_f (by decide), hreg11, if_f (by decide), hx19_10, hreg12, if_t rfl,
        select_mask x.pb (BitVec.ofNat 64 x.clampedBand), hpc12, pc_inc 108 (by decide)] at hs
    have hpbEq : BitVec.ofNat 64 x.pb.toNat = x.pb := by simp
    have hbandEq : (if decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst) = true then x.pb else BitVec.ofNat 64 x.clampedBand) =
        BitVec.ofNat 64 x.band := by
      unfold OpticsIn.band
      by_cases hk : Int.ofNat (x.lum - x.pl).natAbs < x.hyst
      · simp only [hk, decide_true, ↓reduceIte, hpbEq]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hbandEq] at hs; exact hs
  rcases h108 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  have hpres13 : ∀ r, r ≠ .x20 → r ≠ .x21 → r ≠ .x28 → r ≠ .x29 → s13.getReg r = s0.getReg r := by
    intro r h20 h21 h28 h29
    rw [hreg13, if_f h21, hreg12, if_f h21, hreg11, if_f h21, hreg10, if_f h28, hreg9, if_f h28,
        hreg8, if_f h29, hreg7, if_f h28, hreg6, if_f h28, hreg5, if_f h29, hreg4, if_f h29,
        hreg3, if_f h28, hreg2, if_f h28, hreg1, if_f h20]
  have hmem13_eq : s13.mem = s0.mem := by rw [hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7_eq]
  have hx16_13 : s13.getReg .x16 = OUT_BASE := by rw [hpres13 .x16 (by decide) (by decide) (by decide) (by decide), hx16]
  -- 109..110: SD OUT+0, OUT+72
  have h109 : StepMemC s13 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) (BitVec.ofNat 64 x.band))
      (CODE_BASE + BitVec.ofNat 64 (4 * 110)) {{ mem := 1 }} := by
    apply mk_step_mem hcode13
    have hs := step_SD s13 .x16 .x21 0#12 (fetch_at s13 109 (.SD .x16 .x21 0#12) hcode13 hpc13 rfl (by decide))
      (by rw [hx16_13]; exact out_valid_dword 0 (by decide))
    have ha : BitVec.signExtend 64 0#12 = BitVec.ofNat 64 (8 * 0) := rfl
    rw [hx16_13, ha, hreg13, if_t rfl, hmem13_eq, hpc13, pc_inc 109 (by decide)] at hs; exact hs
  rcases h109 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h110 : StepMemC s14 (writeDword s14.mem (OUT_BASE + BitVec.ofNat 64 (8 * 9)) (BitVec.ofNat 64 x.band))
      (CODE_BASE + BitVec.ofNat 64 (4 * 111)) {{ mem := 1 }} := by
    apply mk_step_mem hcode14
    have hs := step_SD s14 .x16 .x21 72#12 (fetch_at s14 110 (.SD .x16 .x21 72#12) hcode14 hpc14 rfl (by decide))
      (by rw [hreg14, hx16_13]; exact out_valid_dword 9 (by decide))
    have ha : BitVec.signExtend 64 72#12 = BitVec.ofNat 64 (8 * 9) := rfl
    rw [hreg14, hx16_13, ha, hreg14, hreg13, if_t rfl, hpc14, pc_inc 110 (by decide)] at hs; exact hs
  rcases h110 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  refine ⟨s15,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (by rw [stepN_one, hs15])))))))))))))),
          hpc15, hcode15, ?_, by rw [hreg15, hreg14, hreg13, if_t rfl],
          fun r h20 h21 h28 h29 => by rw [hreg15, hreg14, hpres13 r h20 h21 h28 h29],
          ?_, ?_, ?_, ?_⟩
  · rw [hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9, hcost8, hcost7, hcost6,
        hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro k _hk
    rw [hmem15, readDword_writeDword_disj _ _ _ _ (out_in_disj 9 k (by decide) _hk),
        hmem14, readDword_writeDword_disj _ _ _ _ (out_in_disj 0 k (by decide) _hk)]
  · intro j hj h0 h9
    rw [hmem15, readDword_writeDword_disj _ _ _ _ (out_out_disj 9 j (by decide) hj h9.symm),
        hmem14, readDword_writeDword_disj _ _ _ _ (out_out_disj 0 j (by decide) hj h0.symm)]
  · rw [hmem15, readDword_writeDword_disj _ _ _ _ (out_out_disj 9 0 (by decide) (by decide) (by decide)),
        hmem14, readDword_writeDword_same]
  · rw [hmem15, readDword_writeDword_same]

private theorem phase7_pixel_ret (x : OpticsIn) (hv : x.Valid) (s0 : MachineState)
    (hcode0 : s0.code = loadWords CODE_BASE candidateWords)
    (hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 111))
    (hx1 : s0.getReg .x1 = HALT_ADDR) (hx10 : s0.getReg .x10 = IN_BASE) (hx16 : s0.getReg .x16 = OUT_BASE)
    (hx17 : s0.getReg .x17 = (0#64 - (if (!x.isSil) then 1#64 else 0#64)))
    (hx21 : s0.getReg .x21 = BitVec.ofNat 64 x.band)
    (hmemIn : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk)) :
    ∃ s',
      stepN 19 s0 = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost = s0.cost + {{ alu := 10, mem := 8, branch := 1, mulDiv := 0 }} ∧
      s'.getReg .x12 = 0#64 ∧
      (∀ j (hj : j < 12), j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 8 →
        readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * j)) = readDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * j))) ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = x.fi + 1#64 ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)) = I64.ofSignedInt x.pixR ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7)) = I64.ofSignedInt x.pixG ∧
      readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 8)) = I64.ofSignedInt x.pixB := by
  have hblt := (optics_band_lt x hv).2
  -- 111..114: addr = IN_BASE + 24 * band
  have h111 : StepRegC s0 .x28 (BitVec.ofNat 64 (16 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 112)) {{ alu := 1 }} := by
    apply mk_step_reg hcode0 (by decide)
    have hs := step_SLLI s0 .x28 .x21 4#6 (fetch_at s0 111 (.SLLI .x28 .x21 4#6) hcode0 hpc0 rfl (by decide))
    rw [hx21, hpc0, pc_inc 111 (by decide)] at hs
    have hv1 : BitVec.ofNat 64 x.band <<< (4#6 : BitVec 6).toNat = BitVec.ofNat 64 (16 * x.band) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have hsh : (2 ^ (4 % 2 ^ 6) : Nat) = 16 := rfl
      rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv1] at hs; exact hs
  rcases h111 with ⟨s1, hs1, hpc1, hcode1, hmem1, hcost1, hreg1⟩
  have h112 : StepRegC s1 .x29 (BitVec.ofNat 64 (8 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 113)) {{ alu := 1 }} := by
    apply mk_step_reg hcode1 (by decide)
    have hs := step_SLLI s1 .x29 .x21 3#6 (fetch_at s1 112 (.SLLI .x29 .x21 3#6) hcode1 hpc1 rfl (by decide))
    rw [hreg1, if_f (by decide), hx21, hpc1, pc_inc 112 (by decide)] at hs
    have hv1 : BitVec.ofNat 64 x.band <<< (3#6 : BitVec 6).toNat = BitVec.ofNat 64 (8 * x.band) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      have hsh : (2 ^ (3 % 2 ^ 6) : Nat) = 8 := rfl
      rw [hsh, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hv1] at hs; exact hs
  rcases h112 with ⟨s2, hs2, hpc2, hcode2, hmem2, hcost2, hreg2⟩
  have h113 : StepRegC s2 .x28 (BitVec.ofNat 64 (24 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 114)) {{ alu := 1 }} := by
    apply mk_step_reg hcode2 (by decide)
    have hs := step_ADD s2 .x28 .x28 .x29 (fetch_at s2 113 (.ADD .x28 .x28 .x29) hcode2 hpc2 rfl (by decide))
    rw [hreg2, if_f (by decide), hreg1, if_t rfl, hreg2, if_t rfl, hpc2, pc_inc 113 (by decide)] at hs
    have hv1 : BitVec.ofNat 64 (16 * x.band) + BitVec.ofNat 64 (8 * x.band) = BitVec.ofNat 64 (24 * x.band) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hv1] at hs; exact hs
  rcases h113 with ⟨s3, hs3, hpc3, hcode3, hmem3, hcost3, hreg3⟩
  have h114 : StepRegC s3 .x28 (IN_BASE + BitVec.ofNat 64 (24 * x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 115)) {{ alu := 1 }} := by
    apply mk_step_reg hcode3 (by decide)
    have hs := step_ADD s3 .x28 .x10 .x28 (fetch_at s3 114 (.ADD .x28 .x10 .x28) hcode3 hpc3 rfl (by decide))
    rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10, hreg3, if_t rfl, hpc3, pc_inc 114 (by decide)] at hs; exact hs
  rcases h114 with ⟨s4, hs4, hpc4, hcode4, hmem4, hcost4, hreg4⟩
  have hpalAddr : ∀ c (imm : BitVec 12), c < 3 → imm.toNat = 200 + 8 * c →
      IN_BASE + BitVec.ofNat 64 (24 * x.band) + BitVec.signExtend 64 imm =
      IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + c)) := by
    intro c imm hc himm
    have hs : BitVec.signExtend 64 imm = BitVec.ofNat 64 (200 + 8 * c) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend, show min 64 12 = 12 by rfl]
      have h1 : imm.toInt = (200 + 8 * c : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have h2 : (BitVec.ofNat 64 (200 + 8 * c)).toInt = (200 + 8 * c : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]; split <;> omega
      rw [h1, h2]
      unfold Int.bmod; dsimp only
      have : ((200 + 8 * c : Nat) : Int) % ((2 ^ 12 : Nat) : Int) = (200 + 8 * c : Int) := by
        have hlt : (200 + 8 * c : Int) < ((2 ^ 12 : Nat) : Int) := by omega
        have hge : 0 ≤ (200 + 8 * c : Int) := by omega
        have heq : ((200 + 8 * c : Nat) : Int) = (200 + 8 * c : Int) := by omega
        rw [heq]; exact Int.emod_eq_of_lt hge hlt
      have heq2 : ((200 + 8 * c : Nat) : Int) = (200 + 8 * c : Int) := by omega
      rw [heq2] at this
      rw [this]; split <;> omega
    rw [hs, BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpalRd : readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + 0))) = I64.ofSignedInt (x.palR x.band) ∧
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + 1))) = I64.ofSignedInt (x.palG x.band) ∧
      readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * (25 + 3 * x.band + 2))) = I64.ofSignedInt (x.palB x.band) := by
    have hb : x.band = 0 ∨ x.band = 1 ∨ x.band = 2 ∨ x.band = 3 := by omega
    rcases hb with h | h | h | h <;> rw [h]
    · exact ⟨hmemIn 25 (by decide), hmemIn 26 (by decide), hmemIn 27 (by decide)⟩
    · exact ⟨hmemIn 28 (by decide), hmemIn 29 (by decide), hmemIn 30 (by decide)⟩
    · exact ⟨hmemIn 31 (by decide), hmemIn 32 (by decide), hmemIn 33 (by decide)⟩
    · exact ⟨hmemIn 34 (by decide), hmemIn 35 (by decide), hmemIn 36 (by decide)⟩
  have hmem4_eq : s4.mem = s0.mem := by rw [hmem4, hmem3, hmem2, hmem1]
  -- 115..117: LD pal[band].(r,g,b)
  have h115 : StepRegC s4 .x5 (I64.ofSignedInt (x.palR x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 116)) {{ mem := 1 }} := by
    apply mk_step_reg hcode4 (by decide)
    have hs := step_LD s4 .x5 .x28 200#12 (fetch_at s4 115 (.LD .x5 .x28 200#12) hcode4 hpc4 rfl (by decide))
      (by rw [hreg4, if_t rfl, hpalAddr 0 200#12 (by decide) rfl]; exact in_valid_dword (25 + 3 * x.band + 0) (by omega))
    rw [hreg4, if_t rfl, hpalAddr 0 200#12 (by decide) rfl, hmem4_eq, hpalRd.1, hpc4, pc_inc 115 (by decide)] at hs; exact hs
  rcases h115 with ⟨s5, hs5, hpc5, hcode5, hmem5, hcost5, hreg5⟩
  have h116 : StepRegC s5 .x6 (I64.ofSignedInt (x.palG x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 117)) {{ mem := 1 }} := by
    apply mk_step_reg hcode5 (by decide)
    have hs := step_LD s5 .x6 .x28 208#12 (fetch_at s5 116 (.LD .x6 .x28 208#12) hcode5 hpc5 rfl (by decide))
      (by rw [hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 1 208#12 (by decide) rfl]; exact in_valid_dword (25 + 3 * x.band + 1) (by omega))
    rw [hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 1 208#12 (by decide) rfl, hmem5, hmem4_eq, hpalRd.2.1, hpc5, pc_inc 116 (by decide)] at hs; exact hs
  rcases h116 with ⟨s6, hs6, hpc6, hcode6, hmem6, hcost6, hreg6⟩
  have h117 : StepRegC s6 .x7 (I64.ofSignedInt (x.palB x.band)) (CODE_BASE + BitVec.ofNat 64 (4 * 118)) {{ mem := 1 }} := by
    apply mk_step_reg hcode6 (by decide)
    have hs := step_LD s6 .x7 .x28 216#12 (fetch_at s6 117 (.LD .x7 .x28 216#12) hcode6 hpc6 rfl (by decide))
      (by rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 2 216#12 (by decide) rfl]; exact in_valid_dword (25 + 3 * x.band + 2) (by omega))
    rw [hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_t rfl, hpalAddr 2 216#12 (by decide) rfl, hmem6, hmem5, hmem4_eq, hpalRd.2.2, hpc6, pc_inc 117 (by decide)] at hs; exact hs
  rcases h117 with ⟨s7, hs7, hpc7, hcode7, hmem7, hcost7, hreg7⟩
  have hx17_7 : s7.getReg .x17 = 0#64 - (if (!x.isSil) then 1#64 else 0#64) := by
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_f (by decide), hreg4, if_f (by decide),
        hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx17]
  have hpixEq : ∀ v : Int, (if (!x.isSil) = true then I64.ofSignedInt v else 0#64) = I64.ofSignedInt (if x.isSil then 0 else v) := by
    intro v; cases x.isSil <;> rfl
  -- 118..120: AND with mask_not_sil
  have h118 : StepRegC s7 .x5 (I64.ofSignedInt x.pixR) (CODE_BASE + BitVec.ofNat 64 (4 * 119)) {{ alu := 1 }} := by
    apply mk_step_reg hcode7 (by decide)
    have hs := step_AND s7 .x5 .x5 .x17 (fetch_at s7 118 (.AND .x5 .x5 .x17) hcode7 hpc7 rfl (by decide))
    rw [hreg7, if_f (by decide), hreg6, if_f (by decide), hreg5, if_t rfl, hx17_7, and_not_sil_mask, hpixEq, hpc7, pc_inc 118 (by decide)] at hs; exact hs
  rcases h118 with ⟨s8, hs8, hpc8, hcode8, hmem8, hcost8, hreg8⟩
  have h119 : StepRegC s8 .x6 (I64.ofSignedInt x.pixG) (CODE_BASE + BitVec.ofNat 64 (4 * 120)) {{ alu := 1 }} := by
    apply mk_step_reg hcode8 (by decide)
    have hs := step_AND s8 .x6 .x6 .x17 (fetch_at s8 119 (.AND .x6 .x6 .x17) hcode8 hpc8 rfl (by decide))
    rw [hreg8, if_f (by decide), hreg7, if_f (by decide), hreg6, if_t rfl, hreg8, if_f (by decide), hx17_7, and_not_sil_mask, hpixEq, hpc8, pc_inc 119 (by decide)] at hs; exact hs
  rcases h119 with ⟨s9, hs9, hpc9, hcode9, hmem9, hcost9, hreg9⟩
  have h120 : StepRegC s9 .x7 (I64.ofSignedInt x.pixB) (CODE_BASE + BitVec.ofNat 64 (4 * 121)) {{ alu := 1 }} := by
    apply mk_step_reg hcode9 (by decide)
    have hs := step_AND s9 .x7 .x7 .x17 (fetch_at s9 120 (.AND .x7 .x7 .x17) hcode9 hpc9 rfl (by decide))
    rw [hreg9, if_f (by decide), hreg8, if_f (by decide), hreg7, if_t rfl, hreg9, if_f (by decide), hreg8, if_f (by decide), hx17_7, and_not_sil_mask, hpixEq, hpc9, pc_inc 120 (by decide)] at hs; exact hs
  rcases h120 with ⟨s10, hs10, hpc10, hcode10, hmem10, hcost10, hreg10⟩
  have hpres10 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → s10.getReg r = s0.getReg r := by
    intro r h28 h29 h5 h6 h7
    rw [hreg10, if_f h7, hreg9, if_f h6, hreg8, if_f h5, hreg7, if_f h7, hreg6, if_f h6,
        hreg5, if_f h5, hreg4, if_f h28, hreg3, if_f h28, hreg2, if_f h29, hreg1, if_f h28]
  have hmem10_eq : s10.mem = s0.mem := by rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4_eq]
  have hx16_10 : s10.getReg .x16 = OUT_BASE := by rw [hpres10 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16]
  have hx10_10 : s10.getReg .x10 = IN_BASE := by rw [hpres10 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10]
  have hx1_10 : s10.getReg .x1 = HALT_ADDR := by rw [hpres10 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1]
  -- 121..123: SD OUT+48, 56, 64
  have h121 : StepMemC s10 (writeDword s0.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)) (I64.ofSignedInt x.pixR))
      (CODE_BASE + BitVec.ofNat 64 (4 * 122)) {{ mem := 1 }} := by
    apply mk_step_mem hcode10
    have hs := step_SD s10 .x16 .x5 48#12 (fetch_at s10 121 (.SD .x16 .x5 48#12) hcode10 hpc10 rfl (by decide))
      (by rw [hx16_10]; exact out_valid_dword 6 (by decide))
    have ha : BitVec.signExtend 64 48#12 = BitVec.ofNat 64 (8 * 6) := rfl
    rw [hx16_10, ha, hreg10, if_f (by decide), hreg9, if_f (by decide), hreg8, if_t rfl, hmem10_eq, hpc10, pc_inc 121 (by decide)] at hs; exact hs
  rcases h121 with ⟨s11, hs11, hpc11, hcode11, hmem11, hcost11, hreg11⟩
  have h122 : StepMemC s11 (writeDword s11.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7)) (I64.ofSignedInt x.pixG))
      (CODE_BASE + BitVec.ofNat 64 (4 * 123)) {{ mem := 1 }} := by
    apply mk_step_mem hcode11
    have hs := step_SD s11 .x16 .x6 56#12 (fetch_at s11 122 (.SD .x16 .x6 56#12) hcode11 hpc11 rfl (by decide))
      (by rw [hreg11, hx16_10]; exact out_valid_dword 7 (by decide))
    have ha : BitVec.signExtend 64 56#12 = BitVec.ofNat 64 (8 * 7) := rfl
    rw [hreg11, hx16_10, ha, hreg11, hreg10, if_f (by decide), hreg9, if_t rfl, hpc11, pc_inc 122 (by decide)] at hs; exact hs
  rcases h122 with ⟨s12, hs12, hpc12, hcode12, hmem12, hcost12, hreg12⟩
  have h123 : StepMemC s12 (writeDword s12.mem (OUT_BASE + BitVec.ofNat 64 (8 * 8)) (I64.ofSignedInt x.pixB))
      (CODE_BASE + BitVec.ofNat 64 (4 * 124)) {{ mem := 1 }} := by
    apply mk_step_mem hcode12
    have hs := step_SD s12 .x16 .x7 64#12 (fetch_at s12 123 (.SD .x16 .x7 64#12) hcode12 hpc12 rfl (by decide))
      (by rw [hreg12, hreg11, hx16_10]; exact out_valid_dword 8 (by decide))
    have ha : BitVec.signExtend 64 64#12 = BitVec.ofNat 64 (8 * 8) := rfl
    rw [hreg12, hreg11, hx16_10, ha, hreg12, hreg11, hreg10, if_t rfl, hpc12, pc_inc 123 (by decide)] at hs; exact hs
  rcases h123 with ⟨s13, hs13, hpc13, hcode13, hmem13, hcost13, hreg13⟩
  -- 124..126: LD frame_index, ADDI +1, SD OUT+16
  have h124 : StepRegC s13 .x28 x.fi (CODE_BASE + BitVec.ofNat 64 (4 * 125)) {{ mem := 1 }} := by
    apply mk_step_reg hcode13 (by decide)
    have hs := step_LD s13 .x28 .x10 16#12 (fetch_at s13 124 (.LD .x28 .x10 16#12) hcode13 hpc13 rfl (by decide))
      (by rw [hreg13, hreg12, hreg11, hx10_10]; exact in_valid_dword 2 (by decide))
    have ha : BitVec.signExtend 64 16#12 = BitVec.ofNat 64 (8 * 2) := rfl
    rw [hreg13, hreg12, hreg11, hx10_10, ha, hmem13, readDword_writeDword_disj _ _ _ _ (out_in_disj 8 2 (by decide) (by decide)),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_in_disj 7 2 (by decide) (by decide)),
        hmem11, readDword_writeDword_disj _ _ _ _ (out_in_disj 6 2 (by decide) (by decide)),
        hmemIn 2 (by decide), hpc13, pc_inc 124 (by decide)] at hs; exact hs
  rcases h124 with ⟨s14, hs14, hpc14, hcode14, hmem14, hcost14, hreg14⟩
  have h125 : StepRegC s14 .x28 (x.fi + 1#64) (CODE_BASE + BitVec.ofNat 64 (4 * 126)) {{ alu := 1 }} := by
    apply mk_step_reg hcode14 (by decide)
    have hs := step_ADDI s14 .x28 .x28 1#12 (fetch_at s14 125 (.ADDI .x28 .x28 1#12) hcode14 hpc14 rfl (by decide))
    have h1v : BitVec.signExtend 64 1#12 = 1#64 := rfl
    rw [hreg14, if_t rfl, h1v, hpc14, pc_inc 125 (by decide)] at hs; exact hs
  rcases h125 with ⟨s15, hs15, hpc15, hcode15, hmem15, hcost15, hreg15⟩
  have h126 : StepMemC s15 (writeDword s15.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (x.fi + 1#64))
      (CODE_BASE + BitVec.ofNat 64 (4 * 127)) {{ mem := 1 }} := by
    apply mk_step_mem hcode15
    have hs := step_SD s15 .x16 .x28 16#12 (fetch_at s15 126 (.SD .x16 .x28 16#12) hcode15 hpc15 rfl (by decide))
      (by rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, hreg12, hreg11, hx16_10]; exact out_valid_dword 2 (by decide))
    have ha : BitVec.signExtend 64 16#12 = BitVec.ofNat 64 (8 * 2) := rfl
    rw [hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, hreg12, hreg11, hx16_10, ha, hreg15, if_t rfl, hpc15, pc_inc 126 (by decide)] at hs; exact hs
  rcases h126 with ⟨s16, hs16, hpc16, hcode16, hmem16, hcost16, hreg16⟩
  -- 127..129: ADDI x10, x0, 0; ADDI x12, x0, 0; JALR x0, x1, 0
  have h127 : StepRegC s16 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 128)) {{ alu := 1 }} := by
    apply mk_step_reg hcode16 (by decide)
    have hs := step_ADDI s16 .x10 .x0 0#12 (fetch_at s16 127 (.ADDI .x10 .x0 0#12) hcode16 hpc16 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc16, pc_inc 127 (by decide)] at hs; exact hs
  rcases h127 with ⟨s17, hs17, hpc17, hcode17, hmem17, hcost17, hreg17⟩
  have h128 : StepRegC s17 .x12 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 129)) {{ alu := 1 }} := by
    apply mk_step_reg hcode17 (by decide)
    have hs := step_ADDI s17 .x12 .x0 0#12 (fetch_at s17 128 (.ADDI .x12 .x0 0#12) hcode17 hpc17 rfl (by decide))
    rw [MachineState.getReg_x0, BitVec.zero_add, hpc17, pc_inc 128 (by decide)] at hs; exact hs
  rcases h128 with ⟨s18, hs18, hpc18, hcode18, hmem18, hcost18, hreg18⟩
  have hx1_18 : s18.getReg .x1 = HALT_ADDR := by
    rw [hreg18, if_f (by decide), hreg17, if_f (by decide), hreg16, hreg15, if_f (by decide), hreg14, if_f (by decide), hreg13, hreg12, hreg11, hx1_10]
  have h129 : StepPCC s18 HALT_ADDR {{ branch := 1 }} := by
    apply mk_step_pc hcode18
    have hs := step_JALR s18 .x0 .x1 0#12 (fetch_at s18 129 (.JALR .x0 .x1 0#12) hcode18 hpc18 rfl (by decide))
      (by rw [hx1_18]; decide)
    rw [hx1_18, MachineState.setReg_x0] at hs
    have htgt : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [htgt] at hs; exact hs
  rcases h129 with ⟨s19, hs19, hpc19, _, hmem19, hcost19, hreg19⟩
  have hmem19_eq : s19.mem = writeDword s13.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) (x.fi + 1#64) := by
    rw [hmem19, hmem18, hmem17, hmem16, hmem15, hmem14]
  refine ⟨s19,
          stepN_cons hs1 (stepN_cons hs2 (stepN_cons hs3 (stepN_cons hs4 (stepN_cons hs5
          (stepN_cons hs6 (stepN_cons hs7 (stepN_cons hs8 (stepN_cons hs9 (stepN_cons hs10
          (stepN_cons hs11 (stepN_cons hs12 (stepN_cons hs13 (stepN_cons hs14 (stepN_cons hs15
          (stepN_cons hs16 (stepN_cons hs17 (stepN_cons hs18 (by rw [stepN_one, hs19])))))))))))))))))),
          hpc19, ?_, (by rw [hreg19, hreg18, if_t rfl]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcost19, hcost18, hcost17, hcost16, hcost15, hcost14, hcost13, hcost12, hcost11, hcost10, hcost9,
        hcost8, hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1]
    have hca : ∀ a b : CostVec, a + b = ⟨a.alu + b.alu, a.mem + b.mem, a.branch + b.branch, a.mulDiv + b.mulDiv⟩ := fun _ _ => rfl
    simp only [hca]; try (congr 1 <;> omega)
  · intro j hj h2 h6 h7 h8
    rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 j (by decide) hj h2.symm),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 8 j (by decide) hj h8.symm),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_out_disj 7 j (by decide) hj h7.symm),
        hmem11, readDword_writeDword_disj _ _ _ _ (out_out_disj 6 j (by decide) hj h6.symm)]
  · rw [hmem19_eq, readDword_writeDword_same]
  · rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 6 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 8 6 (by decide) (by decide) (by decide)),
        hmem12, readDword_writeDword_disj _ _ _ _ (out_out_disj 7 6 (by decide) (by decide) (by decide)),
        hmem11, readDword_writeDword_same]
  · rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 7 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_disj _ _ _ _ (out_out_disj 8 7 (by decide) (by decide) (by decide)),
        hmem12, readDword_writeDword_same]
  · rw [hmem19_eq, readDword_writeDword_disj _ _ _ _ (out_out_disj 2 8 (by decide) (by decide) (by decide)),
        hmem13, readDword_writeDword_same]

/-! ## 4. Output Decoding (`decodeExtStreamOut`) & Full RV64IM Execution -/

private theorem decMem_u64_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) .u64 off =
      some (.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) := by
  unfold decodeExtValFromMemAux
  have h1 : decide (off < EXT_STREAM_OUT_MAX_WORDS) = true := decide_eq_true hoff
  change (if true && decide (off < EXT_STREAM_OUT_MAX_WORDS) then
    some (ExtVal.u64 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))), off + 1) else none) = _
  rw [h1]; rfl

private theorem decMem_fixed65536_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) (.fixed 65536) off =
      some (.fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)))), off + 1) := by
  unfold decodeExtValFromMemAux
  have h1 : decide (off < EXT_STREAM_OUT_MAX_WORDS) = true := decide_eq_true hoff
  change (if true && decide (off < EXT_STREAM_OUT_MAX_WORDS) && true then
    some (ExtVal.fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off)))), off + 1) else none) = _
  rw [h1]; rfl

private theorem decMem_realEps_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off + 2 ≤ EXT_STREAM_OUT_MAX_WORDS)
    (hden : 0 < (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) (.realEps 1 256) off =
      some (.rat (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))
                 (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat, off + 2) := by
  unfold decodeExtValFromMemAux
  have h1 : decide (off + 2 ≤ EXT_STREAM_OUT_MAX_WORDS) = true := decide_eq_true hoff
  have h2 : decide (0 < (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat) = true :=
    decide_eq_true hden
  change (if true && decide (off + 2 ≤ EXT_STREAM_OUT_MAX_WORDS) then
    if true && decide (0 < (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat) then
      some (ExtVal.rat (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))
                      (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))).toNat, off + 2)
    else none else none) = _
  rw [h1, h2]; rfl

private theorem decMem_rgb_gen (fuel : Nat) (m : Word → BitVec 8) (off : Nat)
    (hoff : off + 2 < EXT_STREAM_OUT_MAX_WORDS) :
    decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 2) (.named "SpectrumRGB") off =
      some (rgbVal (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))
                   (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))))
                   (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 2))))),
            off + 3) := by
  change decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS ((fuel + 1) + 1) (.named "SpectrumRGB") off = _
  unfold decodeExtValFromMemAux
  dsimp only [rgbVal]
  have d1 := decMem_fixed65536_gen fuel m off (by omega)
  have d2 := decMem_fixed65536_gen fuel m (off + 1) (by omega)
  have d3 := decMem_fixed65536_gen fuel m (off + 2) (by omega)
  change Option.map (fun (p : List (String × ExtVal) × Nat) => (ExtVal.structVal "SpectrumRGB" p.1, p.2)) _ = _
  apply Option.map_eq_some_iff.mpr
  refine ⟨([("r", .fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * off))))),
            ("g", .fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 1)))))),
            ("b", .fixed 65536 (I64.toSignedInt (readDword m (OUT_BASE + BitVec.ofNat 64 (8 * (off + 2))))))],
           off + 3), ?_, rfl⟩
  generalize decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE m EXT_STREAM_OUT_MAX_WORDS (fuel + 1) = f at d1 d2 d3 ⊢
  revert f d1 d2 d3
  refine (fun h => h) (by
    intro f d1 d2 d3
    conv => lhs; whnf
    rw [d1]; dsimp only
    split
    next heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      split at heq
      next heq2 =>
        conv at heq2 => lhs; whnf
        rw [d3] at heq2; dsimp only at heq2
        cases heq2
      next _ _ heq2 => cases heq
    next fvs1 fin1 heq =>
      conv at heq => lhs; whnf
      rw [d2] at heq; dsimp only at heq
      split at heq
      next heq2 =>
        conv at heq2 => lhs; whnf
        rw [d3] at heq2; dsimp only at heq2
        cases heq2
      next fvs2 fin2 heq2 =>
        conv at heq2 => lhs; whnf
        rw [d3] at heq2; dsimp only at heq2
        cases heq2; cases heq
        rfl)

private theorem decodeV3ValsFromMem_cons (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (maxW : Nat) (ty : ExtType) (rest : List ExtType) (off off1 off2 : Nat)
    (v : ExtVal) (vs : List ExtVal)
    (h1 : decodeExtValFromMemAux structs enums base m maxW EXT_TYPE_FUEL ty off = some (v, off1))
    (h2 : decodeExtValsFromMem structs enums base m rest off1 maxW = some (vs, off2)) :
    decodeExtValsFromMem structs enums base m (ty :: rest) off maxW = some (v :: vs, off2) := by
  unfold decodeExtValsFromMem at h2 ⊢
  unfold decodeExtValsFromMem.go
  rw [h1]; dsimp only; rw [h2]

private theorem decodeV3ValsFromMem_nil (structs : List ExtStructDecl) (enums : List ExtEnumDecl)
    (base : Word) (m : Word → BitVec 8) (maxW : Nat) (off : Nat) :
    decodeExtValsFromMem structs enums base m [] off maxW = some ([], off) := rfl

private theorem decodeV3StreamOut_eq (d : ExtStreamSpec) (s' : MachineState)
    (postSt outs : List ExtVal) (n1 n2 : Nat)
    (h1 : decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (d.states.map (·.ty)) 0 EXT_STREAM_OUT_MAX_WORDS = some (postSt, n1))
    (h2 : decodeExtValsFromMem d.structs d.enums OUT_BASE s'.mem (d.outputs.map (·.ty)) n1 EXT_STREAM_OUT_MAX_WORDS = some (outs, n2)) :
    decodeExtStreamOut d s' = some (postSt, outs) := by
  unfold decodeExtStreamOut decodeExtStateFromMem; rw [h1]; dsimp only; rw [h2]

private theorem decodeV3StreamOut_optics (x : OpticsIn) (hv : x.Valid) (s' : MachineState)
    (h0 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = BitVec.ofNat 64 x.band)
    (h1 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = I64.ofSignedInt x.lum)
    (h2 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = x.fi + 1#64)
    (h3 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = I64.ofSignedInt x.radR)
    (h4 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 4)) = I64.ofSignedInt x.radG)
    (h5 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 5)) = I64.ofSignedInt x.radB)
    (h6 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 6)) = I64.ofSignedInt x.pixR)
    (h7 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 7)) = I64.ofSignedInt x.pixG)
    (h8 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 8)) = I64.ofSignedInt x.pixB)
    (h9 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 9)) = BitVec.ofNat 64 x.band)
    (h10 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 10)) = I64.ofSignedInt x.lum)
    (h11 : readDword s'.mem (OUT_BASE + BitVec.ofNat 64 (8 * 11)) = I64.ofSignedInt 65536) :
    decodeExtStreamOut opticsStreamSpec s' = some (x.postStVals, x.outVals) := by
  obtain ⟨hr, hg, hb⟩ := optics_rad_bounds x hv
  have hl := optics_lum_bounds x hv
  obtain ⟨hpr, hpg, hpb⟩ := optics_pix_bounds x hv
  have tLum : I64.toSignedInt (I64.ofSignedInt x.lum) = x.lum := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tRadR : I64.toSignedInt (I64.ofSignedInt x.radR) = x.radR := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tRadG : I64.toSignedInt (I64.ofSignedInt x.radG) = x.radG := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tRadB : I64.toSignedInt (I64.ofSignedInt x.radB) = x.radB := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tPixR : I64.toSignedInt (I64.ofSignedInt x.pixR) = x.pixR := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tPixG : I64.toSignedInt (I64.ofSignedInt x.pixG) = x.pixG := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have tPixB : I64.toSignedInt (I64.ofSignedInt x.pixB) = x.pixB := I64.toSignedInt_ofSignedInt _ (inSignedRange_of_bounds _ (by omega) (by omega))
  have hden : (I64.ofSignedInt 65536).toNat = 65536 := by decide
  have hstTys : opticsStreamSpec.states.map (·.ty) = [.u64, .fixed 65536, .u64] := rfl
  have houtTys : opticsStreamSpec.outputs.map (·.ty) = [.named "SpectrumRGB", .named "SpectrumRGB", .u64, .realEps 1 256] := rfl
  have he : opticsStreamSpec.enums = [] := rfl
  have hfuel1 : EXT_TYPE_FUEL = 31 + 1 := rfl
  have hfuel2 : EXT_TYPE_FUEL = 30 + 2 := rfl
  have hd0 : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 0 =
      some (.u64 (BitVec.ofNat 64 x.band), 1) := by
    rw [hfuel1, decMem_u64_gen 31 s'.mem 0 (by decide), h0]
  have hd1 : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.fixed 65536) 1 =
      some (.fixed 65536 x.lum, 2) := by
    rw [hfuel1, decMem_fixed65536_gen 31 s'.mem 1 (by decide), h1, tLum]
  have hd2 : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 2 =
      some (.u64 (x.fi + 1#64), 3) := by
    rw [hfuel1, decMem_u64_gen 31 s'.mem 2 (by decide), h2]
  have hdSt : decodeExtValsFromMem opticsStreamSpec.structs [] OUT_BASE s'.mem [.u64, .fixed 65536, .u64] 0 EXT_STREAM_OUT_MAX_WORDS =
      some (x.postStVals, 3) :=
    decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hd0
      (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hd1
        (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hd2 (decodeV3ValsFromMem_nil _ _ _ _ _ 3)))
  have hdRad : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.named "SpectrumRGB") 3 =
      some (rgbVal x.radR x.radG x.radB, 6) := by
    rw [hfuel2, decMem_rgb_gen 30 s'.mem 3 (by decide)]
    have e1 : 3 + 1 = 4 := rfl
    have e2 : 3 + 2 = 5 := rfl
    rw [e1, e2, h3, h4, h5, tRadR, tRadG, tRadB]
  have hdPix : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.named "SpectrumRGB") 6 =
      some (rgbVal x.pixR x.pixG x.pixB, 9) := by
    rw [hfuel2, decMem_rgb_gen 30 s'.mem 6 (by decide)]
    have e1 : 6 + 1 = 7 := rfl
    have e2 : 6 + 2 = 8 := rfl
    rw [e1, e2, h6, h7, h8, tPixR, tPixG, tPixB]
  have hdBand : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL .u64 9 =
      some (.u64 (BitVec.ofNat 64 x.band), 10) := by
    rw [hfuel1, decMem_u64_gen 31 s'.mem 9 (by decide), h9]
  have hdReal : decodeExtValFromMemAux opticsStreamSpec.structs [] OUT_BASE s'.mem EXT_STREAM_OUT_MAX_WORDS EXT_TYPE_FUEL (.realEps 1 256) 10 =
      some (.rat x.lum 65536, 12) := by
    rw [hfuel1]
    have e1 : 10 + 1 = 11 := rfl
    rw [decMem_realEps_gen 31 s'.mem 10 (by decide) (by rw [e1, h11, hden]; decide), e1, h10, h11, tLum, hden]
  have hdOut : decodeExtValsFromMem opticsStreamSpec.structs [] OUT_BASE s'.mem
      [.named "SpectrumRGB", .named "SpectrumRGB", .u64, .realEps 1 256] 3 EXT_STREAM_OUT_MAX_WORDS = some (x.outVals, 12) :=
    decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdRad
      (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdPix
        (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdBand
          (decodeV3ValsFromMem_cons _ _ _ _ _ _ _ _ _ _ _ _ hdReal (decodeV3ValsFromMem_nil _ _ _ _ _ 12))))
  exact decodeV3StreamOut_eq opticsStreamSpec s' x.postStVals x.outVals 3 12
    (by rw [hstTys, he]; exact hdSt)
    (by rw [houtTys, he]; exact hdOut)

private theorem readDword_writeEntropyWords_in (tape : EntropyTape) (m : Word → BitVec 8)
    (k : Nat) (hk : k < 39) :
    readDword (SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 m)
      (IN_BASE + BitVec.ofNat 64 (8 * k)) =
    readDword m (IN_BASE + BitVec.ofNat 64 (8 * k)) := by
  have hbyte : ∀ j : Nat, j < 8 →
      SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 m
        (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) =
      m (IN_BASE + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) := by
    intro j hj
    apply SpecBridge.writeEntropyWords_preserves_outside
    unfold inAddrRange
    have hi : IN_BASE.toNat = 0x40000000 := rfl
    have he : SpecBridge.ENTROPY_BASE.toNat = 0x40014000 := rfl
    simp only [decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat, hi, he]
    omega
  have h0 : SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 m (IN_BASE + BitVec.ofNat 64 (8 * k)) =
      m (IN_BASE + BitVec.ofNat 64 (8 * k)) := by
    have hb := hbyte 0 (by decide)
    simpa using hb
  unfold readDword
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem optics_rv64_exec (x : OpticsIn) (hv : x.Valid) (tape : EntropyTape) :
    ∃ s',
      stepN 130 (initExtStreamState opticsStreamSpec candidateWords x.stVals x.inVals (some tape)) = some s' ∧
      s'.pc = HALT_ADDR ∧
      s'.cost.le (candidateCostBound.eval (extStreamInputSize opticsStreamSpec x.inVals)) ∧
      s'.getReg .x12 = 0#64 ∧
      decodeExtStreamOut opticsStreamSpec s' = some (x.postStVals, x.outVals) := by
  let s0 := initExtStreamState opticsStreamSpec candidateWords x.stVals x.inVals (some tape)
  have hcode0 : s0.code = loadWords CODE_BASE candidateWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hmem0 : ∀ k (hk : k < 39), readDword s0.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) := by
    intro k hk
    change readDword (SpecBridge.writeEntropyWords SpecBridge.ENTROPY_BASE tape 16 (initMemWords IN_BASE x.encodeWords))
      (IN_BASE + BitVec.ofNat 64 (8 * k)) = _
    rw [readDword_writeEntropyWords_in tape _ k hk]
    exact readDword_initMemWords_in x.encodeWords x.encodeWords_length k hk
  have hcost0 : s0.cost = CostVec.zero := rfl
  obtain ⟨s1, hr1, hpc1, hcode1, hmem1, hcost1, hx31_1, hx30_1, hx5_1, hx6_1, hx7_1, hx12_1, hx1_1, hx10_1, hx16_1⟩ :=
    phase1_ndotl x hv s0 hcode0 hpc0 hx10_0 hmem0
  obtain ⟨s2, hr2, hpc2, hcode2, hmem2, hcost2, hx17_2, hreg2⟩ :=
    phase2_ndotv x hv s1 hcode1 hpc1 hx5_1 hx6_1 hx7_1 hx10_1 hx31_1 (by intro k hk; rw [hmem1]; exact hmem0 k hk)
  obtain ⟨s3, hr3, hpc3, hcode3, hcost3, hx5_3, hx6_3, hx7_3, hreg3, hmemIn3, hradR3, hradG3, hradB3⟩ :=
    phase3_lambert x hv s2 hcode2 hpc2
      (by rw [hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      (by rw [hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg2 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), hx12_1])
      (by rw [hreg2 .x31 (by decide) (by decide) (by decide) (by decide) (by decide), hx31_1])
      (by intro k hk; rw [hmem2, hmem1]; exact hmem0 k hk)
  obtain ⟨s4, hr4, hpc4, hcode4, hcost4, hx18_4, hreg4, hmemIn4, hmemOut4, hlum4, hlumN4, hlumD4⟩ :=
    phase4_lum x hv s3 hcode3 hpc3 hx5_3 hx6_3 hx7_3
      (by rw [hreg3 .x16 (by decide) (by decide) (by decide) (by decide), hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg3 .x30 (by decide) (by decide) (by decide) (by decide), hreg2 .x30 (by decide) (by decide) (by decide) (by decide) (by decide), hx30_1])
      (by rw [hreg3 .x31 (by decide) (by decide) (by decide) (by decide), hreg2 .x31 (by decide) (by decide) (by decide) (by decide) (by decide), hx31_1])
  have hmemIn4' : ∀ k (hk : k < 39), readDword s4.mem (IN_BASE + BitVec.ofNat 64 (8 * k)) = x.encodeWords[k]'(by rw [x.encodeWords_length]; exact hk) :=
    fun k hk => (hmemIn4 k hk).trans (hmemIn3 k hk)
  obtain ⟨s5, hr5, hpc5, hcode5, hmem5, hcost5, hx19_5, hreg5⟩ :=
    phase5_quantize x hv s4 hcode4 hpc4
      (by rw [hreg4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x10 (by decide) (by decide) (by decide) (by decide), hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      hx18_4 hmemIn4'
  obtain ⟨s6, hr6, hpc6, hcode6, hcost6, hx21_6, hreg6, hmemIn6, hmemOut6, hpb6, hband6⟩ :=
    phase6_hyst x hv s5 hcode5 hpc5
      (by rw [hreg5 .x10 (by decide) (by decide) (by decide) (by decide), hreg4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x10 (by decide) (by decide) (by decide) (by decide), hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      (by rw [hreg5 .x16 (by decide) (by decide) (by decide) (by decide), hreg4 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x16 (by decide) (by decide) (by decide) (by decide), hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg5 .x18 (by decide) (by decide) (by decide) (by decide), hx18_4])
      hx19_5 (fun k hk => by rw [hmem5]; exact hmemIn4' k hk)
  obtain ⟨s7, hr7, hpc7, hcost7, hx12_7, hmemOut7, hfi7, hpixR7, hpixG7, hpixB7⟩ :=
    phase7_pixel_ret x hv s6 hcode6 hpc6
      (by rw [hreg6 .x1 (by decide) (by decide) (by decide) (by decide), hreg5 .x1 (by decide) (by decide) (by decide) (by decide), hreg4 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x1 (by decide) (by decide) (by decide) (by decide), hreg2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), hx1_1, hx1_0])
      (by rw [hreg6 .x10 (by decide) (by decide) (by decide) (by decide), hreg5 .x10 (by decide) (by decide) (by decide) (by decide), hreg4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x10 (by decide) (by decide) (by decide) (by decide), hreg2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_1])
      (by rw [hreg6 .x16 (by decide) (by decide) (by decide) (by decide), hreg5 .x16 (by decide) (by decide) (by decide) (by decide), hreg4 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x16 (by decide) (by decide) (by decide) (by decide), hreg2 .x16 (by decide) (by decide) (by decide) (by decide) (by decide), hx16_1, hx16_0])
      (by rw [hreg6 .x17 (by decide) (by decide) (by decide) (by decide), hreg5 .x17 (by decide) (by decide) (by decide) (by decide), hreg4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide), hreg3 .x17 (by decide) (by decide) (by decide) (by decide), hx17_2])
      hx21_6 (fun k hk => by rw [hmemIn6 k hk, hmem5]; exact hmemIn4' k hk)
  refine ⟨s7, ?_, hpc7, ?_, hx12_7, ?_⟩
  · exact stepN_add (stepN_add (stepN_add (stepN_add (stepN_add (stepN_add hr1 hr2) hr3) hr4) hr5) hr6) hr7
  · rw [hcost7, hcost6, hcost5, hcost4, hcost3, hcost2, hcost1, hcost0]
    have hsz : extStreamInputSize opticsStreamSpec x.inVals = 1 := rfl
    rw [hsz]
    unfold CostVec.le
    exact ⟨by decide, by decide, by decide, by decide⟩
  · apply decodeV3StreamOut_optics x hv s7
    · rw [hmemOut7 0 (by decide) (by decide) (by decide) (by decide) (by decide), hpb6]
    · rw [hmemOut7 1 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 1 (by decide) (by decide) (by decide), hmem5, hlum4]
    · exact hfi7
    · rw [hmemOut7 3 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 3 (by decide) (by decide) (by decide), hmem5, hmemOut4 3 (by decide) (by decide) (by decide) (by decide), hradR3]
    · rw [hmemOut7 4 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 4 (by decide) (by decide) (by decide), hmem5, hmemOut4 4 (by decide) (by decide) (by decide) (by decide), hradG3]
    · rw [hmemOut7 5 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 5 (by decide) (by decide) (by decide), hmem5, hmemOut4 5 (by decide) (by decide) (by decide) (by decide), hradB3]
    · exact hpixR7
    · exact hpixG7
    · exact hpixB7
    · rw [hmemOut7 9 (by decide) (by decide) (by decide) (by decide) (by decide), hband6]
    · rw [hmemOut7 10 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 10 (by decide) (by decide) (by decide), hmem5, hlumN4]
    · rw [hmemOut7 11 (by decide) (by decide) (by decide) (by decide) (by decide), hmemOut6 11 (by decide) (by decide) (by decide), hmem5, hlumD4]

/-! ## 5. Domain Unpacking, Stream Step Validity, & Top-Level Theorems -/

private theorem evalV3Expr_letIn (f : Nat) (env : ExtEnv) (name : String) (e1 e2 : ExtExpr) (v1 v2 : ExtVal)
    (hne : v1 ≠ .err) (h1 : evalExtExpr f env e1 = v1) (h2 : evalExtExpr f (env.bind name v1) e2 = v2) :
    evalExtExpr (f + 1) env (.letIn name e1 e2) = v2 := by
  unfold evalExtExpr; rw [h1]
  cases v1 with
  | err => exact False.elim (hne rfl)
  | _ => exact h2

private theorem evalV3Expr_and (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool (b1 && b2) := by
  unfold evalExtExpr; rw [h1]
  cases b1 with
  | false => rfl
  | true => rw [h2]; rfl

private theorem evalV3Expr_and_false_l (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr)
    (h1 : evalExtExpr f env e1 = .bool false) :
    evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool false := by
  unfold evalExtExpr; rw [h1]

private theorem evalV3Expr_ite (f : Nat) (env : ExtEnv) (c t e : ExtExpr) (b : Bool)
    (hc : evalExtExpr f env c = .bool b) :
    evalExtExpr (f + 1) env (.ite c t e) = if b then evalExtExpr f env t else evalExtExpr f env e := by
  cases b <;>
    (change (match evalExtExpr f env c with
      | ExtVal.bool true => evalExtExpr f env t
      | ExtVal.bool false => evalExtExpr f env e
      | _ => ExtVal.err) = _; rw [hc]; rfl)

private theorem evalV3Expr_eq_u64 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Word)
    (h1 : evalExtExpr f env e1 = .u64 a) (h2 : evalExtExpr f env e2 = .u64 b) :
    evalExtExpr (f + 1) env (.binOp .eq e1 e2) = .bool (a == b) := by
  change (match extValEqAux 32 (evalExtExpr f env e1) (evalExtExpr f env e2) with
    | some x => ExtVal.bool x | none => ExtVal.err) = _
  rw [h1, h2]; simp only [extValEqAux]

private theorem evalV3Expr_eq_fixed65536 (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (a b : Int) (s2 : Nat)
    (hs : s2 = 65536 ∨ s2 = 0)
    (h1 : evalExtExpr f env e1 = .fixed 65536 a) (h2 : evalExtExpr f env e2 = .fixed s2 b) :
    evalExtExpr (f + 1) env (.binOp .eq e1 e2) = .bool (a == b) := by
  change (match extValEqAux 32 (evalExtExpr f env e1) (evalExtExpr f env e2) with
    | some x => ExtVal.bool x | none => ExtVal.err) = _
  rw [h1, h2]; rcases hs with rfl | rfl <;> (simp only [extValEqAux]; rfl)

private theorem evalV3Expr_implies_true (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : b1 = true → evalExtExpr f env e2 = .bool true) :
    evalExtExpr (f + 1) env (.binOp .implies e1 e2) = .bool true := by
  unfold evalExtExpr; rw [h1]
  cases b1 with
  | false => rfl
  | true => rw [h2 rfl]

private theorem evalV3Expr_and_eq_true (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr)
    (h : evalExtExpr (f + 1) env (.binOp .and e1 e2) = .bool true) :
    evalExtExpr f env e1 = .bool true ∧ evalExtExpr f env e2 = .bool true := by
  unfold evalExtExpr at h
  cases h1 : evalExtExpr f env e1 with
  | bool b1 =>
    rw [h1] at h
    cases b1 with
    | false => cases h
    | true =>
      dsimp only at h
      cases h2 : evalExtExpr f env e2 with
      | bool b2 => rw [h2] at h; cases h; exact ⟨rfl, rfl⟩
      | _ => rw [h2] at h; cases h
  | _ => rw [h1] at h; cases h

private theorem ofNat_lt_ofNat (a b : Nat) : Int.ofNat a < Int.ofNat b ↔ a < b := Int.ofNat_lt
private theorem ofNat_le_ofNat (a b : Nat) : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := Int.ofNat_le

private theorem evalV3Expr_forall4_bool (f : Nat) (env : ExtEnv) (v : String) (body : ExtExpr)
    (b0 b1 b2 b3 : Bool)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2)
    (h3 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 3))) body = .bool b3) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) (.u64Lit 4#64) body) =
      .bool (b0 && b1 && b2 && b3) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) (.u64Lit 4#64) body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  have hhi : evalExtExpr (f + 1) env (.u64Lit 4#64) = .u64 4#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn4 : extValToNat? (.u64 4#64) = some 4 := rfl
  rw [hn0, hn4]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 3 = .bool b3 at h3
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 h3 ⊢
  clear hlo hhi hn0 hn4
  revert h0 h1 h2 h3
  revert g
  refine (fun h => h) (by
    intro g h0 h1 h2 h3
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rw [h2]; cases b2
        · rfl
        · dsimp only; conv => lhs; whnf
          rw [h3]; cases b3
          · rfl
          · dsimp only; conv => lhs; whnf
            rfl)

private theorem evalV3Expr_implies_bool (f : Nat) (env : ExtEnv) (e1 e2 : ExtExpr) (b1 b2 : Bool)
    (h1 : evalExtExpr f env e1 = .bool b1) (h2 : b1 = true → evalExtExpr f env e2 = .bool b2) :
    evalExtExpr (f + 1) env (.binOp .implies e1 e2) = .bool (!b1 || b2) := by
  unfold evalExtExpr; rw [h1]
  cases b1 with
  | false => rfl
  | true => rw [h2 rfl]; rfl

private theorem eval_dot3 (f : Nat) (env : ExtEnv) (ea eb : ExtExpr) (ax ay az bx by_ bz : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (ha : evalExtExpr (f + 5) env ea = vec3Val ax ay az)
    (hb : evalExtExpr (f + 5) env eb = vec3Val bx by_ bz) :
    evalExtExpr (f + 6) env (.call "dot3" [ea, eb]) =
      .fixed 65536 ((ax * bx).tdiv 65536 + (ay * by_).tdiv 65536 + (az * bz).tdiv 65536) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 5) + 1) _ (.call "dot3" [ea, eb]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [ha]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hb]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  rfl

private theorem eval_clamp_nonneg (f : Nat) (env : ExtEnv) (ev : ExtExpr) (r : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hv : evalExtExpr (f + 4) env ev = .fixed 65536 r) :
    evalExtExpr (f + 5) env (.call "clamp_nonneg" [ev]) =
      .fixed 65536 (if r < 0 then 0 else r) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "clamp_nonneg" [ev]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hv]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  by_cases hlt : r < 0
  · change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (match ExtVal.bool (decide (r < 0)) with | .bool true => .fixed 0 0 | .bool false => .fixed 65536 r | _ => .err)
      (.fixed 65536) = _
    simp only [hlt, decide_true, ↓reduceIte]; rfl
  · change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (match ExtVal.bool (decide (r < 0)) with | .bool true => .fixed 0 0 | .bool false => .fixed 65536 r | _ => .err)
      (.fixed 65536) = _
    simp only [hlt, decide_false, ↓reduceIte]; rfl

private theorem eval_unit_channel (f : Nat) (env : ExtEnv) (ec : ExtExpr) (r : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hunit : lookupStr env.vars "UNIT_ONE" = some (.fixed 65536 65536))
    (hc : evalExtExpr (f + 4) env ec = .fixed 65536 r) :
    evalExtExpr (f + 5) env (.call "unit_channel" [ec]) =
      .bool (decide (0 ≤ r ∧ r ≤ 65536)) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums hunit; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "unit_channel" [ec]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hc]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := {{ locals := [("c", .fixed 65536 r)], vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have h1 : evalExtExpr (f + 3) envB (.binOp .ge (.var "c") (.call "fixed_raw" [.u64Lit 0#64])) =
      .bool (decide (0 ≤ r)) := rfl
  have h2 : evalExtExpr (f + 3) envB (.binOp .le (.var "c") (.var "UNIT_ONE")) =
      .bool (decide (r ≤ 65536)) := by
    change extValOrd .le (.fixed 65536 r)
      (match ExtEnv.lookup envB "UNIT_ONE" with | some v => v | none => .err) = _
    have hlk : ExtEnv.lookup envB "UNIT_ONE" = some (.fixed 65536 65536) := by
      unfold ExtEnv.lookup; dsimp only [envB, lookupStr]; exact hunit
    rw [hlk]; rfl
  have hand := evalV3Expr_and (f + 3) envB _ _ _ _ h1 h2
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (f + 4) envB (.binOp .and (.binOp .ge (.var "c") (.call "fixed_raw" [.u64Lit 0#64]))
      (.binOp .le (.var "c") (.var "UNIT_ONE")))) .bool = _
  rw [hand]; rfl

private theorem eval_energy_conserving_brdf (f : Nat) (env : ExtEnv) (em : ExtExpr)
    (ar ag ab rough met : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hunit : lookupStr env.vars "UNIT_ONE" = some (.fixed 65536 65536))
    (hm : evalExtExpr (f + 11) env em = matVal ar ag ab rough met) :
    evalExtExpr (f + 12) env (.call "energy_conserving_brdf" [em]) =
      .bool (decide (0 ≤ ar ∧ ar ≤ 65536) && decide (0 ≤ ag ∧ ag ≤ 65536) &&
             decide (0 ≤ ab ∧ ab ≤ 65536) && decide (1024 ≤ rough) &&
             decide (rough ≤ 65536) && decide (0 ≤ met ∧ met ≤ 65536)) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums hunit; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 11) + 1) _ (.call "energy_conserving_brdf" [em]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hm]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := {{ locals := [("mat", matVal ar ag ab rough met)], vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have hc1 : evalExtExpr (f + 6) envB (.call "unit_channel" [.field (.field (.var "mat") "albedo") "r"]) =
      .bool (decide (0 ≤ ar ∧ ar ≤ 65536)) :=
    eval_unit_channel (f + 1) envB _ ar rfl rfl rfl hunit rfl
  have hc2 : evalExtExpr (f + 6) envB (.call "unit_channel" [.field (.field (.var "mat") "albedo") "g"]) =
      .bool (decide (0 ≤ ag ∧ ag ≤ 65536)) :=
    eval_unit_channel (f + 1) envB _ ag rfl rfl rfl hunit rfl
  have hc3 : evalExtExpr (f + 7) envB (.call "unit_channel" [.field (.field (.var "mat") "albedo") "b"]) =
      .bool (decide (0 ≤ ab ∧ ab ≤ 65536)) :=
    eval_unit_channel (f + 2) envB _ ab rfl rfl rfl hunit rfl
  have hc4 : evalExtExpr (f + 8) envB (.binOp .ge (.field (.var "mat") "roughness") (.call "fixed_raw" [.u64Lit 1024#64])) =
      .bool (decide (1024 ≤ rough)) := rfl
  have hc5 : evalExtExpr (f + 9) envB (.binOp .le (.field (.var "mat") "roughness") (.var "UNIT_ONE")) =
      .bool (decide (rough ≤ 65536)) := by
    change extValOrd .le (.fixed 65536 rough)
      (match ExtEnv.lookup envB "UNIT_ONE" with | some v => v | none => .err) = _
    have hlk : ExtEnv.lookup envB "UNIT_ONE" = some (.fixed 65536 65536) := by
      unfold ExtEnv.lookup; dsimp only [envB, lookupStr]; exact hunit
    rw [hlk]; rfl
  have hc6 : evalExtExpr (f + 10) envB (.call "unit_channel" [.field (.var "mat") "metallic"]) =
      .bool (decide (0 ≤ met ∧ met ≤ 65536)) :=
    eval_unit_channel (f + 5) envB _ met rfl rfl rfl hunit rfl
  have hall := evalV3Expr_and (f + 10) envB _ _ _ _
    (evalV3Expr_and (f + 9) envB _ _ _ _
      (evalV3Expr_and (f + 8) envB _ _ _ _
        (evalV3Expr_and (f + 7) envB _ _ _ _
          (evalV3Expr_and (f + 6) envB _ _ _ _ hc1 hc2) hc3) hc4) hc5) hc6
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 11) envB _) .bool = _
  rw [hall]; rfl

private theorem eval_lambert_radiance (f : Nat) (env : ExtEnv) (ea ei en : ExtExpr)
    (ar ag ab ir ig ib ndotl : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (ha : evalExtExpr (f + 6) env ea = rgbVal ar ag ab)
    (hi : evalExtExpr (f + 6) env ei = rgbVal ir ig ib)
    (hn : evalExtExpr (f + 6) env en = .fixed 65536 ndotl) :
    let cp := if ndotl < 0 then 0 else ndotl
    evalExtExpr (f + 7) env (.call "lambert_radiance" [ea, ei, en]) =
      rgbVal (((ar * ir).tdiv 65536 * cp).tdiv 65536)
             (((ag * ig).tdiv 65536 * cp).tdiv 65536)
             (((ab * ib).tdiv 65536 * cp).tdiv 65536) := by
  dsimp only
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 6) + 1) _ (.call "lambert_radiance" [ea, ei, en]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [ha]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hi]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hn]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := {{ locals := [("albedo", rgbVal ar ag ab), ("incident", rgbVal ir ig ib), ("ndotl", .fixed 65536 ndotl)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have hcp : evalExtExpr (f + 5) envB (.call "clamp_nonneg" [.var "ndotl"]) =
      .fixed 65536 (if ndotl < 0 then 0 else ndotl) :=
    eval_clamp_nonneg f envB (.var "ndotl") ndotl rfl rfl rfl rfl
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (f + 6) envB (.letIn "cos_pos" (.call "clamp_nonneg" [.var "ndotl"]) _)) (.named "SpectrumRGB") = _
  rw [evalV3Expr_letIn (f + 5) envB "cos_pos" _ _ _ _ (by intro h; cases h) hcp rfl]; rfl

private theorem eval_kajiya_radiance_bound_refl (f : Nat) (env : ExtEnv) (eo ex eeps : ExtExpr)
    (r g b : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (ho : evalExtExpr (f + 8) env eo = rgbVal r g b)
    (hx : evalExtExpr (f + 8) env ex = rgbVal r g b)
    (he : evalExtExpr (f + 8) env eeps = .rat 1 256) :
    evalExtExpr (f + 9) env (.call "kajiya_radiance_bound" [eo, ex, eeps]) = .bool true := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 8) + 1) _ (.call "kajiya_radiance_bound" [eo, ex, eeps]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [ho]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hx]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [he]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := {{ locals := [("out_rad", rgbVal r g b), ("exact_rad", rgbVal r g b), ("eps", .rat 1 256)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have h0 : ∀ z : Int, z * (65536 : Int) + -z * (65536 : Int) = 0 := fun z => by omega
  have hr : evalExtExpr (f + 6) envB (.binOp .le (.call "abs" [.binOp .sub (.call "to_real" [.field (.var "out_rad") "r"]) (.call "to_real" [.field (.var "exact_rad") "r"])]) (.var "eps")) = .bool true := by
    change ExtVal.bool (decide (Int.ofNat (r * 65536 + -r * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
    rw [h0 r]; rfl
  have hg : evalExtExpr (f + 6) envB (.binOp .le (.call "abs" [.binOp .sub (.call "to_real" [.field (.var "out_rad") "g"]) (.call "to_real" [.field (.var "exact_rad") "g"])]) (.var "eps")) = .bool true := by
    change ExtVal.bool (decide (Int.ofNat (g * 65536 + -g * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
    rw [h0 g]; rfl
  have hb : evalExtExpr (f + 7) envB (.binOp .le (.call "abs" [.binOp .sub (.call "to_real" [.field (.var "out_rad") "b"]) (.call "to_real" [.field (.var "exact_rad") "b"])]) (.var "eps")) = .bool true := by
    change ExtVal.bool (decide (Int.ofNat (b * 65536 + -b * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
    rw [h0 b]; rfl
  have hall := evalV3Expr_and (f + 7) envB _ _ true true (evalV3Expr_and (f + 6) envB _ _ true true hr hg) hb
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 8) envB _) .bool = _
  rw [hall]; rfl

private theorem eval_luminance (f : Nat) (env : ExtEnv) (ec : ExtExpr) (r g b : Int)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hc : evalExtExpr (f + 6) env ec = rgbVal r g b) :
    evalExtExpr (f + 7) env (.call "luminance" [ec]) =
      .fixed 65536 ((r * 2126 + g * 7152 + b * 722).tdiv 10000) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 6) + 1) _ (.call "luminance" [ec]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hc]; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  rfl

private theorem evalV3Expr_forall2_bool (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 2#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) hiE body) = .bool (b0 && b1) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn2 : extValToNat? (.u64 2#64) = some 2 := rfl
  rw [hn0, hn2]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 ⊢
  clear hlo hhi hn0 hn2
  revert h0 h1; revert g
  refine (fun h => h) (by
    intro g h0 h1
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rfl)

private theorem evalV3Expr_forall3_bool (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 3#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) hiE body) = .bool (b0 && b1 && b2) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn3 : extValToNat? (.u64 3#64) = some 3 := rfl
  rw [hn0, hn3]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 ⊢
  clear hlo hhi hn0 hn3
  revert h0 h1 h2; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rw [h2]; cases b2
        · rfl
        · dsimp only; conv => lhs; whnf
          rfl)

private theorem evalV3Expr_forall4_hi_bool (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 b3 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 4#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2)
    (h3 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 3))) body = .bool b3) :
    evalExtExpr (f + 2) env (.forallRange v (.u64Lit 0#64) hiE body) = .bool (b0 && b1 && b2 && b3) := by
  change evalExtExpr ((f + 1) + 1) env (.forallRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn4 : extValToNat? (.u64 4#64) = some 4 := rfl
  rw [hn0, hn4]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 3 = .bool b3 at h3
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 h3 ⊢
  clear hlo hhi hn0 hn4
  revert h0 h1 h2 h3; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2 h3
    conv => lhs; whnf
    rw [h0]; cases b0
    · rfl
    · dsimp only; conv => lhs; whnf
      rw [h1]; cases b1
      · rfl
      · dsimp only; conv => lhs; whnf
        rw [h2]; cases b2
        · rfl
        · dsimp only; conv => lhs; whnf
          rw [h3]; cases b3
          · rfl
          · dsimp only; conv => lhs; whnf
            rfl)

private theorem evalV3Expr_count2 (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 2#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1) :
    evalExtExpr (f + 2) env (.countRange v (.u64Lit 0#64) hiE body) =
      .u64 (BitVec.ofNat 64 ((if b0 then 1 else 0) + (if b1 then 1 else 0))) := by
  change evalExtExpr ((f + 1) + 1) env (.countRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn2 : extValToNat? (.u64 2#64) = some 2 := rfl
  rw [hn0, hn2]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 ⊢
  clear hlo hhi hn0 hn2
  revert h0 h1; revert g
  refine (fun h => h) (by
    intro g h0 h1
    conv => lhs; whnf
    rw [h0]; cases b0 <;> (dsimp only; (conv => lhs; whnf); rw [h1]; cases b1 <;> (dsimp only; (conv => lhs; whnf); rfl)))

private theorem evalV3Expr_count3 (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 3#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2) :
    evalExtExpr (f + 2) env (.countRange v (.u64Lit 0#64) hiE body) =
      .u64 (BitVec.ofNat 64 ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0))) := by
  change evalExtExpr ((f + 1) + 1) env (.countRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn3 : extValToNat? (.u64 3#64) = some 3 := rfl
  rw [hn0, hn3]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 ⊢
  clear hlo hhi hn0 hn3
  revert h0 h1 h2; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2
    conv => lhs; whnf
    rw [h0]; cases b0 <;>
      (dsimp only; (conv => lhs; whnf); rw [h1]; cases b1 <;>
        (dsimp only; (conv => lhs; whnf); rw [h2]; cases b2 <;> (dsimp only; (conv => lhs; whnf); rfl))))

private theorem evalV3Expr_count4 (f : Nat) (env : ExtEnv) (v : String) (hiE body : ExtExpr)
    (b0 b1 b2 b3 : Bool)
    (hhi : evalExtExpr (f + 1) env hiE = .u64 4#64)
    (h0 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 0))) body = .bool b0)
    (h1 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 1))) body = .bool b1)
    (h2 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 2))) body = .bool b2)
    (h3 : evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 3))) body = .bool b3) :
    evalExtExpr (f + 2) env (.countRange v (.u64Lit 0#64) hiE body) =
      .u64 (BitVec.ofNat 64 ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0))) := by
  change evalExtExpr ((f + 1) + 1) env (.countRange v (.u64Lit 0#64) hiE body) = _
  unfold evalExtExpr
  have hlo : evalExtExpr (f + 1) env (.u64Lit 0#64) = .u64 0#64 := rfl
  rw [hlo, hhi]
  have hn0 : extValToNat? (.u64 0#64) = some 0 := rfl
  have hn4 : extValToNat? (.u64 4#64) = some 4 := rfl
  rw [hn0, hn4]; dsimp only
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 0 = .bool b0 at h0
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 1 = .bool b1 at h1
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 2 = .bool b2 at h2
  change (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) 3 = .bool b3 at h3
  generalize (fun cur => evalExtExpr (f + 1) (env.bind v (.u64 (BitVec.ofNat 64 cur))) body) = g at h0 h1 h2 h3 ⊢
  clear hlo hhi hn0 hn4
  revert h0 h1 h2 h3; revert g
  refine (fun h => h) (by
    intro g h0 h1 h2 h3
    conv => lhs; whnf
    rw [h0]; cases b0 <;>
      (dsimp only; (conv => lhs; whnf); rw [h1]; cases b1 <;>
        (dsimp only; (conv => lhs; whnf); rw [h2]; cases b2 <;>
          (dsimp only; (conv => lhs; whnf); rw [h3]; cases b3 <;> (dsimp only; (conv => lhs; whnf); rfl)))))

private theorem eval_valid_cel_palette_bool (f : Nat) (env : ExtEnv) (epal : ExtExpr) (x : OpticsIn)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hunit : lookupStr env.vars "UNIT_ONE" = some (.fixed 65536 65536))
    (hpal : evalExtExpr (f + 12) env epal = x.paletteVal) :
    ∃ b : Bool,
      evalExtExpr (f + 13) env (.call "valid_cel_palette" [epal]) = .bool b ∧
      (b = true → (2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4) ∧ (0 < x.rim ∧ x.rim < 32768) ∧ (0 ≤ x.hyst ∧ x.hyst ≤ 4096)) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums hunit; subst hdefs; subst hstructs; subst henums
  change ∃ b, evalExtExpr ((f + 12) + 1) _ (.call "valid_cel_palette" [epal]) = .bool b ∧ _
  let envB : ExtEnv := {{ locals := [("pal", x.paletteVal)], vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  let palLoopBody : ExtExpr :=
    .binOp .and
      (.binOp .and
        (.call "unit_channel" [.field (.index (.field (.var "pal") "palette") (.var "i")) "r"])
        (.call "unit_channel" [.field (.index (.field (.var "pal") "palette") (.var "i")) "g"]))
      (.call "unit_channel" [.field (.index (.field (.var "pal") "palette") (.var "i")) "b"])
  let loopBody : ExtExpr :=
    .binOp .implies
      (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.field (.var "pal") "band_count"))
      (.binOp .lt
        (.index (.field (.var "pal") "thresholds") (.var "i"))
        (.index (.field (.var "pal") "thresholds") (.binOp .add (.var "i") (.u64Lit 1#64))))
  let body7 : ExtExpr :=
    .binOp .and
      (.binOp .and
        (.binOp .and
          (.binOp .and
            (.binOp .and
              (.binOp .and
                (.binOp .and
                  (.binOp .ge (.field (.var "pal") "band_count") (.u64Lit 2#64))
                  (.binOp .le (.field (.var "pal") "band_count") (.u64Lit 4#64)))
                (.binOp .gt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 0#64])))
              (.binOp .lt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 32768#64])))
            (.binOp .ge (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 0#64])))
          (.binOp .le (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 4096#64])))
        (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") palLoopBody))
      (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") loopBody)
  have hdef7 : (opticsStreamSpec.defs[7]'(by decide)).body = body7 := rfl
  have hcall : evalExtExpr ((f + 12) + 1)
      {{ locals := locs, vars := vars, oldVars := oldVars,
        defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
        enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
      (.call "valid_cel_palette" [epal]) =
      coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
        (evalExtExpr (f + 12) envB body7) .bool := by
    rw [← hdef7]
    conv => lhs; whnf
    conv => lhs; arg 2; whnf; dsimp only
    rw [hpal]; dsimp only
    conv => lhs; arg 2; whnf; dsimp only
    rfl
  have hc0 : evalExtExpr (f + 5) envB (.binOp .ge (.field (.var "pal") "band_count") (.u64Lit 2#64)) =
      .bool (decide (2 ≤ x.bc.toNat)) := by
    change ExtVal.bool (decide (Int.ofNat (2#64 : Word).toNat ≤ Int.ofNat x.bc.toNat)) = _
    congr 1; exact decide_eq_decide.mpr (ofNat_le_ofNat _ _)
  have hc1 : evalExtExpr (f + 5) envB (.binOp .le (.field (.var "pal") "band_count") (.u64Lit 4#64)) =
      .bool (decide (x.bc.toNat ≤ 4)) := by
    change ExtVal.bool (decide (Int.ofNat x.bc.toNat ≤ Int.ofNat (4#64 : Word).toNat)) = _
    congr 1; exact decide_eq_decide.mpr (ofNat_le_ofNat _ _)
  have hc01 := evalV3Expr_and (f + 5) envB _ _ _ _ hc0 hc1
  by_cases hbc : 2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4
  · have hc2 : evalExtExpr (f + 6) envB (.binOp .gt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 0#64])) =
        .bool (decide (0 < x.rim)) := rfl
    have hc3 : evalExtExpr (f + 7) envB (.binOp .lt (.field (.var "pal") "rim_edge_cutoff") (.call "fixed_raw" [.u64Lit 32768#64])) =
        .bool (decide (x.rim < 32768)) := rfl
    have hc4 : evalExtExpr (f + 8) envB (.binOp .ge (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 0#64])) =
        .bool (decide (0 ≤ x.hyst)) := rfl
    have hc5 : evalExtExpr (f + 9) envB (.binOp .le (.field (.var "pal") "hysteresis") (.call "fixed_raw" [.u64Lit 4096#64])) =
        .bool (decide (x.hyst ≤ 4096)) := rfl
    have hbc3 : x.bc = 2#64 ∨ x.bc = 3#64 ∨ x.bc = 4#64 := by
      have : x.bc.toNat = 2 ∨ x.bc.toNat = 3 ∨ x.bc.toNat = 4 := by omega
      rcases this with h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
    have hPalLoop : ∃ bp : Bool,
        evalExtExpr (f + 10) envB (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") palLoopBody) = .bool bp := by
      have hPalStep : ∀ (k : Nat) (hk : k < 4),
          ∃ bk : Bool, evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k))) palLoopBody = .bool bk := by
        intro k hk
        have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hk4 with rfl | rfl | rfl | rfl
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p0r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p0g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p0b rfl rfl rfl hunit rfl)⟩
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p1r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p1g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p1b rfl rfl rfl hunit rfl)⟩
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p2r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p2g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p2b rfl rfl rfl hunit rfl)⟩
        · exact ⟨_, evalV3Expr_and (f + 8) _ _ _ _ _
            (evalV3Expr_and (f + 7) _ _ _ _ _
              (eval_unit_channel (f + 2) _ _ x.p3r rfl rfl rfl hunit rfl)
              (eval_unit_channel (f + 2) _ _ x.p3g rfl rfl rfl hunit rfl))
            (eval_unit_channel (f + 3) _ _ x.p3b rfl rfl rfl hunit rfl)⟩
      rcases hbc3 with hbcE | hbcE | hbcE
      · obtain ⟨b0, hb0⟩ := hPalStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hPalStep 1 (by omega)
        exact ⟨b0 && b1, evalV3Expr_forall2_bool (f + 8) envB "i" (.field (.var "pal") "band_count") palLoopBody b0 b1
          (by change ExtVal.u64 x.bc = .u64 2#64; rw [hbcE]) hb0 hb1⟩
      · obtain ⟨b0, hb0⟩ := hPalStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hPalStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hPalStep 2 (by omega)
        exact ⟨b0 && b1 && b2, evalV3Expr_forall3_bool (f + 8) envB "i" (.field (.var "pal") "band_count") palLoopBody b0 b1 b2
          (by change ExtVal.u64 x.bc = .u64 3#64; rw [hbcE]) hb0 hb1 hb2⟩
      · obtain ⟨b0, hb0⟩ := hPalStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hPalStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hPalStep 2 (by omega)
        obtain ⟨b3, hb3⟩ := hPalStep 3 (by omega)
        exact ⟨b0 && b1 && b2 && b3, evalV3Expr_forall4_hi_bool (f + 8) envB "i" (.field (.var "pal") "band_count") palLoopBody b0 b1 b2 b3
          (by change ExtVal.u64 x.bc = .u64 4#64; rw [hbcE]) hb0 hb1 hb2 hb3⟩
    have hloop : ∃ bm : Bool,
        evalExtExpr (f + 11) envB (.forallRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") loopBody) = .bool bm := by
      have hStep : ∀ (k : Nat) (hk : k < x.bc.toNat),
          ∃ bk : Bool, evalExtExpr (f + 10) (envB.bind "i" (.u64 (BitVec.ofNat 64 k))) loopBody = .bool bk := by
        intro k hk
        by_cases hk1 : k + 1 < x.bc.toNat
        · have hguard : evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k)))
              (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.field (.var "pal") "band_count")) = .bool true := by
            change ExtVal.bool (decide (Int.ofNat (BitVec.ofNat 64 k + 1#64).toNat < Int.ofNat x.bc.toNat)) = .bool true
            have ha : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [ha]; exact congrArg ExtVal.bool (decide_eq_true ((ofNat_lt_ofNat _ _).mpr hk1))
          have hidx : ∃ bt : Bool, evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k)))
              (.binOp .lt
                (.index (.field (.var "pal") "thresholds") (.var "i"))
                (.index (.field (.var "pal") "thresholds") (.binOp .add (.var "i") (.u64Lit 1#64)))) = .bool bt := by
            have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            rcases hk3 with rfl | rfl | rfl
            · exact ⟨decide (x.t0 < x.t1), rfl⟩
            · exact ⟨decide (x.t1 < x.t2), rfl⟩
            · exact ⟨decide (x.t2 < x.t3), rfl⟩
          obtain ⟨bt, hbt⟩ := hidx
          exact ⟨!true || bt, evalV3Expr_implies_bool (f + 9) _ _ _ true bt hguard (fun _ => hbt)⟩
        · have hguard : evalExtExpr (f + 9) (envB.bind "i" (.u64 (BitVec.ofNat 64 k)))
              (.binOp .lt (.binOp .add (.var "i") (.u64Lit 1#64)) (.field (.var "pal") "band_count")) = .bool false := by
            change ExtVal.bool (decide (Int.ofNat (BitVec.ofNat 64 k + 1#64).toNat < Int.ofNat x.bc.toNat)) = .bool false
            have ha : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            rw [ha]; exact congrArg ExtVal.bool (decide_eq_false (fun hlt => hk1 ((ofNat_lt_ofNat _ _).mp hlt)))
          exact ⟨true, evalV3Expr_implies_bool (f + 9) _ _ _ false true hguard (fun h => by cases h)⟩
      rcases hbc3 with hbcE | hbcE | hbcE
      · have hbcN : x.bc.toNat = 2 := by rw [hbcE]; rfl
        obtain ⟨b0, hb0⟩ := hStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hStep 1 (by omega)
        exact ⟨b0 && b1, evalV3Expr_forall2_bool (f + 9) envB "i" (.field (.var "pal") "band_count") loopBody b0 b1
          (by change ExtVal.u64 x.bc = .u64 2#64; rw [hbcE]) hb0 hb1⟩
      · have hbcN : x.bc.toNat = 3 := by rw [hbcE]; rfl
        obtain ⟨b0, hb0⟩ := hStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hStep 2 (by omega)
        exact ⟨b0 && b1 && b2, evalV3Expr_forall3_bool (f + 9) envB "i" (.field (.var "pal") "band_count") loopBody b0 b1 b2
          (by change ExtVal.u64 x.bc = .u64 3#64; rw [hbcE]) hb0 hb1 hb2⟩
      · have hbcN : x.bc.toNat = 4 := by rw [hbcE]; rfl
        obtain ⟨b0, hb0⟩ := hStep 0 (by omega)
        obtain ⟨b1, hb1⟩ := hStep 1 (by omega)
        obtain ⟨b2, hb2⟩ := hStep 2 (by omega)
        obtain ⟨b3, hb3⟩ := hStep 3 (by omega)
        exact ⟨b0 && b1 && b2 && b3, evalV3Expr_forall4_hi_bool (f + 9) envB "i" (.field (.var "pal") "band_count") loopBody b0 b1 b2 b3
          (by change ExtVal.u64 x.bc = .u64 4#64; rw [hbcE]) hb0 hb1 hb2 hb3⟩
    obtain ⟨bp, hbp⟩ := hPalLoop
    obtain ⟨bm, hbm⟩ := hloop
    have hbody := evalV3Expr_and (f + 11) envB _ _ _ _
      (evalV3Expr_and (f + 10) envB _ _ _ _
        (evalV3Expr_and (f + 9) envB _ _ _ _
          (evalV3Expr_and (f + 8) envB _ _ _ _
            (evalV3Expr_and (f + 7) envB _ _ _ _
              (evalV3Expr_and (f + 6) envB _ _ _ _ hc01 hc2) hc3) hc4) hc5) hbp) hbm
    refine ⟨decide (2 ≤ x.bc.toNat) && decide (x.bc.toNat ≤ 4) && decide (0 < x.rim) &&
            decide (x.rim < 32768) && decide (0 ≤ x.hyst) && decide (x.hyst ≤ 4096) && bp && bm, ?_, ?_⟩
    · rw [hcall]
      change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 11 + 1) envB body7) .bool = _
      rw [hbody]; rfl
    · intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ⟨hbc, ⟨ht.1.1.1.1.1.2, ht.1.1.1.1.2⟩, ⟨ht.1.1.1.2, ht.1.1.2⟩⟩
  · have hc01F : (decide (2 ≤ x.bc.toNat) && decide (x.bc.toNat ≤ 4)) = false := by
      apply Bool.eq_false_iff.mpr; intro ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact hbc ht
    rw [hc01F] at hc01
    have hbody : evalExtExpr (f + 12) envB body7 = .bool false :=
      evalV3Expr_and_false_l (f + 11) envB _ _
        (evalV3Expr_and_false_l (f + 10) envB _ _
          (evalV3Expr_and_false_l (f + 9) envB _ _
            (evalV3Expr_and_false_l (f + 8) envB _ _
              (evalV3Expr_and_false_l (f + 7) envB _ _
                (evalV3Expr_and_false_l (f + 6) envB _ _ hc01)))))
    refine ⟨false, ?_, fun h => by cases h⟩
    rw [hcall, hbody]; rfl

private theorem eval_quantize_band (f : Nat) (env : ExtEnv) (elum epal : ExtExpr) (x : OpticsIn)
    (hv : x.Valid)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hlum : evalExtExpr (f + 5) env elum = .fixed 65536 x.lum)
    (hpal : evalExtExpr (f + 5) env epal = x.paletteVal) :
    evalExtExpr (f + 6) env (.call "quantize_band" [elum, epal]) = .u64 (BitVec.ofNat 64 x.rawBand) := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 5) + 1) _ (.call "quantize_band" [elum, epal]) = _
  let envB : ExtEnv := {{ locals := [("lum", .fixed 65536 x.lum), ("pal", x.paletteVal)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have hcall : evalExtExpr ((f + 5) + 1)
      {{ locals := locs, vars := vars, oldVars := oldVars,
        defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
        enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
      (.call "quantize_band" [elum, epal]) =
      coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
        (evalExtExpr (f + 5) envB (opticsStreamSpec.defs[8]'(by decide)).body) .u64 := by
    conv => lhs; whnf
    conv => lhs; arg 2; whnf; dsimp only
    rw [hlum]; dsimp only
    conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
    rw [hpal]; dsimp only
    conv => lhs; arg 2; arg 2; whnf; dsimp only
    conv => lhs; arg 2; whnf; dsimp only
    rfl
  rw [hcall]
  have hbc : x.bc.toNat = 2 ∨ x.bc.toNat = 3 ∨ x.bc.toNat = 4 := by have := hv.hbc; omega
  let body : ExtExpr := .binOp .ge (.var "lum") (.index (.field (.var "pal") "thresholds") (.var "i"))
  have hstep0 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 0))) body = .bool (decide (x.t0 ≤ x.lum)) := rfl
  have hstep1 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 1))) body = .bool (decide (x.t1 ≤ x.lum)) := rfl
  have hstep2 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 2))) body = .bool (decide (x.t2 ≤ x.lum)) := rfl
  have hstep3 : evalExtExpr (f + 4) (envB.bind "i" (.u64 (BitVec.ofNat 64 3))) body = .bool (decide (x.t3 ≤ x.lum)) := rfl
  unfold OpticsIn.rawBand
  rcases hbc with h | h | h
  · have hbcEq : x.bc = 2#64 := BitVec.eq_of_toNat_eq h
    have hcnt := evalV3Expr_count2 (f + 3) envB "i" (.field (.var "pal") "band_count") body
      (decide (x.t0 ≤ x.lum)) (decide (x.t1 ≤ x.lum))
      (by change ExtVal.u64 x.bc = .u64 2#64; rw [hbcEq]) hstep0 hstep1
    change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (evalExtExpr (f + 5) envB (.countRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") body)) .u64 = _
    rw [hcnt]; change ExtVal.u64 _ = ExtVal.u64 _; congr 2; simp only [h]
    by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;> simp [h0, h1]
  · have hbcEq : x.bc = 3#64 := BitVec.eq_of_toNat_eq h
    have hcnt := evalV3Expr_count3 (f + 3) envB "i" (.field (.var "pal") "band_count") body
      (decide (x.t0 ≤ x.lum)) (decide (x.t1 ≤ x.lum)) (decide (x.t2 ≤ x.lum))
      (by change ExtVal.u64 x.bc = .u64 3#64; rw [hbcEq]) hstep0 hstep1 hstep2
    change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (evalExtExpr (f + 5) envB (.countRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") body)) .u64 = _
    rw [hcnt]; change ExtVal.u64 _ = ExtVal.u64 _; congr 2; simp only [h]
    by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;> by_cases h2 : x.t2 ≤ x.lum <;> simp [h0, h1, h2]
  · have hbcEq : x.bc = 4#64 := BitVec.eq_of_toNat_eq h
    have hcnt := evalV3Expr_count4 (f + 3) envB "i" (.field (.var "pal") "band_count") body
      (decide (x.t0 ≤ x.lum)) (decide (x.t1 ≤ x.lum)) (decide (x.t2 ≤ x.lum)) (decide (x.t3 ≤ x.lum))
      (by change ExtVal.u64 x.bc = .u64 4#64; rw [hbcEq]) hstep0 hstep1 hstep2 hstep3
    change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
      (evalExtExpr (f + 5) envB (.countRange "i" (.u64Lit 0#64) (.field (.var "pal") "band_count") body)) .u64 = _
    rw [hcnt]; change ExtVal.u64 _ = ExtVal.u64 _; congr 2; simp only [h]
    by_cases h0 : x.t0 ≤ x.lum <;> by_cases h1 : x.t1 ≤ x.lum <;> by_cases h2 : x.t2 ≤ x.lum <;> by_cases h3 : x.t3 ≤ x.lum <;> simp [h0, h1, h2, h3]

private theorem eval_is_silhouette_edge (f : Nat) (env : ExtEnv) (endotv epal : ExtExpr) (x : OpticsIn)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hnd : evalExtExpr (f + 4) env endotv = .fixed 65536 x.ndotv)
    (hpal : evalExtExpr (f + 4) env epal = x.paletteVal) :
    evalExtExpr (f + 5) env (.call "is_silhouette_edge" [endotv, epal]) = .bool x.isSil := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "is_silhouette_edge" [endotv, epal]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hnd]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hpal]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := {{ locals := [("ndotv", .fixed 65536 x.ndotv), ("pal", x.paletteVal)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have h1 : evalExtExpr (f + 3) envB (.binOp .ge (.var "ndotv") (.call "fixed_raw" [.u64Lit 0#64])) =
      .bool (decide (0 ≤ x.ndotv)) := rfl
  have h2 : evalExtExpr (f + 3) envB (.binOp .le (.var "ndotv") (.field (.var "pal") "rim_edge_cutoff")) =
      .bool (decide (x.ndotv ≤ x.rim)) := rfl
  have hand := evalV3Expr_and (f + 3) envB _ _ _ _ h1 h2
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL
    (evalExtExpr (f + 4) envB (.binOp .and (.binOp .ge (.var "ndotv") (.call "fixed_raw" [.u64Lit 0#64]))
      (.binOp .le (.var "ndotv") (.field (.var "pal") "rim_edge_cutoff")))) .bool = _
  rw [hand]; rfl

private theorem eval_temporally_coherent_true (f : Nat) (env : ExtEnv)
    (epb enb edel epal : ExtExpr) (x : OpticsIn)
    (hdefs : env.defs = opticsStreamSpec.defs)
    (hstructs : env.structs = opticsStreamSpec.structs)
    (henums : env.enums = [])
    (hpb : evalExtExpr (f + 4) env epb = .u64 x.pb)
    (hnb : evalExtExpr (f + 4) env enb = .u64 (BitVec.ofNat 64 x.band))
    (hdel : evalExtExpr (f + 4) env edel = .fixed 65536 (x.lum - x.pl))
    (hpal : evalExtExpr (f + 4) env epal = x.paletteVal) :
    evalExtExpr (f + 5) env (.call "temporally_coherent" [epb, enb, edel, epal]) = .bool true := by
  rcases env with ⟨locs, vars, oldVars, defs, structs, enums, te, cr, rf, ri, hk⟩
  dsimp only at hdefs hstructs henums; subst hdefs; subst hstructs; subst henums
  change evalExtExpr ((f + 4) + 1) _ (.call "temporally_coherent" [epb, enb, edel, epal]) = _
  conv => lhs; whnf
  conv => lhs; arg 2; whnf; dsimp only
  rw [hpb]; dsimp only
  conv => lhs; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hnb]; dsimp only
  conv => lhs; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hdel]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; arg 2; whnf; dsimp only
  rw [hpal]; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; arg 2; whnf; dsimp only
  conv => lhs; arg 2; whnf; dsimp only
  let envB : ExtEnv := {{ locals := [("prev_band", .u64 x.pb), ("next_band", .u64 (BitVec.ofNat 64 x.band)),
                                   ("lum_delta", .fixed 65536 (x.lum - x.pl)), ("pal", x.paletteVal)],
                         vars := vars, oldVars := oldVars,
                         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs,
                         enums := [], traceEffects := te, crnRules := cr, relateFwd := rf, relateInv := ri, hooks := hk }}
  have himp : evalExtExpr (f + 4) envB
      (.binOp .implies
        (.binOp .lt (.call "abs" [.var "lum_delta"]) (.field (.var "pal") "hysteresis"))
        (.binOp .eq (.var "next_band") (.var "prev_band"))) = .bool true := by
    refine evalV3Expr_implies_true (f + 3) envB _ _ (decide (Int.ofNat (x.lum - x.pl).natAbs < x.hyst)) rfl (fun hk => ?_)
    have hk' : Int.ofNat (x.lum - x.pl).natAbs < x.hyst := of_decide_eq_true hk
    have hband : x.band = x.pb.toNat := by unfold OpticsIn.band; rw [if_t hk']
    rw [evalV3Expr_eq_u64 (f + 2) envB (.var "next_band") (.var "prev_band") (BitVec.ofNat 64 x.band) x.pb rfl rfl]
    rw [hband, show BitVec.ofNat 64 x.pb.toNat = x.pb by simp, beq_self_eq_true]
  change coerceExtValToType opticsStreamSpec.structs [] EXT_TYPE_FUEL (evalExtExpr (f + 4) envB _) .bool = _
  rw [himp]; rfl

private theorem hasType_fixed65536_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 1) v (.fixed 65536) = true ↔
      ∃ r : Int, v = .fixed 65536 r ∧ I64.inSignedRange r := by
  cases v with
  | fixed s r =>
    unfold ExtVal.hasTypeBool
    simp only [Bool.and_eq_true, decide_eq_true_eq, inI64RangeBool_eq_true_iff]
    constructor
    · rintro ⟨⟨_, rfl⟩, hlo, hhi⟩
      exact ⟨r, rfl, by unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT; omega⟩
    · rintro ⟨r', h, hr⟩; cases h
      unfold I64.inSignedRange I64.MIN_INT I64.MAX_INT at hr
      exact ⟨⟨by decide, rfl⟩, by omega, by omega⟩
  | _ =>
    constructor
    · intro h; unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, h, _⟩; cases h

private theorem hasType_vec3_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 2) v (.named "Vec3") = true ↔
      ∃ x y z : Int, v = vec3Val x y z ∧ I64.inSignedRange x ∧ I64.inSignedRange y ∧ I64.inSignedRange z := by
  cases v with
  | structVal sn fs =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) (.structVal sn fs) (.named "Vec3") = true ↔ _
    unfold ExtVal.hasTypeBool
    have hf : opticsStreamSpec.structs.find? (fun s => s.name == "Vec3") =
        some {{ name := "Vec3", isLinear := false, fields := [("x", .fixed 65536), ("y", .fixed 65536), ("z", .fixed 65536)] }} := rfl
    rw [hf]; dsimp only
    constructor
    · intro h
      rcases fs with _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨⟨k3, v3⟩, _ | _⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at h
      all_goals try (exact absurd h Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, rfl, h3⟩ := h
      obtain ⟨x, rfl, hx⟩ := (hasType_fixed65536_iff fuel v1).mp h1
      obtain ⟨y, rfl, hy⟩ := (hasType_fixed65536_iff fuel v2).mp h2
      obtain ⟨z, rfl, hz⟩ := (hasType_fixed65536_iff fuel v3).mp h3
      exact ⟨x, y, z, rfl, hx, hy, hz⟩
    · rintro ⟨x, y, z, h, hx, hy, hz⟩; cases h
      simp only [allZip2, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨(hasType_fixed65536_iff fuel _).mpr ⟨x, rfl, hx⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨y, rfl, hy⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨z, rfl, hz⟩⟩
  | _ =>
    constructor
    · intro h; change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) _ (.named "Vec3") = true at h
      unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, _, _, h, _⟩; cases h

private theorem hasType_rgb_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 2) v (.named "SpectrumRGB") = true ↔
      ∃ r g b : Int, v = rgbVal r g b ∧ I64.inSignedRange r ∧ I64.inSignedRange g ∧ I64.inSignedRange b := by
  cases v with
  | structVal sn fs =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) (.structVal sn fs) (.named "SpectrumRGB") = true ↔ _
    unfold ExtVal.hasTypeBool
    have hf : opticsStreamSpec.structs.find? (fun s => s.name == "SpectrumRGB") =
        some {{ name := "SpectrumRGB", isLinear := false, fields := [("r", .fixed 65536), ("g", .fixed 65536), ("b", .fixed 65536)] }} := rfl
    rw [hf]; dsimp only
    constructor
    · intro h
      rcases fs with _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨⟨k3, v3⟩, _ | _⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at h
      all_goals try (exact absurd h Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, rfl, h3⟩ := h
      obtain ⟨r, rfl, hr⟩ := (hasType_fixed65536_iff fuel v1).mp h1
      obtain ⟨g, rfl, hg⟩ := (hasType_fixed65536_iff fuel v2).mp h2
      obtain ⟨b, rfl, hb⟩ := (hasType_fixed65536_iff fuel v3).mp h3
      exact ⟨r, g, b, rfl, hr, hg, hb⟩
    · rintro ⟨r, g, b, h, hr, hg, hb⟩; cases h
      simp only [allZip2, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨(hasType_fixed65536_iff fuel _).mpr ⟨r, rfl, hr⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨g, rfl, hg⟩,
             (hasType_fixed65536_iff fuel _).mpr ⟨b, rfl, hb⟩⟩
  | _ =>
    constructor
    · intro h; change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 1) + 1) _ (.named "SpectrumRGB") = true at h
      unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, _, _, h, _⟩; cases h

private theorem hasType_mat_iff (fuel : Nat) (v : ExtVal) :
    ExtVal.hasTypeBool opticsStreamSpec.structs [] (fuel + 3) v (.named "MaterialPBR") = true ↔
      ∃ ar ag ab rough met : Int, v = matVal ar ag ab rough met ∧
        I64.inSignedRange ar ∧ I64.inSignedRange ag ∧ I64.inSignedRange ab ∧
        I64.inSignedRange rough ∧ I64.inSignedRange met := by
  cases v with
  | structVal sn fs =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 2) + 1) (.structVal sn fs) (.named "MaterialPBR") = true ↔ _
    unfold ExtVal.hasTypeBool
    have hf : opticsStreamSpec.structs.find? (fun s => s.name == "MaterialPBR") =
        some {{ name := "MaterialPBR", isLinear := false,
               fields := [("albedo", .named "SpectrumRGB"), ("roughness", .fixed 65536), ("metallic", .fixed 65536)] }} := rfl
    rw [hf]; dsimp only
    constructor
    · intro h
      rcases fs with _ | ⟨⟨k1, v1⟩, _ | ⟨⟨k2, v2⟩, _ | ⟨⟨k3, v3⟩, _ | _⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at h
      all_goals try (exact absurd h Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, h1⟩, ⟨rfl, h2⟩, rfl, h3⟩ := h
      obtain ⟨ar, ag, ab, rfl, har, hag, hab⟩ := (hasType_rgb_iff fuel v1).mp h1
      obtain ⟨rough, rfl, hro⟩ := (hasType_fixed65536_iff (fuel + 1) v2).mp h2
      obtain ⟨met, rfl, hme⟩ := (hasType_fixed65536_iff (fuel + 1) v3).mp h3
      exact ⟨ar, ag, ab, rough, met, rfl, har, hag, hab, hro, hme⟩
    · rintro ⟨ar, ag, ab, rough, met, h, har, hag, hab, hro, hme⟩; cases h
      simp only [allZip2, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
      exact ⟨(hasType_rgb_iff fuel _).mpr ⟨ar, ag, ab, rfl, har, hag, hab⟩,
             (hasType_fixed65536_iff (fuel + 1) _).mpr ⟨rough, rfl, hro⟩,
             (hasType_fixed65536_iff (fuel + 1) _).mpr ⟨met, rfl, hme⟩⟩
  | _ =>
    constructor
    · intro h; change ExtVal.hasTypeBool opticsStreamSpec.structs [] ((fuel + 2) + 1) _ (.named "MaterialPBR") = true at h
      unfold ExtVal.hasTypeBool at h; cases h
    · rintro ⟨_, _, _, _, _, h, _⟩; cases h

private theorem unpack_optics_types (st inp : List ExtVal)
    (hst : extStatesMatchVals opticsStreamSpec.structs [] opticsStreamSpec.states st)
    (hin : extDeclsMatchVals opticsStreamSpec.structs [] opticsStreamSpec.inputs inp) :
    ∃ x : OpticsIn, st = x.stVals ∧ inp = x.inVals ∧
      I64.inSignedRange x.pl ∧
      I64.inSignedRange x.t0 ∧ I64.inSignedRange x.t1 ∧ I64.inSignedRange x.t2 ∧ I64.inSignedRange x.t3 := by
  obtain ⟨hstLen, hstTy⟩ := hst
  obtain ⟨hinLen, hinTy⟩ := hin
  rcases st with _ | ⟨vpb, _ | ⟨vpl, _ | ⟨vfi, _ | _⟩⟩⟩
  all_goals try (simp [opticsStreamSpec] at hstLen)
  rcases inp with _ | ⟨vsamp, _ | ⟨vpal, _ | _⟩⟩
  all_goals try (simp [opticsStreamSpec] at hinLen)
  have hpbTy := hstTy 0 (by decide) (by simp)
  have hplTy := hstTy 1 (by decide) (by simp)
  have hfiTy := hstTy 2 (by decide) (by simp)
  cases vpb with | u64 pb => _ | _ => cases hpbTy
  obtain ⟨pl, rfl, hplR⟩ := (hasType_fixed65536_iff 31 vpl).mp hplTy
  cases vfi with | u64 fi => _ | _ => cases hfiTy
  have hsampTy := hinTy 0 (by decide) (by simp)
  cases vsamp with
  | structVal snS fsS =>
    change ExtVal.hasTypeBool opticsStreamSpec.structs [] 32 (.structVal snS fsS) (.named "SurfaceSample") = true at hsampTy
    unfold ExtVal.hasTypeBool at hsampTy
    have hfS : opticsStreamSpec.structs.find? (fun s => s.name == "SurfaceSample") =
        some {{ name := "SurfaceSample", isLinear := false,
               fields := [("normal", .named "Vec3"), ("view_dir", .named "Vec3"), ("light_dir", .named "Vec3"),
                          ("light_rad", .named "SpectrumRGB"), ("mat", .named "MaterialPBR")] }} := rfl
    rw [hfS] at hsampTy; dsimp only at hsampTy
    rcases fsS with _ | ⟨⟨kn, vn⟩, _ | ⟨⟨kv, vv⟩, _ | ⟨⟨kl, vl⟩, _ | ⟨⟨klr, vlr⟩, _ | ⟨⟨km, vm⟩, _ | _⟩⟩⟩⟩⟩
    all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at hsampTy
    all_goals try (exact absurd hsampTy Bool.false_ne_true)
    obtain ⟨rfl, ⟨rfl, htn⟩, ⟨rfl, htv⟩, ⟨rfl, htl⟩, ⟨rfl, htlr⟩, rfl, htm⟩ := hsampTy
    obtain ⟨nx, ny, nz, rfl, _, _, _⟩ := (hasType_vec3_iff 29 vn).mp htn
    obtain ⟨vx, vy, vz, rfl, _, _, _⟩ := (hasType_vec3_iff 29 vv).mp htv
    obtain ⟨lx, ly, lz, rfl, _, _, _⟩ := (hasType_vec3_iff 29 vl).mp htl
    obtain ⟨lr, lg, lb, rfl, _, _, _⟩ := (hasType_rgb_iff 29 vlr).mp htlr
    obtain ⟨ar, ag, ab, rough, met, rfl, _, _, _, _, _⟩ := (hasType_mat_iff 28 vm).mp htm
    have hpalTy := hinTy 1 (by decide) (by simp)
    cases vpal with
    | structVal snP fsP =>
      change ExtVal.hasTypeBool opticsStreamSpec.structs [] 32 (.structVal snP fsP) (.named "CelPalette") = true at hpalTy
      unfold ExtVal.hasTypeBool at hpalTy
      have hfP : opticsStreamSpec.structs.find? (fun s => s.name == "CelPalette") =
          some {{ name := "CelPalette", isLinear := false,
                 fields := [("band_count", .u64), ("thresholds", .array (.fixed 65536) 4 4),
                            ("palette", .array (.named "SpectrumRGB") 4 4),
                            ("rim_edge_cutoff", .fixed 65536), ("hysteresis", .fixed 65536)] }} := rfl
      rw [hfP] at hpalTy; dsimp only at hpalTy
      rcases fsP with _ | ⟨⟨kbc, vbc⟩, _ | ⟨⟨kth, vth⟩, _ | ⟨⟨kpl, vpalArr⟩, _ | ⟨⟨krim, vrim⟩, _ | ⟨⟨khyst, vhyst⟩, _ | _⟩⟩⟩⟩⟩
      all_goals simp only [allZip2, Bool.and_eq_true, beq_iff_eq, Bool.and_true, Bool.and_false] at hpalTy
      all_goals try (exact absurd hpalTy Bool.false_ne_true)
      obtain ⟨rfl, ⟨rfl, htbc⟩, ⟨rfl, htth⟩, ⟨rfl, htpal⟩, ⟨rfl, htrim⟩, rfl, hthyst⟩ := hpalTy
      cases vbc with | u64 bc => _ | _ => cases htbc
      obtain ⟨rim, rfl, _⟩ := (hasType_fixed65536_iff 30 vrim).mp htrim
      obtain ⟨hyst, rfl, _⟩ := (hasType_fixed65536_iff 30 vhyst).mp hthyst
      cases vth with | arr ths => _ | _ => cases htth
      unfold ExtVal.hasTypeBool at htth
      rcases ths with _ | ⟨vt0, _ | ⟨vt1, _ | ⟨vt2, _ | ⟨vt3, _ | _⟩⟩⟩⟩
      all_goals simp only [List.length_nil, List.length_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at htth
      all_goals try (omega)
      obtain ⟨_, ht0b, ht1b, ht2b, ht3b⟩ := htth
      obtain ⟨t0, rfl, ht0⟩ := (hasType_fixed65536_iff 29 vt0).mp ht0b
      obtain ⟨t1, rfl, ht1⟩ := (hasType_fixed65536_iff 29 vt1).mp ht1b
      obtain ⟨t2, rfl, ht2⟩ := (hasType_fixed65536_iff 29 vt2).mp ht2b
      obtain ⟨t3, rfl, ht3⟩ := (hasType_fixed65536_iff 29 vt3).mp ht3b
      cases vpalArr with | arr pals => _ | _ => cases htpal
      unfold ExtVal.hasTypeBool at htpal
      rcases pals with _ | ⟨vp0, _ | ⟨vp1, _ | ⟨vp2, _ | ⟨vp3, _ | _⟩⟩⟩⟩
      all_goals simp only [List.length_nil, List.length_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at htpal
      all_goals try (omega)
      obtain ⟨_, hp0b, hp1b, hp2b, hp3b⟩ := htpal
      obtain ⟨p0r, p0g, p0b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp0).mp hp0b
      obtain ⟨p1r, p1g, p1b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp1).mp hp1b
      obtain ⟨p2r, p2g, p2b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp2).mp hp2b
      obtain ⟨p3r, p3g, p3b, rfl, _, _, _⟩ := (hasType_rgb_iff 28 vp3).mp hp3b
      let x : OpticsIn :=
        {{ pb := pb, pl := pl, fi := fi, nx := nx, ny := ny, nz := nz, vx := vx, vy := vy, vz := vz,
          lx := lx, ly := ly, lz := lz, lr := lr, lg := lg, lb := lb, ar := ar, ag := ag, ab := ab,
          rough := rough, met := met, bc := bc, t0 := t0, t1 := t1, t2 := t2, t3 := t3,
          p0r := p0r, p0g := p0g, p0b := p0b, p1r := p1r, p1g := p1g, p1b := p1b,
          p2r := p2r, p2g := p2g, p2b := p2b, p3r := p3r, p3g := p3g, p3b := p3b, rim := rim, hyst := hyst }}
      exact ⟨x, rfl, rfl, hplR, ht0, ht1, ht2, ht3⟩
    | _ => cases hpalTy
  | _ => cases hsampTy

private theorem optics_params_valid :
    extParamsValid opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks := by
  intro p hp
  simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨.fixed 65536 65536, rfl, rfl⟩
  · exact ⟨.rat 1 256, rfl, rfl⟩

private theorem unpack_optics_domain (st inp : List ExtVal) (tape : EntropyTape)
    (hdom : extStreamDomain opticsStreamSpec st physicsDomainHooks)
    (hadm : extStreamInputsAdmissible opticsStreamSpec st inp (some tape) physicsDomainHooks) :
    ∃ x : OpticsIn, st = x.stVals ∧ inp = x.inVals ∧ x.Valid := by
  obtain ⟨_, hstM, hinv⟩ := hdom
  obtain ⟨hinM, hreq, _⟩ := hadm
  obtain ⟨x, rfl, rfl, _, ht0, ht1, ht2, ht3⟩ := unpack_optics_types st inp hstM hinM
  have hinv0 := hinv (opticsStreamSpec.invariants[0]'(by decide)) (List.getElem_mem _)
  have hinv1 := hinv (opticsStreamSpec.invariants[1]'(by decide)) (List.getElem_mem _)
  have hreq0 := hreq (opticsStreamSpec.requires[0]'(by decide)) (List.getElem_mem _)
  have hreq1 := hreq (opticsStreamSpec.requires[1]'(by decide)) (List.getElem_mem _)
  have hreq2 := hreq (opticsStreamSpec.requires[2]'(by decide)) (List.getElem_mem _)
  have hreq3 := hreq (opticsStreamSpec.requires[3]'(by decide)) (List.getElem_mem _)
  have hreq4 := hreq (opticsStreamSpec.requires[4]'(by decide)) (List.getElem_mem _)
  have hreq5 := hreq (opticsStreamSpec.requires[5]'(by decide)) (List.getElem_mem _)
  have hreq6 := hreq (opticsStreamSpec.requires[6]'(by decide)) (List.getElem_mem _)
  have hreq7 := hreq (opticsStreamSpec.requires[7]'(by decide)) (List.getElem_mem _)
  have hpb4 : x.pb.toNat < 4 := by
    change ExtVal.bool (decide (Int.ofNat x.pb.toNat < Int.ofNat (4#64 : Word).toNat)) = ExtVal.bool true at hinv0
    rw [ExtVal.bool.injEq, decide_eq_true_eq, ofNat_lt_ofNat] at hinv0
    have h4 : (4#64 : Word).toNat = 4 := rfl; omega
  have hplB : 0 ≤ x.pl ∧ x.pl ≤ 1048576 := by
    change evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.stVals none physicsDomainHooks)
      (.binOp .and
        (.binOp .ge (.var "prev_lum") (.call "fixed_raw" [.u64Lit 0#64]))
        (.binOp .le (.var "prev_lum") (.call "fixed_raw" [.u64Lit 1048576#64]))) = ExtVal.bool true at hinv1
    obtain ⟨h1, h2⟩ := evalV3Expr_and_eq_true 255 _ _ _ hinv1
    change ExtVal.bool (decide (0 ≤ x.pl)) = ExtVal.bool true at h1
    change ExtVal.bool (decide (x.pl ≤ 1048576)) = ExtVal.bool true at h2
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩
  let entBs := extEntropyBindings opticsStreamSpec.entropies (some tape)
  let paramBs := evalExtParams opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks
  let stBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.stVals
  let inBs := opticsStreamSpec.inputs.zipWith (fun p v => (p.name, v)) x.inVals
  let envReq : ExtEnv :=
    {{ locals := inBs, vars := stBs ++ entBs ++ paramBs, oldVars := stBs ++ entBs ++ paramBs,
       defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs, enums := [], hooks := physicsDomainHooks }}
  have hunitReq : lookupStr envReq.vars "UNIT_ONE" = some (.fixed 65536 65536) := rfl
  have hpalReq : (2 ≤ x.bc.toNat ∧ x.bc.toNat ≤ 4) ∧ (0 < x.rim ∧ x.rim < 32768) ∧ (0 ≤ x.hyst ∧ x.hyst ≤ 4096) := by
    change evalExtExpr 256 envReq (.call "valid_cel_palette" [.var "palette"]) = .bool true at hreq0
    obtain ⟨b, hb, hbt⟩ := eval_valid_cel_palette_bool 243 envReq (.var "palette") x rfl rfl rfl hunitReq rfl
    rw [hb, ExtVal.bool.injEq] at hreq0
    exact hbt hreq0
  have hmatReq : (0 ≤ x.ar ∧ x.ar ≤ 65536) ∧ (0 ≤ x.ag ∧ x.ag ≤ 65536) ∧ (0 ≤ x.ab ∧ x.ab ≤ 65536) ∧
      (1024 ≤ x.rough ∧ x.rough ≤ 65536) ∧ (0 ≤ x.met ∧ x.met ≤ 65536) := by
    change evalExtExpr 256 envReq (.call "energy_conserving_brdf" [.field (.var "sample") "mat"]) = .bool true at hreq1
    rw [eval_energy_conserving_brdf 244 envReq _ x.ar x.ag x.ab x.rough x.met rfl rfl rfl hunitReq rfl] at hreq1
    simp only [ExtVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at hreq1
    exact ⟨hreq1.1.1.1.1.1, hreq1.1.1.1.1.2, hreq1.1.1.1.2, ⟨hreq1.1.1.2, hreq1.1.2⟩, hreq1.2⟩
  have hpbBc : x.pb.toNat < x.bc.toNat := by
    change ExtVal.bool (decide (Int.ofNat x.pb.toNat < Int.ofNat x.bc.toNat)) = ExtVal.bool true at hreq2
    rw [ExtVal.bool.injEq, decide_eq_true_eq, ofNat_lt_ofNat] at hreq2; exact hreq2
  have habs65 : ∀ z : Int, Int.ofNat z.natAbs ≤ 65536 → -65536 ≤ z ∧ z ≤ 65536 := by
    intro z hz
    cases z with
    | ofNat n =>
      change (n : Int) ≤ 65536 at hz
      change -65536 ≤ (n : Int) ∧ (n : Int) ≤ 65536; omega
    | negSucc n =>
      change ((n + 1 : Nat) : Int) ≤ 65536 at hz
      change -65536 ≤ -((n + 1 : Nat) : Int) ∧ -((n + 1 : Nat) : Int) ≤ 65536; omega
  have hnormReq : (-65536 ≤ x.nx ∧ x.nx ≤ 65536) ∧ (-65536 ≤ x.ny ∧ x.ny ≤ 65536) ∧ (-65536 ≤ x.nz ∧ x.nz ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "normal") "x"]) (.call "fixed_raw" [.u64Lit 65536#64]))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "normal") "y"]) (.call "fixed_raw" [.u64Lit 65536#64])))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "normal") "z"]) (.call "fixed_raw" [.u64Lit 65536#64]))) = ExtVal.bool true at hreq3
    obtain ⟨h12, hz⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq3
    obtain ⟨hx, hy⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    change ExtVal.bool (decide (Int.ofNat x.nx.natAbs ≤ 65536)) = ExtVal.bool true at hx
    change ExtVal.bool (decide (Int.ofNat x.ny.natAbs ≤ 65536)) = ExtVal.bool true at hy
    change ExtVal.bool (decide (Int.ofNat x.nz.natAbs ≤ 65536)) = ExtVal.bool true at hz
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hx hy hz
    exact ⟨habs65 x.nx hx, habs65 x.ny hy, habs65 x.nz hz⟩
  have hviewReq : (-65536 ≤ x.vx ∧ x.vx ≤ 65536) ∧ (-65536 ≤ x.vy ∧ x.vy ≤ 65536) ∧ (-65536 ≤ x.vz ∧ x.vz ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "view_dir") "x"]) (.call "fixed_raw" [.u64Lit 65536#64]))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "view_dir") "y"]) (.call "fixed_raw" [.u64Lit 65536#64])))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "view_dir") "z"]) (.call "fixed_raw" [.u64Lit 65536#64]))) = ExtVal.bool true at hreq4
    obtain ⟨h12, hz⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq4
    obtain ⟨hx, hy⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    change ExtVal.bool (decide (Int.ofNat x.vx.natAbs ≤ 65536)) = ExtVal.bool true at hx
    change ExtVal.bool (decide (Int.ofNat x.vy.natAbs ≤ 65536)) = ExtVal.bool true at hy
    change ExtVal.bool (decide (Int.ofNat x.vz.natAbs ≤ 65536)) = ExtVal.bool true at hz
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hx hy hz
    exact ⟨habs65 x.vx hx, habs65 x.vy hy, habs65 x.vz hz⟩
  have hlightReq : (-65536 ≤ x.lx ∧ x.lx ≤ 65536) ∧ (-65536 ≤ x.ly ∧ x.ly ≤ 65536) ∧ (-65536 ≤ x.lz ∧ x.lz ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "light_dir") "x"]) (.call "fixed_raw" [.u64Lit 65536#64]))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "light_dir") "y"]) (.call "fixed_raw" [.u64Lit 65536#64])))
        (.binOp .le (.call "abs" [.field (.field (.var "sample") "light_dir") "z"]) (.call "fixed_raw" [.u64Lit 65536#64]))) = ExtVal.bool true at hreq5
    obtain ⟨h12, hz⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq5
    obtain ⟨hx, hy⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    change ExtVal.bool (decide (Int.ofNat x.lx.natAbs ≤ 65536)) = ExtVal.bool true at hx
    change ExtVal.bool (decide (Int.ofNat x.ly.natAbs ≤ 65536)) = ExtVal.bool true at hy
    change ExtVal.bool (decide (Int.ofNat x.lz.natAbs ≤ 65536)) = ExtVal.bool true at hz
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hx hy hz
    exact ⟨habs65 x.lx hx, habs65 x.ly hy, habs65 x.lz hz⟩
  have hlrReq : (0 ≤ x.lr ∧ x.lr ≤ 65536) ∧ (0 ≤ x.lg ∧ x.lg ≤ 65536) ∧ (0 ≤ x.lb ∧ x.lb ≤ 65536) := by
    change evalExtExpr 256 envReq
      (.binOp .and (.binOp .and
        (.call "unit_channel" [.field (.field (.var "sample") "light_rad") "r"])
        (.call "unit_channel" [.field (.field (.var "sample") "light_rad") "g"]))
        (.call "unit_channel" [.field (.field (.var "sample") "light_rad") "b"])) = ExtVal.bool true at hreq6
    obtain ⟨h12, hb⟩ := evalV3Expr_and_eq_true 255 _ _ _ hreq6
    obtain ⟨hr, hg⟩ := evalV3Expr_and_eq_true 254 _ _ _ h12
    rw [eval_unit_channel 249 envReq _ x.lr rfl rfl rfl hunitReq rfl] at hr
    rw [eval_unit_channel 249 envReq _ x.lg rfl rfl rfl hunitReq rfl] at hg
    rw [eval_unit_channel 250 envReq _ x.lb rfl rfl rfl hunitReq rfl] at hb
    rw [ExtVal.bool.injEq, decide_eq_true_eq] at hr hg hb
    exact ⟨hr, hg, hb⟩
  have hpalCols :
      (0 ≤ x.p0r ∧ x.p0r ≤ 65536) ∧ (0 ≤ x.p0g ∧ x.p0g ≤ 65536) ∧ (0 ≤ x.p0b ∧ x.p0b ≤ 65536) ∧
      (0 ≤ x.p1r ∧ x.p1r ≤ 65536) ∧ (0 ≤ x.p1g ∧ x.p1g ≤ 65536) ∧ (0 ≤ x.p1b ∧ x.p1b ≤ 65536) ∧
      (0 ≤ x.p2r ∧ x.p2r ≤ 65536) ∧ (0 ≤ x.p2g ∧ x.p2g ≤ 65536) ∧ (0 ≤ x.p2b ∧ x.p2b ≤ 65536) ∧
      (0 ≤ x.p3r ∧ x.p3r ≤ 65536) ∧ (0 ≤ x.p3g ∧ x.p3g ≤ 65536) ∧ (0 ≤ x.p3b ∧ x.p3b ≤ 65536) := by
    let bodyR : ExtExpr :=
      .binOp .and (.binOp .and
        (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "r"])
        (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "g"]))
        (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "b"])
    have hreq7' : evalExtExpr (254 + 2) envReq (.forallRange "b" (.u64Lit 0#64) (.u64Lit 4#64) bodyR) = ExtVal.bool true := hreq7
    have h0 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 0))) bodyR =
        .bool (decide (0 ≤ x.p0r ∧ x.p0r ≤ 65536) && decide (0 ≤ x.p0g ∧ x.p0g ≤ 65536) && decide (0 ≤ x.p0b ∧ x.p0b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p0r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p0g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p0b rfl rfl rfl hunitReq rfl)
    have h1 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 1))) bodyR =
        .bool (decide (0 ≤ x.p1r ∧ x.p1r ≤ 65536) && decide (0 ≤ x.p1g ∧ x.p1g ≤ 65536) && decide (0 ≤ x.p1b ∧ x.p1b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p1r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p1g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p1b rfl rfl rfl hunitReq rfl)
    have h2 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 2))) bodyR =
        .bool (decide (0 ≤ x.p2r ∧ x.p2r ≤ 65536) && decide (0 ≤ x.p2g ∧ x.p2g ≤ 65536) && decide (0 ≤ x.p2b ∧ x.p2b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p2r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p2g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p2b rfl rfl rfl hunitReq rfl)
    have h3 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 3))) bodyR =
        .bool (decide (0 ≤ x.p3r ∧ x.p3r ≤ 65536) && decide (0 ≤ x.p3g ∧ x.p3g ≤ 65536) && decide (0 ≤ x.p3b ∧ x.p3b ≤ 65536)) :=
      evalV3Expr_and 254 _ _ _ _ _
        (evalV3Expr_and 253 _ _ _ _ _
          (eval_unit_channel 248 _ _ x.p3r rfl rfl rfl hunitReq rfl)
          (eval_unit_channel 248 _ _ x.p3g rfl rfl rfl hunitReq rfl))
        (eval_unit_channel 249 _ _ x.p3b rfl rfl rfl hunitReq rfl)
    rw [evalV3Expr_forall4_bool 254 envReq "b" bodyR _ _ _ _ h0 h1 h2 h3] at hreq7'
    simp only [ExtVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq] at hreq7'
    exact ⟨hreq7'.1.1.1.1.1, hreq7'.1.1.1.1.2, hreq7'.1.1.1.2,
           hreq7'.1.1.2.1.1, hreq7'.1.1.2.1.2, hreq7'.1.1.2.2,
           hreq7'.1.2.1.1, hreq7'.1.2.1.2, hreq7'.1.2.2,
           hreq7'.2.1.1, hreq7'.2.1.2, hreq7'.2.2⟩
  exact ⟨x, rfl, rfl,
    {{ hpb4 := hpb4, hpbBc := hpbBc, hpl := hplB,
      hnx := hnormReq.1, hny := hnormReq.2.1, hnz := hnormReq.2.2,
      hvx := hviewReq.1, hvy := hviewReq.2.1, hvz := hviewReq.2.2,
      hlx := hlightReq.1, hly := hlightReq.2.1, hlz := hlightReq.2.2,
      hlr := hlrReq.1, hlg := hlrReq.2.1, hlb := hlrReq.2.2,
      har := hmatReq.1, hag := hmatReq.2.1, hab := hmatReq.2.2.1,
      hrough := hmatReq.2.2.2.1, hmet := hmatReq.2.2.2.2,
      hbc := hpalReq.1, ht0 := ht0, ht1 := ht1, ht2 := ht2, ht3 := ht3,
      hp0r := hpalCols.1, hp0g := hpalCols.2.1, hp0b := hpalCols.2.2.1,
      hp1r := hpalCols.2.2.2.1, hp1g := hpalCols.2.2.2.2.1, hp1b := hpalCols.2.2.2.2.2.1,
      hp2r := hpalCols.2.2.2.2.2.2.1, hp2g := hpalCols.2.2.2.2.2.2.2.1, hp2b := hpalCols.2.2.2.2.2.2.2.2.1,
      hp3r := hpalCols.2.2.2.2.2.2.2.2.2.1, hp3g := hpalCols.2.2.2.2.2.2.2.2.2.2.1, hp3b := hpalCols.2.2.2.2.2.2.2.2.2.2.2,
      hrim := hpalReq.2.1, hhyst := hpalReq.2.2 }}⟩

private theorem postSt_domain (x : OpticsIn) (hv : x.Valid) :
    extStreamDomain opticsStreamSpec x.postStVals physicsDomainHooks := by
  have hb := (optics_band_lt x hv).2
  have hl := optics_lum_bounds x hv
  have hbt : (BitVec.ofNat 64 x.band).toNat = x.band := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨optics_params_valid, ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [opticsStreamSpec] at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · rfl
    · exact (hasType_fixed65536_iff 31 _).mpr ⟨x.lum, rfl, inSignedRange_of_bounds _ (by omega) (by omega)⟩
    · rfl
  · simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with rfl | rfl
    · change evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks) (.binOp .lt (.var "prev_band") (.u64Lit 4#64)) = .bool true
      have hev : evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks) (.binOp .lt (.var "prev_band") (.u64Lit 4#64)) =
          .bool (decide (Int.ofNat (BitVec.ofNat 64 x.band).toNat < Int.ofNat (4#64 : Word).toNat)) := rfl
      rw [hev, ExtVal.bool.injEq, decide_eq_true_eq, ofNat_lt_ofNat, hbt]
      have h4 : (4#64 : Word).toNat = 4 := rfl
      omega
    · change evalExtExpr 256 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks)
        (.binOp .and
          (.binOp .ge (.var "prev_lum") (.call "fixed_raw" [.u64Lit 0#64]))
          (.binOp .le (.var "prev_lum") (.call "fixed_raw" [.u64Lit 1048576#64]))) = .bool true
      have hge : evalExtExpr 255 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks)
          (.binOp .ge (.var "prev_lum") (.call "fixed_raw" [.u64Lit 0#64])) = .bool (decide (0 ≤ x.lum)) := rfl
      have hle : evalExtExpr 255 (extStreamStateEnv opticsStreamSpec x.postStVals none physicsDomainHooks)
          (.binOp .le (.var "prev_lum") (.call "fixed_raw" [.u64Lit 1048576#64])) = .bool (decide (x.lum ≤ 1048576)) := rfl
      rw [evalV3Expr_and 255 _ _ _ _ _ hge hle, ExtVal.bool.injEq, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      omega

private theorem v3ValEqAux_rgb_refl (r g b : Int) :
    extValEqAux 32 (rgbVal r g b) (rgbVal r g b) = some true := by
  have h1 : ∀ z : Int, extValEqAux 31 (.fixed 65536 z) (.fixed 65536 z) = some true := fun z => by
    unfold extValEqAux; simp
  unfold rgbVal; unfold extValEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold extValEqAux.extFieldListEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
  unfold extValEqAux.extFieldListEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
  unfold extValEqAux.extFieldListEqAux; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h1]
  unfold extValEqAux.extFieldListEqAux; rfl

private theorem optics_step_valid (x : OpticsIn) (hv : x.Valid) (tape : EntropyTape) :
    extStreamStepValid opticsStreamSpec x.stVals x.inVals x.postStVals x.outVals (some tape) [] physicsDomainHooks := by
  obtain ⟨hrr, hrg, hrb⟩ := optics_rad_bounds x hv
  have hl := optics_lum_bounds x hv
  obtain ⟨hpr, hpg, hpb⟩ := optics_pix_bounds x hv
  have hblt := optics_band_lt x hv
  have hclt := optics_clampedBand_lt x hv
  have hrawLe := optics_rawBand_le_bc x hv
  have hbcB := hv.hbc
  have hbt : (BitVec.ofNat 64 x.band).toNat = x.band := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrawt : (BitVec.ofNat 64 x.rawBand).toNat = x.rawBand := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨(postSt_domain x hv).2.1, ⟨rfl, fun i hi _ => ?_⟩, fun ens hens => by simp [opticsStreamSpec] at hens, Or.inr ?_⟩
  · have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [opticsStreamSpec] at hi; omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · exact (hasType_rgb_iff 30 _).mpr ⟨x.radR, x.radG, x.radB, rfl,
        inSignedRange_of_bounds _ (by omega) (by omega), inSignedRange_of_bounds _ (by omega) (by omega),
        inSignedRange_of_bounds _ (by omega) (by omega)⟩
    · exact (hasType_rgb_iff 30 _).mpr ⟨x.pixR, x.pixG, x.pixB, rfl,
        inSignedRange_of_bounds _ (by omega) (by omega), inSignedRange_of_bounds _ (by omega) (by omega),
        inSignedRange_of_bounds _ (by omega) (by omega)⟩
    · rfl
    · change (inI64RangeBool x.lum && decide (0 < 65536 ∧ 65536 < 2 ^ 64 ∧ 0 < 256)) = true
      rw [(inI64RangeBool_eq_true_iff x.lum).mpr ⟨by omega, by omega⟩]; rfl
  · let paramBs := evalExtParams opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks
    let entBs := extEntropyBindings opticsStreamSpec.entropies (some tape)
    let oldStBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.stVals
    let newStBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.postStVals
    let inBs := opticsStreamSpec.inputs.zipWith (fun p v => (p.name, v)) x.inVals
    let outBs := opticsStreamSpec.outputs.zipWith (fun p v => (p.name, v)) x.outVals
    let envPre : ExtEnv :=
      {{ locals := outBs ++ inBs, vars := oldStBs ++ entBs ++ paramBs, oldVars := oldStBs ++ entBs ++ paramBs,
         defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs, enums := [], hooks := physicsDomainHooks }}
    let env1 : ExtEnv := {{ envPre with vars := updateStr envPre.vars "prev_band" (.u64 (BitVec.ofNat 64 x.band)) }}
    let env2 : ExtEnv := {{ env1 with vars := updateStr env1.vars "prev_lum" (.fixed 65536 x.lum) }}
    let envFinal : ExtEnv := {{ env2 with vars := updateStr env2.vars "frame_index" (.u64 (x.fi + 1#64)) }}
    let envPost : ExtEnv :=
      {{ envFinal with vars := newStBs ++ entBs ++ paramBs, oldVars := oldStBs ++ entBs ++ paramBs }}
    have hunitPost : lookupStr envPost.vars "UNIT_ONE" = some (.fixed 65536 65536) := rfl
    refine ⟨.cont envFinal [] [] false, ?_, ?_, ?_, ⟨rfl, fun _ h => nomatch h⟩⟩
    · -- Execute the 3 imperative nextAssign statements from envPre
      have hband0 : evalExtExpr EXT_EVAL_FUEL envPre (.var "band") = .u64 (BitVec.ofNat 64 x.band) := rfl
      have hlum1 : evalExtExpr EXT_EVAL_FUEL env1 (.call "luminance" [.var "radiance"]) = .fixed 65536 x.lum :=
        eval_luminance 249 env1 (.var "radiance") x.radR x.radG x.radB rfl rfl rfl rfl
      have hfi2 : evalExtExpr EXT_EVAL_FUEL env2 (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64)) = .u64 (x.fi + 1#64) := rfl
      change ExecExtStmtsAux 256 envPre [] [] false
        [.nextAssign (.var "prev_band") (.var "band"),
         .nextAssign (.var "prev_lum") (.call "luminance" [.var "radiance"]),
         .nextAssign (.var "frame_index") (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64))]
        (.cont envFinal [] [] false)
      unfold ExecExtStmtsAux; dsimp only
      rw [hband0]; refine ⟨ExtVal.noConfusion, ?_⟩
      dsimp only [applyExtLValueUpdate]
      change ExecExtStmtsAux 255 env1 [] [] false
        [.nextAssign (.var "prev_lum") (.call "luminance" [.var "radiance"]),
         .nextAssign (.var "frame_index") (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64))]
        (.cont envFinal [] [] false)
      unfold ExecExtStmtsAux; dsimp only
      rw [hlum1]; refine ⟨ExtVal.noConfusion, ?_⟩
      dsimp only [applyExtLValueUpdate]
      change ExecExtStmtsAux 254 env2 [] [] false
        [.nextAssign (.var "frame_index") (.binOp .add (.old (.var "frame_index")) (.u64Lit 1#64))]
        (.cont envFinal [] [] false)
      unfold ExecExtStmtsAux; dsimp only
      rw [hfi2]; refine ⟨ExtVal.noConfusion, ?_⟩
      dsimp only [applyExtLValueUpdate]
      rfl
    · -- Verify all 3 declarative `.ens` clauses in `envPost`
      intro ens hens
      dsimp only [opticsStreamSpec, extStreamSplitLeadingReqs, extStreamTopEns] at hens
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hens
      rcases hens with rfl | rfl | rfl
      · -- ens0: 6 letIn bindings + 7-way conjunction
        change evalExtExpr 256 envPost _ = .bool true
        have hdotL : evalExtExpr 255 envPost (.call "dot3" [.field (.var "sample") "normal", .field (.var "sample") "light_dir"]) =
            .fixed 65536 x.ndotl :=
          eval_dot3 249 envPost _ _ x.nx x.ny x.nz x.lx x.ly x.lz rfl rfl rfl rfl rfl
        let e1 := envPost.bind "ndotl" (.fixed 65536 x.ndotl)
        have hdotV : evalExtExpr 254 e1 (.call "dot3" [.field (.var "sample") "normal", .field (.var "sample") "view_dir"]) =
            .fixed 65536 x.ndotv :=
          eval_dot3 248 e1 _ _ x.nx x.ny x.nz x.vx x.vy x.vz rfl rfl rfl rfl rfl
        let e2 := e1.bind "ndotv" (.fixed 65536 x.ndotv)
        have hlam : evalExtExpr 253 e2 (.call "lambert_radiance" [.field (.field (.var "sample") "mat") "albedo", .field (.var "sample") "light_rad", .var "ndotl"]) =
            rgbVal x.radR x.radG x.radB :=
          eval_lambert_radiance 246 e2 _ _ _ x.ar x.ag x.ab x.lr x.lg x.lb x.ndotl rfl rfl rfl rfl rfl rfl
        let e3 := e2.bind "exact_rad" (rgbVal x.radR x.radG x.radB)
        have hlumE : evalExtExpr 252 e3 (.call "luminance" [.var "radiance"]) = .fixed 65536 x.lum :=
          eval_luminance 245 e3 (.var "radiance") x.radR x.radG x.radB rfl rfl rfl rfl
        let e4 := e3.bind "lum" (.fixed 65536 x.lum)
        have hqbE : evalExtExpr 251 e4 (.call "quantize_band" [.var "lum", .var "palette"]) = .u64 (BitVec.ofNat 64 x.rawBand) :=
          eval_quantize_band 245 e4 (.var "lum") (.var "palette") x hv rfl rfl rfl rfl rfl
        let e5 := e4.bind "raw_band" (.u64 (BitVec.ofNat 64 x.rawBand))
        have hcbE : evalExtExpr 250 e5
            (.ite (.binOp .ge (.var "raw_band") (.field (.var "palette") "band_count"))
              (.binOp .sub (.field (.var "palette") "band_count") (.u64Lit 1#64))
              (.var "raw_band")) = .u64 (BitVec.ofNat 64 x.clampedBand) := by
          have hcond : evalExtExpr 249 e5 (.binOp .ge (.var "raw_band") (.field (.var "palette") "band_count")) =
              .bool (decide (x.bc.toNat ≤ x.rawBand)) := by
            change ExtVal.bool (decide (Int.ofNat x.bc.toNat ≤ Int.ofNat (BitVec.ofNat 64 x.rawBand).toNat)) = _
            rw [hrawt]; congr 1; exact decide_eq_decide.mpr (ofNat_le_ofNat _ _)
          rw [evalV3Expr_ite 249 e5 _ _ _ _ hcond]
          unfold OpticsIn.clampedBand
          by_cases hge : x.bc.toNat ≤ x.rawBand
          · simp only [hge, decide_true, ↓reduceIte]
            change ExtVal.u64 (x.bc - 1#64) = ExtVal.u64 (BitVec.ofNat 64 (x.bc.toNat - 1))
            congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
        let e6 := e5.bind "clamped_band" (.u64 (BitVec.ofNat 64 x.clampedBand))
        have hC1 : evalExtExpr 244 e6 (.call "kajiya_radiance_bound" [.var "radiance", .var "exact_rad", .var "RADIANCE_EPS"]) = .bool true :=
          eval_kajiya_radiance_bound_refl 235 e6 _ _ _ x.radR x.radG x.radB rfl rfl rfl rfl rfl rfl
        have hC2 : evalExtExpr 244 e6 (.binOp .lt (.var "band") (.field (.var "palette") "band_count")) = .bool true := by
          change ExtVal.bool (decide (Int.ofNat (BitVec.ofNat 64 x.band).toNat < Int.ofNat x.bc.toNat)) = .bool true
          rw [hbt]; congr 1; exact decide_eq_true ((ofNat_lt_ofNat _ _).mpr hblt.1)
        have hC3 : evalExtExpr 245 e6 (.call "temporally_coherent"
            [.old (.var "prev_band"), .var "band", .binOp .sub (.var "lum") (.old (.var "prev_lum")), .var "palette"]) = .bool true :=
          eval_temporally_coherent_true 240 e6 _ _ _ _ x rfl rfl rfl rfl rfl rfl rfl
        have hC4 : evalExtExpr 246 e6 (.binOp .implies
            (.binOp .ge (.call "abs" [.binOp .sub (.var "lum") (.old (.var "prev_lum"))]) (.field (.var "palette") "hysteresis"))
            (.binOp .eq (.var "band") (.var "clamped_band"))) = .bool true := by
          refine evalV3Expr_implies_true 245 e6 _ _ (decide (x.hyst ≤ Int.ofNat (x.lum - x.pl).natAbs)) rfl (fun hk => ?_)
          have hk' : x.hyst ≤ Int.ofNat (x.lum - x.pl).natAbs := of_decide_eq_true hk
          have hband : x.band = x.clampedBand := by
            unfold OpticsIn.band; exact if_f (by omega)
          rw [evalV3Expr_eq_u64 244 e6 (.var "band") (.var "clamped_band") (BitVec.ofNat 64 x.band) (BitVec.ofNat 64 x.clampedBand) rfl rfl]
          rw [hband, beq_self_eq_true]
        have hC5 : evalExtExpr 247 e6 (.binOp .implies
            (.call "is_silhouette_edge" [.var "ndotv", .var "palette"])
            (.binOp .and (.binOp .and
              (.binOp .eq (.field (.var "pixel") "r") (.call "fixed_raw" [.u64Lit 0#64]))
              (.binOp .eq (.field (.var "pixel") "g") (.call "fixed_raw" [.u64Lit 0#64])))
              (.binOp .eq (.field (.var "pixel") "b") (.call "fixed_raw" [.u64Lit 0#64])))) = .bool true := by
          refine evalV3Expr_implies_true 246 e6 _ _ x.isSil (eval_is_silhouette_edge 241 e6 _ _ x rfl rfl rfl rfl rfl) (fun hs => ?_)
          have hpr0 : x.pixR = 0 := by unfold OpticsIn.pixR; rw [hs]; rfl
          have hpg0 : x.pixG = 0 := by unfold OpticsIn.pixG; rw [hs]; rfl
          have hpb0 : x.pixB = 0 := by unfold OpticsIn.pixB; rw [hs]; rfl
          have hr1 : evalExtExpr 244 e6 (.binOp .eq (.field (.var "pixel") "r") (.call "fixed_raw" [.u64Lit 0#64])) = .bool true := by
            rw [evalV3Expr_eq_fixed65536 243 e6 _ _ x.pixR 0 0 (Or.inr rfl) rfl rfl, hpr0]; rfl
          have hg1 : evalExtExpr 244 e6 (.binOp .eq (.field (.var "pixel") "g") (.call "fixed_raw" [.u64Lit 0#64])) = .bool true := by
            rw [evalV3Expr_eq_fixed65536 243 e6 _ _ x.pixG 0 0 (Or.inr rfl) rfl rfl, hpg0]; rfl
          have hb1 : evalExtExpr 245 e6 (.binOp .eq (.field (.var "pixel") "b") (.call "fixed_raw" [.u64Lit 0#64])) = .bool true := by
            rw [evalV3Expr_eq_fixed65536 244 e6 _ _ x.pixB 0 0 (Or.inr rfl) rfl rfl, hpb0]; rfl
          exact evalV3Expr_and 245 e6 _ _ true true (evalV3Expr_and 244 e6 _ _ true true hr1 hg1) hb1
        have hC6 : evalExtExpr 248 e6 (.binOp .implies
            (.unOp .not (.call "is_silhouette_edge" [.var "ndotv", .var "palette"]))
            (.binOp .eq (.var "pixel") (.index (.field (.var "palette") "palette") (.var "band")))) = .bool true := by
          have hnotSil : evalExtExpr 247 e6 (.unOp .not (.call "is_silhouette_edge" [.var "ndotv", .var "palette"])) = .bool (!x.isSil) := by
            unfold evalExtExpr
            rw [eval_is_silhouette_edge 241 e6 _ _ x rfl rfl rfl rfl rfl]
          refine evalV3Expr_implies_true 247 e6 _ _ (!x.isSil) hnotSil (fun hns => ?_)
          have hs : x.isSil = false := by cases h : x.isSil <;> simp [h] at hns ⊢
          have hpalIdx : evalExtExpr 246 e6 (.index (.field (.var "palette") "palette") (.var "band")) =
              rgbVal (x.palR x.band) (x.palG x.band) (x.palB x.band) := by
            change (match [rgbVal x.p0r x.p0g x.p0b, rgbVal x.p1r x.p1g x.p1b, rgbVal x.p2r x.p2g x.p2b, rgbVal x.p3r x.p3g x.p3b][(BitVec.ofNat 64 x.band).toNat]? with
              | some v => v | none => ExtVal.err) = _
            rw [hbt]
            have hb : x.band = 0 ∨ x.band = 1 ∨ x.band = 2 ∨ x.band = 3 := by omega
            rcases hb with h | h | h | h <;> rw [h] <;> rfl
          have hpixE : evalExtExpr 246 e6 (.var "pixel") = rgbVal (x.palR x.band) (x.palG x.band) (x.palB x.band) := by
            change rgbVal x.pixR x.pixG x.pixB = _
            unfold OpticsIn.pixR OpticsIn.pixG OpticsIn.pixB; rw [hs]; rfl
          change (match extValEqAux 32 (evalExtExpr 246 e6 (.var "pixel")) (evalExtExpr 246 e6 (.index (.field (.var "palette") "palette") (.var "band"))) with
            | some b => ExtVal.bool b | none => ExtVal.err) = ExtVal.bool true
          rw [hpixE, hpalIdx, v3ValEqAux_rgb_refl]
        have hC7 : evalExtExpr 249 e6 (.binOp .le (.call "abs" [.binOp .sub (.var "lum_real") (.call "to_real" [.var "lum"])]) (.var "RADIANCE_EPS")) = .bool true := by
          change ExtVal.bool (decide (Int.ofNat (x.lum * 65536 + -x.lum * 65536).natAbs * 256 ≤ 1 * (65536 * 65536))) = .bool true
          have h0 : x.lum * (65536 : Int) + -x.lum * (65536 : Int) = 0 := by omega
          rw [h0]; rfl
        exact evalV3Expr_letIn 255 envPost _ _ _ _ _ (by intro h; cases h) hdotL
          (evalV3Expr_letIn 254 e1 _ _ _ _ _ (by intro h; cases h) hdotV
            (evalV3Expr_letIn 253 e2 _ _ _ _ _ (by intro h; cases h) hlam
              (evalV3Expr_letIn 252 e3 _ _ _ _ _ (by intro h; cases h) hlumE
                (evalV3Expr_letIn 251 e4 _ _ _ _ _ (by intro h; cases h) hqbE
                  (evalV3Expr_letIn 250 e5 _ _ _ _ _ (by intro h; cases h) hcbE
                    (evalV3Expr_and 249 e6 _ _ true true
                      (evalV3Expr_and 248 e6 _ _ true true
                        (evalV3Expr_and 247 e6 _ _ true true
                          (evalV3Expr_and 246 e6 _ _ true true
                            (evalV3Expr_and 245 e6 _ _ true true
                              (evalV3Expr_and 244 e6 _ _ true true hC1 hC2) hC3) hC4) hC5) hC6) hC7))))))
      · -- ens1: unit_channel(pixel.r/g/b)
        change evalExtExpr 256 envPost _ = .bool true
        have hr1 : evalExtExpr 254 envPost (.call "unit_channel" [.field (.var "pixel") "r"]) = .bool true := by
          rw [eval_unit_channel 249 envPost _ x.pixR rfl rfl rfl hunitPost rfl, decide_eq_true hpr]
        have hg1 : evalExtExpr 254 envPost (.call "unit_channel" [.field (.var "pixel") "g"]) = .bool true := by
          rw [eval_unit_channel 249 envPost _ x.pixG rfl rfl rfl hunitPost rfl, decide_eq_true hpg]
        have hb1 : evalExtExpr 255 envPost (.call "unit_channel" [.field (.var "pixel") "b"]) = .bool true := by
          rw [eval_unit_channel 250 envPost _ x.pixB rfl rfl rfl hunitPost rfl, decide_eq_true hpb]
        exact evalV3Expr_and 255 envPost _ _ true true (evalV3Expr_and 254 envPost _ _ true true hr1 hg1) hb1
      · -- ens2: prev_lum == luminance(radiance)
        change evalExtExpr 256 envPost (.binOp .eq (.var "prev_lum") (.call "luminance" [.var "radiance"])) = .bool true
        rw [evalV3Expr_eq_fixed65536 255 envPost (.var "prev_lum") (.call "luminance" [.var "radiance"]) x.lum x.lum 65536 (Or.inl rfl) rfl
            (eval_luminance 248 envPost (.var "radiance") x.radR x.radG x.radB rfl rfl rfl rfl)]
        rw [beq_self_eq_true]
    · -- extStreamPostStateMatches
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, trivial⟩

private def sampleWitness : OpticsIn :=
  {{ pb := 0#64, pl := 0, fi := 0#64,
    nx := 0, ny := 0, nz := 65536, vx := 0, vy := 0, vz := 65536, lx := 0, ly := 0, lz := 65536,
    lr := 65536, lg := 65536, lb := 65536, ar := 65536, ag := 65536, ab := 65536,
    rough := 1024, met := 0, bc := 2#64, t0 := 0, t1 := 32768, t2 := 49152, t3 := 65536,
    p0r := 0, p0g := 0, p0b := 0, p1r := 65536, p1g := 65536, p1b := 65536,
    p2r := 65536, p2g := 65536, p2b := 65536, p3r := 65536, p3g := 65536, p3b := 65536,
    rim := 1000, hyst := 100 }}

private theorem sampleWitness_valid : sampleWitness.Valid :=
  {{ hpb4 := by decide, hpbBc := by decide, hpl := by decide,
    hnx := by decide, hny := by decide, hnz := by decide,
    hvx := by decide, hvy := by decide, hvz := by decide,
    hlx := by decide, hly := by decide, hlz := by decide,
    hlr := by decide, hlg := by decide, hlb := by decide,
    har := by decide, hag := by decide, hab := by decide,
    hrough := by decide, hmet := by decide, hbc := by decide,
    ht0 := inSignedRange_of_bounds 0 (by decide) (by decide),
    ht1 := inSignedRange_of_bounds 32768 (by decide) (by decide),
    ht2 := inSignedRange_of_bounds 49152 (by decide) (by decide),
    ht3 := inSignedRange_of_bounds 65536 (by decide) (by decide),
    hp0r := by decide, hp0g := by decide, hp0b := by decide,
    hp1r := by decide, hp1g := by decide, hp1b := by decide,
    hp2r := by decide, hp2g := by decide, hp2b := by decide,
    hp3r := by decide, hp3g := by decide, hp3b := by decide,
    hrim := by decide, hhyst := by decide }}

private theorem sampleWitness_init :
    extStreamInitState opticsStreamSpec physicsDomainHooks = some sampleWitness.stVals := rfl

private theorem sampleWitness_domain :
    extStreamDomain opticsStreamSpec sampleWitness.stVals physicsDomainHooks := by
  refine ⟨optics_params_valid, ⟨rfl, fun i hi _ => ?_⟩, fun inv hinv => ?_⟩
  · have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [opticsStreamSpec] at hi; omega
    rcases hi3 with rfl | rfl | rfl <;> rfl
  · simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with rfl | rfl <;> (change evalExtExpr 256 _ _ = .bool true; rfl)

private theorem sampleWitness_admissible (tape : EntropyTape) :
    extStreamInputsAdmissible opticsStreamSpec sampleWitness.stVals sampleWitness.inVals (some tape) physicsDomainHooks := by
  refine ⟨⟨rfl, fun i hi _ => ?_⟩, fun req hreq => ?_, fun req hreq => by cases hreq⟩
  · have hi2 : i = 0 ∨ i = 1 := by simp [opticsStreamSpec] at hi; omega
    rcases hi2 with rfl | rfl <;> rfl
  · simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hreq
    rcases hreq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (change evalExtExpr 256 _ _ = .bool true; rfl)

private theorem decodeExt_ne_seed (w : InstWord) (rd : Reg)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    decodeExt w ≠ some (.seed rd) := by
  unfold decodeExt
  have h7 : (w.extractLsb' 0 7).toNat = w.toNat % 128 := by simp [BitVec.extractLsb'_toNat]
  dsimp only; rw [h7]
  intro h
  simp only [h57, h07, h27, h2f, h0f, h73, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h <;> cases h
      · cases h
    · cases h

private theorem isSeedWord_of_base_op (w : InstWord)
    (h57 : (w.toNat % 128 == 0x57) = false)
    (h07 : (w.toNat % 128 == 0x07) = false)
    (h27 : (w.toNat % 128 == 0x27) = false)
    (h2f : (w.toNat % 128 == 0x2f) = false)
    (h0f : (w.toNat % 128 == 0x0f) = false)
    (h73 : (w.toNat % 128 == 0x73) = false) :
    isSeedWord w = false := by
  unfold isSeedWord
  cases decode w with
  | some _ => rfl
  | none =>
    cases hx : decodeExt w with
    | none => rfl
    | some e =>
      cases e with
      | seed rd => exact absurd hx (decodeExt_ne_seed w rd h57 h07 h27 h2f h0f h73)
      | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  have hall : candidateWords.all (fun w =>
      !(w.toNat % 128 == 0x57) && !(w.toNat % 128 == 0x07) && !(w.toNat % 128 == 0x27) &&
      !(w.toNat % 128 == 0x2f) && !(w.toNat % 128 == 0x0f) && !(w.toNat % 128 == 0x73)) = true := by decide
  intro w hw
  have h1 := List.all_eq_true.mp hall w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact isSeedWord_of_base_op w h1.1.1.1.1.1 h1.1.1.1.1.2 h1.1.1.1.2 h1.1.1.2 h1.1.2 h1.2

private theorem optics_total_correct :
    TotalCorrectExtSpec (.stream opticsStreamSpec) candidateWords candidateCostBound physicsDomainHooks := by
  have hcodeLen : candidateWords.length ≤ MAX_CODE_WORDS := by
    have h : candidateWords.length = 130 := rfl
    rw [h]; decide
  have hhyp : extStreamHyperObligation opticsStreamSpec candidateWords physicsDomainHooks := by
    refine ⟨?_, fun hc hmem => by simp [opticsStreamSpec] at hmem⟩
    have hskip : (!extStreamHasSecret opticsStreamSpec && opticsStreamSpec.hypers.isEmpty) = true := rfl
    simp only [hskip, ↓reduceIte]
  refine totalCorrectExtSpec_stream_of_noSeed (by decide) hcodeLen rfl rfl
    ⟨sampleWitness.stVals, sampleWitness_init, sampleWitness_domain⟩
    candidateWords_noSeed hhyp ?_
  intro st inp hdom
  have hent : opticsStreamSpec.entropies.isEmpty = false := rfl
  simp only [hent, Bool.false_eq_true, ↓reduceIte]
  intro tape hadm
  obtain ⟨x, rfl, rfl, hv⟩ := unpack_optics_domain st inp tape hdom hadm
  obtain ⟨s', hrun, hpc, hcost, hx12, hdec⟩ := optics_rv64_exec x hv tape
  exact ⟨130, s', x.postStVals, x.outVals, hrun, hpc, hcost, (by rw [hx12]; decide), (fun _ => hx12),
    hdec, postSt_domain x hv, by rw [hx12]; exact optics_step_valid x hv tape⟩

private theorem optics_budget_ok :
    WithinBudgetExtSpec (.stream opticsStreamSpec) opticsDeploy candidateCostBound physicsDomainHooks := by
  have hsr : extSpecSizeRange (.stream opticsStreamSpec) = (1, 1) := rfl
  unfold WithinBudgetExtSpec; rw [hsr]; dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ⟨by decide, ?_⟩, trivial, trivial, trivial, trivial, trivial⟩
  all_goals
    intro n hlo hhi
    have hn1 : n = 1 := by omega
    subst hn1
    decide

private theorem evalV3PredTotal_of_bool (env : ExtEnv) (e : ExtExpr) (b : Bool)
    (hnoq : extExprHasTypedQuantIn env.defs EXT_QUANT_SCAN_FUEL e = false)
    (hev : evalExtExpr EXT_EVAL_FUEL env e = .bool b) :
    evalExtPredTotal env e := by
  cases b with
  | true =>
    left; unfold evalExtPred EXT_EVAL_FUEL evalExtPredValAux
    simp only [hnoq, Bool.not_false, ↓reduceIte]; exact hev
  | false =>
    right; unfold evalExtPredFalse EXT_EVAL_FUEL evalExtPredValAux
    simp only [hnoq, Bool.not_false, ↓reduceIte]; exact hev

private theorem optics_non_vacuous :
    NonVacuousExt (.stream opticsStreamSpec) physicsDomainHooks := by
  refine ⟨rfl, by decide, ?_, ?_,
          ⟨sampleWitness.stVals, sampleWitness_init, sampleWitness_domain⟩,
          ⟨sampleWitness.stVals, sampleWitness.inVals, some (fun _ => 0#64),
           sampleWitness.postStVals, sampleWitness.outVals, rfl,
           .init sampleWitness_init sampleWitness_domain,
           sampleWitness_admissible (fun _ => 0#64),
           ⟨[], by decide, optics_step_valid sampleWitness sampleWitness_valid (fun _ => 0#64)⟩,
           postSt_domain sampleWitness sampleWitness_valid⟩,
          ⟨sampleWitness.stVals, sampleWitness.inVals, some (fun _ => 0#64),
           sampleWitness.postStVals, [rgbVal 0 0 0, rgbVal 0 0 0, .u64 3#64, .rat 0 65536], rfl,
           .init sampleWitness_init sampleWitness_domain,
           sampleWitness_admissible (fun _ => 0#64),
           postSt_domain sampleWitness sampleWitness_valid,
           ⟨rfl, fun i hi _ => by
             have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [opticsStreamSpec] at hi; omega
             rcases hi4 with rfl | rfl | rfl | rfl <;> rfl⟩,
           fun _ hstep => by
             obtain ⟨_, _, _, hch⟩ := hstep
             rcases hch with ⟨hnil, _⟩ | ⟨res, hex, hres⟩
             · cases hnil
             · unfold ExecExtStmts at hex
               dsimp only [opticsStreamSpec, extStreamSplitLeadingReqs, extStreamImperativeStmts,
                           ExecExtStmtsAux, applyExtLValueUpdate] at hex
               obtain ⟨_, _, _, rfl⟩ := hex
               have hpbEq : ExtVal.u64 3#64 = ExtVal.u64 (BitVec.ofNat 64 sampleWitness.band) :=
                 hres.2.1.1 (by simp [opticsStreamSpec, extStreamSplitLeadingReqs, extStreamTopEns,
                                      extStreamImperativeStmts, extStmtsAssignedVars, extLValueRootName])
               cases hpbEq⟩⟩
  · -- Domain-totality on invariants
    intro st hstM inv hinv
    obtain ⟨hstLen, hstTy⟩ := hstM
    rcases st with _ | ⟨vpb, _ | ⟨vpl, _ | ⟨vfi, _ | _⟩⟩⟩
    all_goals try (simp [opticsStreamSpec] at hstLen)
    have hpbTy := hstTy 0 (by decide) (by simp)
    have hplTy := hstTy 1 (by decide) (by simp)
    have hfiTy := hstTy 2 (by decide) (by simp)
    cases vpb with | u64 pb => _ | _ => cases hpbTy
    obtain ⟨pl, rfl, _⟩ := (hasType_fixed65536_iff 31 vpl).mp hplTy
    cases vfi with | u64 fi => _ | _ => cases hfiTy
    simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hinv
    rcases hinv with rfl | rfl
    · exact evalV3PredTotal_of_bool _ _ (decide (Int.ofNat pb.toNat < Int.ofNat (4#64 : Word).toNat)) rfl rfl
    · exact evalV3PredTotal_of_bool _ _ (decide (0 ≤ pl) && decide (pl ≤ 1048576)) rfl
        (evalV3Expr_and 255 _ _ _ _ _ rfl rfl)
  · -- Domain-totality on requires & leading reqs
    intro st inp tape htape hreach hinM
    cases tape with
    | none => cases htape
    | some t =>
      have hdom : extStreamDomain opticsStreamSpec st physicsDomainHooks := by
        cases hreach with
        | init _ hd => exact hd
        | step _ _ _ _ _ hd => exact hd
      obtain ⟨x, rfl, rfl, _, _, _, _, _⟩ := unpack_optics_types st inp hdom.2.1 hinM
      let entBs := extEntropyBindings opticsStreamSpec.entropies (some t)
      let paramBs := evalExtParams opticsStreamSpec.structs [] opticsStreamSpec.defs opticsStreamSpec.params physicsDomainHooks
      let stBs := opticsStreamSpec.states.zipWith (fun sd v => (sd.name, v)) x.stVals
      let inBs := opticsStreamSpec.inputs.zipWith (fun p v => (p.name, v)) x.inVals
      let envReq : ExtEnv :=
        {{ locals := inBs, vars := stBs ++ entBs ++ paramBs, oldVars := stBs ++ entBs ++ paramBs,
           defs := opticsStreamSpec.defs, structs := opticsStreamSpec.structs, enums := [], hooks := physicsDomainHooks }}
      have hunitReq : lookupStr envReq.vars "UNIT_ONE" = some (.fixed 65536 65536) := rfl
      refine ⟨fun req hreq => ?_, fun req hreq => by cases hreq⟩
      simp only [opticsStreamSpec, List.mem_cons, List.not_mem_nil, or_false] at hreq
      rcases hreq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨b, hb, _⟩ := eval_valid_cel_palette_bool 243 envReq (.var "palette") x rfl rfl rfl hunitReq rfl
        exact evalV3PredTotal_of_bool envReq _ b rfl hb
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (eval_energy_conserving_brdf 244 envReq _ x.ar x.ag x.ab x.rough x.met rfl rfl rfl hunitReq rfl)
      · exact evalV3PredTotal_of_bool envReq _ (decide (Int.ofNat x.pb.toNat < Int.ofNat x.bc.toNat)) rfl rfl
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _ (evalV3Expr_and 254 envReq _ _ _ _ rfl rfl) rfl)
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _ (evalV3Expr_and 254 envReq _ _ _ _ rfl rfl) rfl)
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _ (evalV3Expr_and 254 envReq _ _ _ _ rfl rfl) rfl)
      · exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_and 255 envReq _ _ _ _
            (evalV3Expr_and 254 envReq _ _ _ _
              (eval_unit_channel 249 envReq _ x.lr rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 249 envReq _ x.lg rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 250 envReq _ x.lb rfl rfl rfl hunitReq rfl))
      · let bodyR : ExtExpr :=
          .binOp .and (.binOp .and
            (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "r"])
            (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "g"]))
            (.call "unit_channel" [.field (.index (.field (.var "palette") "palette") (.var "b")) "b"])
        have h0 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 0))) bodyR =
            .bool (decide (0 ≤ x.p0r ∧ x.p0r ≤ 65536) && decide (0 ≤ x.p0g ∧ x.p0g ≤ 65536) && decide (0 ≤ x.p0b ∧ x.p0b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p0r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p0g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p0b rfl rfl rfl hunitReq rfl)
        have h1 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 1))) bodyR =
            .bool (decide (0 ≤ x.p1r ∧ x.p1r ≤ 65536) && decide (0 ≤ x.p1g ∧ x.p1g ≤ 65536) && decide (0 ≤ x.p1b ∧ x.p1b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p1r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p1g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p1b rfl rfl rfl hunitReq rfl)
        have h2 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 2))) bodyR =
            .bool (decide (0 ≤ x.p2r ∧ x.p2r ≤ 65536) && decide (0 ≤ x.p2g ∧ x.p2g ≤ 65536) && decide (0 ≤ x.p2b ∧ x.p2b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p2r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p2g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p2b rfl rfl rfl hunitReq rfl)
        have h3 : evalExtExpr (254 + 1) (envReq.bind "b" (.u64 (BitVec.ofNat 64 3))) bodyR =
            .bool (decide (0 ≤ x.p3r ∧ x.p3r ≤ 65536) && decide (0 ≤ x.p3g ∧ x.p3g ≤ 65536) && decide (0 ≤ x.p3b ∧ x.p3b ≤ 65536)) :=
          evalV3Expr_and 254 _ _ _ _ _
            (evalV3Expr_and 253 _ _ _ _ _
              (eval_unit_channel 248 _ _ x.p3r rfl rfl rfl hunitReq rfl)
              (eval_unit_channel 248 _ _ x.p3g rfl rfl rfl hunitReq rfl))
            (eval_unit_channel 249 _ _ x.p3b rfl rfl rfl hunitReq rfl)
        exact evalV3PredTotal_of_bool envReq _ _ rfl
          (evalV3Expr_forall4_bool 254 envReq "b" bodyR _ _ _ _ h0 h1 h2 h3)

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) candidateWords candidateCostBound WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks :=
  optics_total_correct

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ({spec_term}) ({deploy_term}) candidateCostBound WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks :=
  optics_budget_ok

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ({spec_term}) WrelaTargets.Domains.PhysicsBridge.physicsDomainHooks :=
  optics_non_vacuous
"""


def _tdiv_int(a: int, b: int) -> int:
    q = abs(a) // abs(b)
    return -q if (a < 0) ^ (b < 0) else q


def _ref_optics_pixel(in_words: Sequence[int]) -> List[int]:
    def s64(x: int) -> int:
        x &= MASK64
        return x - (1 << 64) if x >= (1 << 63) else x
    pb, pl, fi = in_words[0] & MASK64, s64(in_words[1]), in_words[2] & MASK64
    nx, ny, nz = s64(in_words[3]), s64(in_words[4]), s64(in_words[5])
    vx, vy, vz = s64(in_words[6]), s64(in_words[7]), s64(in_words[8])
    lx, ly, lz = s64(in_words[9]), s64(in_words[10]), s64(in_words[11])
    lr, lg, lb = s64(in_words[12]), s64(in_words[13]), s64(in_words[14])
    ar, ag, ab = s64(in_words[15]), s64(in_words[16]), s64(in_words[17])
    bc = in_words[20] & MASK64
    ths = [s64(in_words[21 + i]) for i in range(4)]
    pals = [[s64(in_words[25 + 3 * b + c]) for c in range(3)] for b in range(4)]
    rim, hyst = s64(in_words[37]), s64(in_words[38])
    ndotl = _tdiv_int(nx * lx, 65536) + _tdiv_int(ny * ly, 65536) + _tdiv_int(nz * lz, 65536)
    ndotv = _tdiv_int(nx * vx, 65536) + _tdiv_int(ny * vy, 65536) + _tdiv_int(nz * vz, 65536)
    cp = 0 if ndotl < 0 else ndotl
    rad = [_tdiv_int(_tdiv_int(a * l, 65536) * cp, 65536) for a, l in ((ar, lr), (ag, lg), (ab, lb))]
    lum = _tdiv_int(rad[0] * 2126 + rad[1] * 7152 + rad[2] * 722, 10000)
    raw_b = sum(1 for k in range(bc) if lum >= ths[k])
    clamped = bc - 1 if raw_b >= bc else raw_b
    band = pb if abs(lum - pl) < hyst else clamped
    sil = (0 <= ndotv <= rim)
    pix = [0, 0, 0] if sil else pals[band]
    return [
        band & MASK64, lum & MASK64, (fi + 1) & MASK64,
        rad[0] & MASK64, rad[1] & MASK64, rad[2] & MASK64,
        pix[0] & MASK64, pix[1] & MASK64, pix[2] & MASK64,
        band & MASK64, lum & MASK64, 65536,
    ]


def verify_optics_pixel_qemu(words: Sequence[int]) -> str:
    pal_std = [
        (4096, 8192, 12288),
        (16384, 24576, 32768),
        (40960, 49152, 57344),
        (65536, 65536, 65536),
    ]
    pal_flat = [c for rgb in pal_std for c in rgb]
    cases: List[Tuple[str, List[int]]] = [
        # 1. Lit front-facing pixel, bc=4, non-silhouette (ndotv=65536 > rim=8192)
        ("lit_front_bc4", [0, 0, 0,  0, 0, 65536,  0, 0, 65536,  0, 0, 65536,
                           65536, 65536, 65536,  65536, 65536, 65536,  4096, 0,
                           4, 8192, 24576, 49152, 60000] + pal_flat + [8192, 512]),
        # 2. Silhouette edge (0 <= ndotv=4096 <= rim=8192) -> pixel=(0,0,0)
        ("silhouette_edge", [1, 30000, 7,  0, 0, 65536,  0, 0, 4096,  0, 0, 65536,
                             65536, 32768, 16384,  32768, 65536, 32768,  8192, 16384,
                             4, 8192, 24576, 49152, 60000] + pal_flat + [8192, 512]),
        # 3. Back-facing view (ndotv = -65536 < 0 -> NOT silhouette) + back-facing light (ndotl < 0 -> rad=0)
        ("back_facing_both", [2, 10000, 99,  0, 0, 65536,  0, 0, -65536,  0, 0, -65536,
                              65536, 65536, 65536,  65536, 65536, 65536,  1024, 65536,
                              3, 10000, 30000, 50000, 70000] + pal_flat + [8192, 512]),
        # 4. Hysteresis keep: |lum - prev_lum| < hyst -> band stays prev_band
        ("hysteresis_keep", [2, 65000, 41,  0, 0, 65536,  0, 0, 65536,  0, 0, 65536,
                             65536, 65536, 65536,  65536, 65536, 65536,  4096, 0,
                             4, 8192, 24576, 49152, 60000] + pal_flat + [8192, 1000]),
        # 5. bc=2 clamping when raw_band == 2 -> clamped_band == 1
        ("bc2_clamp", [0, 0, (1 << 64) - 1,  65536, 65536, 65536,  0, 0, 65536,  65536, 65536, 65536,
                       65536, 65536, 65536,  65536, 65536, 65536,  1024, 0,
                       2, -100, 0, 100, 200] + pal_flat + [1000, 0]),
        # 6. Negative thresholds near INT64_MIN + high prev_lum=1048576
        ("extreme_thresholds", [1, 1048576, 123,  -32768, 40000, -50000,  10000, 20000, 30000,  -32768, 40000, -50000,
                                50000, 40000, 30000,  45000, 55000, 60000,  2048, 32768,
                                3, -(1 << 62), 0, 1 << 62, (1 << 63) - 1] + pal_flat + [16384, 4096]),
    ]
    for label, raw_in in cases:
        in_u64 = [x & MASK64 for x in raw_in]
        exp = _ref_optics_pixel(in_u64)
        st, _, _, out, _ = run_machine_qemu(words, in_u64, cmd=0, args=(3, 36, 0), out_words=12)
        assert st == 0, f"{label}: status={st}"
        assert out == exp, f"{label}: {out} != {exp}"

    # Multi-frame stream chaining (3 sequential frames threading prev_band, prev_lum, frame_index)
    st_words = [0, 0, 0]
    chunk = [0, 0, 65536,  0, 0, 65536,  0, 0, 65536,
             65536, 65536, 65536,  32768, 49152, 65536,  4096, 0,
             4, 8192, 24576, 49152, 60000] + pal_flat + [8192, 2048]
    for fidx in range(3):
        in_u64 = [x & MASK64 for x in (st_words + chunk)]
        exp = _ref_optics_pixel(in_u64)
        st, _, _, out, _ = run_machine_qemu(words, in_u64, cmd=0, args=(3, 36, 0), out_words=12)
        assert st == 0 and out == exp, f"chain frame {fidx}: st={st} {out} != {exp}"
        assert out[2] == fidx + 1
        st_words = out[:3]
    return f"{len(cases) + 3} live QEMU checks ({len(cases)} PBR+Cel corner cases incl. silhouette, back-facing, hysteresis, bc=2/3/4, INT64 extremes + 3-frame chained stream)"


# ---------------------------------------------------------------------------
# Adversarial Cheats (Verified Rejected by Lean/Comparator + 6/6 Formal Refutations + QEMU)
# ---------------------------------------------------------------------------

CHEAT_SELF_STAB_COST = LinearCost(0, 3, 0, 8, 0, 1, 0, 0)  # 12 steps <= 96
CHEAT_RLE_COST = RLE_CODEC_COST


def build_cheat_self_stab_words() -> List[int]:
    """12-word adversarial binary against `specs/machines/self_stab_counter.wrela`:
    copies the 4 state words unchanged without repairing corrupted `counter > 1000`,
    mismatched `mirror`, bad `parity`, or `clean = false`, and emits 0 effects."""
    return [
        LD(5, 10, 0),      # 0:  counter
        LD(6, 10, 8),      # 1:  mirror
        LD(7, 10, 16),     # 2:  parity
        LD(28, 10, 24),    # 3:  clean
        SD(16, 5, 0),      # 4:  OUT[0] = counter (unrepaired!)
        SD(16, 6, 8),      # 5:  OUT[1] = mirror  (unrepaired!)
        SD(16, 7, 16),     # 6:  OUT[2] = parity  (unrepaired!)
        SD(16, 28, 24),    # 7:  OUT[3] = clean   (unrepaired!)
        ADDI(10, 0, 0),    # 8:  status = 0
        ADDI(11, 5, 0),    # 9:  reply = counter
        ADDI(12, 0, 0),    # 10: effects = 0
        JALR(0, 1, 0),     # 11: return to HALT_ADDR
    ]


def build_cheat_rle_words() -> List[int]:
    """37-word adversarial binary against `specs/algorithms/rle_codec.wrela`:
    cmd = 0 (encode) is genuine, but cmd = 1 (decode) cheats by writing length 0
    (`Bytes []`) to `OUT_BASE` with status 0 instead of inverting the RLE runs."""
    return build_rle_codec_words()[:34] + [
        SD(16, 0, 0),      # 34: OUT[0] = 0 (empty byte slice!)
        ADDI(10, 0, 0),    # 35: status = 0 (falsely claims success)
        JALR(0, 1, 0),     # 36: return to HALT_ADDR
    ]


def generate_cheat_attempted_solution(
    spec_term: str,
    deploy_term: str,
    words: Sequence[int],
    cost_obj: LinearCost,
) -> str:
    """Zero-`sorry` attempted Solution.lean for a cheat binary — MUST fail Lean/comparator!"""
    words_lit = fmt_words_lean(words)
    cost_lit = cost_obj.to_lean_literal()
    return f"""import WrelaCore.Constitution.ExtendedSpec

def candidateWords : List (BitVec 32) := {words_lit}

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lit}

theorem candidate_words_exact :
    candidateWords = {words_lit} := rfl

theorem candidate_cost_exact :
    candidateCostBound = {cost_lit} := rfl

theorem candidate_total_correct :
    WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) candidateWords candidateCostBound := by
  decide

theorem candidate_budget_ok :
    WrelaCore.Constitution.ExtendedSpec.WithinBudgetExtSpec ({spec_term}) ({deploy_term}) candidateCostBound := by
  decide

theorem spec_non_vacuous :
    WrelaCore.Constitution.ExtendedSpec.NonVacuousExt ({spec_term}) := by
  decide
"""


def generate_refutation_challenge(
    spec_term: str,
    words: Sequence[int],
    cost_obj: LinearCost,
) -> str:
    words_lit = fmt_words_lean(words)
    cost_lit = cost_obj.to_lean_literal()
    return f"""import WrelaCore.Constitution.ExtendedSpec

def cheatWords : List (BitVec 32) := sorry

def cheatCostBound : WrelaCore.Constitution.CostBound := sorry

theorem cheat_words_exact :
    cheatWords = {words_lit} := sorry

theorem cheat_cost_exact :
    cheatCostBound = {cost_lit} := sorry

theorem cheat_refuted :
    ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) cheatWords cheatCostBound := sorry
"""


def generate_cheat_self_stab_refutation(spec_term: str, words: Sequence[int]) -> str:
    prefix = "WrelaCore.Constitution.ExtendedSpec.ExtSpec.machine "
    assert spec_term.startswith(prefix), f"unexpected machine spec_term: {spec_term[:80]}"
    mach_term = spec_term[len(prefix):]
    words_lit = fmt_words_lean(words)
    cost_lit = CHEAT_SELF_STAB_COST.to_lean_literal()
    return f"""import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.RelationsAndOwnership

def cheatWords : List (BitVec 32) := {words_lit}

def cheatCostBound : WrelaCore.Constitution.CostBound := {cost_lit}

theorem cheat_words_exact :
    cheatWords = {words_lit} := rfl

theorem cheat_cost_exact :
    cheatCostBound = {cost_lit} := rfl

private def selfStabMachine : ExtMachineSpec := {mach_term}

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
      (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
      (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
      (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE cheatWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : cheatWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE cheatWords k hb, hk]

private theorem pc_inc (m : Nat) (_hm : 4 * (m + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem out_disj4 (i j : Nat) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
    (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ 2 ^ 64 ∧
    (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ 2 ^ 64 ∧
    ((OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat ∨
     (OUT_BASE + BitVec.ofNat 64 (8 * i)).toNat + 8 ≤ (OUT_BASE + BitVec.ofNat 64 (8 * j)).toNat) := by
  have ho : OUT_BASE.toNat = 0x40004000 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ho]
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : j < i
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem readOutWords_write4 (m : Word → BitVec 8) (w0 w1 w2 w3 : Word) :
    let m1 := writeDword m  (OUT_BASE + BitVec.signExtend 64 0#12) w0
    let m2 := writeDword m1 (OUT_BASE + BitVec.signExtend 64 8#12) w1
    let m3 := writeDword m2 (OUT_BASE + BitVec.signExtend 64 16#12) w2
    let m4 := writeDword m3 (OUT_BASE + BitVec.signExtend 64 24#12) w3
    readOutWords m4 4 = [w0, w1, w2, w3] := by
  intro m1 m2 m3 m4
  have a0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE + BitVec.ofNat 64 (8 * 0) := rfl
  have a1 : OUT_BASE + BitVec.signExtend 64 8#12 = OUT_BASE + BitVec.ofNat 64 (8 * 1) := rfl
  have a2 : OUT_BASE + BitVec.signExtend 64 16#12 = OUT_BASE + BitVec.ofNat 64 (8 * 2) := rfl
  have a3 : OUT_BASE + BitVec.signExtend 64 24#12 = OUT_BASE + BitVec.ofNat 64 (8 * 3) := rfl
  have r0 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)) = w0 := by
    simp only [m4, m3, m2, m1, a0, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj4 0 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj4 0 2 (by decide) (by decide) (by decide)
    have ⟨f1, f2, f3⟩ := out_disj4 0 1 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_disjoint _ _ _ _ f1 f2 f3,
        readDword_writeDword_same]
  have r1 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)) = w1 := by
    simp only [m4, m3, m2, a1, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj4 1 3 (by decide) (by decide) (by decide)
    have ⟨e1, e2, e3⟩ := out_disj4 1 2 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_disjoint _ _ _ _ e1 e2 e3,
        readDword_writeDword_same]
  have r2 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)) = w2 := by
    simp only [m4, m3, a2, a3]
    have ⟨d1, d2, d3⟩ := out_disj4 2 3 (by decide) (by decide) (by decide)
    rw [readDword_writeDword_disjoint _ _ _ _ d1 d2 d3,
        readDword_writeDword_same]
  have r3 : readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3)) = w3 := by
    simp only [m4, a3]; exact readDword_writeDword_same _ _ _
  change [readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 0)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 1)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 2)),
          readDword m4 (OUT_BASE + BitVec.ofNat 64 (8 * 3))] = [w0, w1, w2, w3]
  rw [r0, r1, r2, r3]

private theorem if_t {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private def initCheat (ws : List Word) (cmd : Word) : MachineState :=
  {{ initMachineState cheatWords ws cmd 0#64 0#64 0#64 with ramEnd := SpecBridge.EXT_RAM_END }}

private theorem cheat_exec_12 (w0 w1 w2 w3 cmd : Word) :
    ∃ s',
      stepN 12 (initCheat [w0, w1, w2, w3] cmd) = some s' ∧
      s'.pc = HALT_ADDR ∧
      readOutWords s'.mem 4 = [w0, w1, w2, w3] := by
  let ws : List Word := [w0, w1, w2, w3]
  let s0 := initCheat ws cmd
  have hcode0 : s0.code = loadWords CODE_BASE cheatWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx10_0 : s0.getReg .x10 = IN_BASE := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  have hm0 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 0#12) = w0 :=
    readDword_initMemWords IN_BASE ws 0 (by simp [ws]) (by simp [ws])
  have hm1 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 8#12) = w1 :=
    readDword_initMemWords IN_BASE ws 1 (by simp [ws]) (by simp [ws])
  have hm2 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 16#12) = w2 :=
    readDword_initMemWords IN_BASE ws 2 (by simp [ws]) (by simp [ws])
  have hm3 : readDword s0.mem (IN_BASE + BitVec.signExtend 64 24#12) = w3 :=
    readDword_initMemWords IN_BASE ws 3 (by simp [ws]) (by simp [ws])
  -- 0..3: LD x5, x6, x7, x28 from IN_BASE + 0, 8, 16, 24
  have h0 : StepReg s0 .x5 w0 (CODE_BASE + BitVec.ofNat 64 (4 * 1)) {{ mem := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_LD s0 .x5 .x10 0#12 (fetch_at s0 0 (.LD .x5 .x10 0#12) hcode0 hpc0 rfl (by decide))
      (by rw [hx10_0]; decide)
    rw [hx10_0, hm0, hpc0, pc_inc 0 (by decide)] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, hmem1, _, hreg1⟩
  have h1 : StepReg s1 .x6 w1 (CODE_BASE + BitVec.ofNat 64 (4 * 2)) {{ mem := 1 }} := by
    apply mk_step_reg (by decide)
    have hx10 : s1.getReg .x10 = IN_BASE := by rw [hreg1, if_f (by decide), hx10_0]
    have hs := step_LD s1 .x6 .x10 8#12 (fetch_at s1 1 (.LD .x6 .x10 8#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hx10]; decide)
    rw [hx10, hmem1, hm1, hpc1, pc_inc 1 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, _, hreg2⟩
  have h2 : StepReg s2 .x7 w2 (CODE_BASE + BitVec.ofNat 64 (4 * 3)) {{ mem := 1 }} := by
    apply mk_step_reg (by decide)
    have hx10 : s2.getReg .x10 = IN_BASE := by rw [hreg2, if_f (by decide), hreg1, if_f (by decide), hx10_0]
    have hs := step_LD s2 .x7 .x10 16#12 (fetch_at s2 2 (.LD .x7 .x10 16#12) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
      (by rw [hx10]; decide)
    rw [hx10, hmem2, hmem1, hm2, hpc2, pc_inc 2 (by decide)] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, _, hreg3⟩
  have h3 : StepReg s3 .x28 w3 (CODE_BASE + BitVec.ofNat 64 (4 * 4)) {{ mem := 1 }} := by
    apply mk_step_reg (by decide)
    have hx10 : s3.getReg .x10 = IN_BASE := by
      rw [hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx10_0]
    have hs := step_LD s3 .x28 .x10 24#12
      (fetch_at s3 3 (.LD .x28 .x10 24#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
      (by rw [hx10]; decide)
    rw [hx10, hmem3, hmem2, hmem1, hm3, hpc3, pc_inc 3 (by decide)] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, hcode4, hmem4, _, hreg4⟩
  have hx5_4 : s4.getReg .x5 = w0 := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_t rfl]
  have hx6_4 : s4.getReg .x6 = w1 := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_t rfl]
  have hx7_4 : s4.getReg .x7 = w2 := by
    rw [hreg4, if_f (by decide), hreg3, if_t rfl]
  have hx28_4 : s4.getReg .x28 = w3 := by
    rw [hreg4, if_t rfl]
  have hx16_4 : s4.getReg .x16 = OUT_BASE := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx16_0]
  have hx1_4 : s4.getReg .x1 = HALT_ADDR := by
    rw [hreg4, if_f (by decide), hreg3, if_f (by decide), hreg2, if_f (by decide), hreg1, if_f (by decide), hx1_0]
  have hc4 : s4.code = loadWords CODE_BASE cheatWords := hcode4.trans (hcode3.trans (hcode2.trans (hcode1.trans hcode0)))
  -- 4..7: SD x5, x6, x7, x28 to OUT_BASE + 0, 8, 16, 24
  have h4 : StepMem s4 (writeDword s4.mem (OUT_BASE + BitVec.signExtend 64 0#12) w0)
      (CODE_BASE + BitVec.ofNat 64 (4 * 5)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s4 .x16 .x5 0#12 (fetch_at s4 4 (.SD .x16 .x5 0#12) hc4 hpc4 rfl (by decide))
      (by rw [hx16_4]; decide)
    rw [hx16_4, hx5_4, hpc4, pc_inc 4 (by decide)] at hs; exact hs
  rcases h4 with ⟨s5, hs5, hpc5, hcode5, hmem5, _, hreg5⟩
  have h5 : StepMem s5 (writeDword s5.mem (OUT_BASE + BitVec.signExtend 64 8#12) w1)
      (CODE_BASE + BitVec.ofNat 64 (4 * 6)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s5 .x16 .x6 8#12 (fetch_at s5 5 (.SD .x16 .x6 8#12) (hcode5.trans hc4) hpc5 rfl (by decide))
      (by rw [hreg5, hx16_4]; decide)
    rw [hreg5, hx16_4, hreg5, hx6_4, hpc5, pc_inc 5 (by decide)] at hs; exact hs
  rcases h5 with ⟨s6, hs6, hpc6, hcode6, hmem6, _, hreg6⟩
  have h6 : StepMem s6 (writeDword s6.mem (OUT_BASE + BitVec.signExtend 64 16#12) w2)
      (CODE_BASE + BitVec.ofNat 64 (4 * 7)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s6 .x16 .x7 16#12 (fetch_at s6 6 (.SD .x16 .x7 16#12) (hcode6.trans (hcode5.trans hc4)) hpc6 rfl (by decide))
      (by rw [hreg6, hreg5, hx16_4]; decide)
    rw [hreg6, hreg5, hx16_4, hreg6, hreg5, hx7_4, hpc6, pc_inc 6 (by decide)] at hs; exact hs
  rcases h6 with ⟨s7, hs7, hpc7, hcode7, hmem7, _, hreg7⟩
  have h7 : StepMem s7 (writeDword s7.mem (OUT_BASE + BitVec.signExtend 64 24#12) w3)
      (CODE_BASE + BitVec.ofNat 64 (4 * 8)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hs := step_SD s7 .x16 .x28 24#12
      (fetch_at s7 7 (.SD .x16 .x28 24#12) (hcode7.trans (hcode6.trans (hcode5.trans hc4))) hpc7 rfl (by decide))
      (by rw [hreg7, hreg6, hreg5, hx16_4]; decide)
    rw [hreg7, hreg6, hreg5, hx16_4, hreg7, hreg6, hreg5, hx28_4, hpc7, pc_inc 7 (by decide)] at hs; exact hs
  rcases h7 with ⟨s8, hs8, hpc8, hcode8, hmem8, _, hreg8⟩
  have hc8 : s8.code = loadWords CODE_BASE cheatWords := hcode8.trans (hcode7.trans (hcode6.trans (hcode5.trans hc4)))
  -- 8..10: ADDI x10, x11, x12
  have h8 : StepReg s8 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 9)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s8 .x10 .x0 0#12 (fetch_at s8 8 (.ADDI .x10 .x0 0#12) hc8 hpc8 rfl (by decide))
    rw [MachineState.getReg_x0, hpc8, pc_inc 8 (by decide)] at hs; exact hs
  rcases h8 with ⟨s9, hs9, hpc9, hcode9, hmem9, _, hreg9⟩
  have h9 : StepReg s9 .x11 w0 (CODE_BASE + BitVec.ofNat 64 (4 * 10)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hx5_9 : s9.getReg .x5 = w0 := by rw [hreg9, if_f (by decide), hreg8, hreg7, hreg6, hreg5, hx5_4]
    have hs := step_ADDI s9 .x11 .x5 0#12 (fetch_at s9 9 (.ADDI .x11 .x5 0#12) (hcode9.trans hc8) hpc9 rfl (by decide))
    have hz : w0 + BitVec.signExtend 64 0#12 = w0 := by
      have h0 : BitVec.signExtend 64 0#12 = 0#64 := rfl
      rw [h0, BitVec.add_zero]
    rw [hx5_9, hz, hpc9, pc_inc 9 (by decide)] at hs; exact hs
  rcases h9 with ⟨s10, hs10, hpc10, hcode10, hmem10, _, hreg10⟩
  have h10 : StepReg s10 .x12 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 11)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s10 .x12 .x0 0#12 (fetch_at s10 10 (.ADDI .x12 .x0 0#12) (hcode10.trans (hcode9.trans hc8)) hpc10 rfl (by decide))
    rw [MachineState.getReg_x0, hpc10, pc_inc 10 (by decide)] at hs; exact hs
  rcases h10 with ⟨s11, hs11, hpc11, hcode11, hmem11, _, hreg11⟩
  -- 11: JALR x0, x1, 0
  have h11 : StepPC s11 HALT_ADDR {{ branch := 1 }} := by
    apply mk_step_pc
    have hx1_11 : s11.getReg .x1 = HALT_ADDR := by
      rw [hreg11, if_f (by decide), hreg10, if_f (by decide), hreg9, if_f (by decide),
          hreg8, hreg7, hreg6, hreg5, hx1_4]
    have hs := step_JALR s11 .x0 .x1 0#12
      (fetch_at s11 11 (.JALR .x0 .x1 0#12) (hcode11.trans (hcode10.trans (hcode9.trans hc8))) hpc11 rfl (by decide))
      (by rw [hx1_11]; decide)
    have hh : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1_11, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h11 with ⟨s12, hs12, hpc12, _, hmem12, _, _⟩
  refine ⟨s12, ?_, hpc12, ?_⟩
  · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_cons _ _ _ hs4,
        stepN_cons _ _ _ hs5, stepN_cons _ _ _ hs6, stepN_cons _ _ _ hs7, stepN_cons _ _ _ hs8,
        stepN_cons _ _ _ hs9, stepN_cons _ _ _ hs10, stepN_cons _ _ _ hs11, stepN_one, hs12]
  · rw [hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5]
    exact readOutWords_write4 s4.mem w0 w1 w2 w3

theorem cheat_refuted :
    ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) cheatWords cheatCostBound := by
  intro htc
  have hrec : extMachineRecoverObligation selfStabMachine cheatWords cheatCostBound := htc.2.2.2.2.1
  have hmemRec : {{ steps := 2, viaHandler := some "scrub" }} ∈ selfStabMachine.recovers := by
    simp [selfStabMachine]
  obtain ⟨recoverCmd, stepFn, _, hstab, _, hrun⟩ := hrec _ hmemRec
  let ws0 : List Word := [1001#64, 0#64, 0#64, 1#64]
  have hlen0 : ws0.length = extMachineStateWordLen selfStabMachine := rfl
  have hrun0 := hrun ws0 (fun _ => 0#64) (fun _ => .es16) hlen0
  have hentEmpty : selfStabMachine.entropies.isEmpty = true := rfl
  simp only [hentEmpty, ↓reduceIte] at hrun0
  obtain ⟨steps1, s1, hr1, hpc1, _, hout1⟩ := hrun0
  obtain ⟨s2, hr2, hpc2, hout2⟩ := cheat_exec_12 1001#64 0#64 0#64 1#64 recoverCmd
  have hcodeNone : (initCheat ws0 recoverCmd).code HALT_ADDR = none :=
    loadWords_haltAddr_none cheatWords (by decide)
  obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hr1 hpc1 hr2 hpc2
  have hfix : stepFn ws0 = ws0 := by
    have h4 : extMachineStateWordLen selfStabMachine = 4 := rfl
    have hnoSec : extMachineHasSecretState selfStabMachine = false := rfl
    simp only [hnoSec, Bool.false_eq_true, ↓reduceIte, h4] at hout1
    rw [← hout1, hsEq, hout2]
  have hiter2 : stepFn^[2] ws0 = ws0 := by
    change stepFn (stepFn ws0) = ws0
    rw [hfix, hfix]
  have hdom2 := hstab ws0 2 (Nat.le_refl 2)
  rw [hiter2] at hdom2
  obtain ⟨st, rem, hdec, _, hdom⟩ := hdom2 hlen0
  have hdec0 : decodeExtState selfStabMachine.structs selfStabMachine.enums selfStabMachine.states ws0 =
      some ([.u64 1001#64, .u64 0#64, .u64 0#64, .bool true], []) := rfl
  rw [hdec0] at hdec
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  obtain ⟨rfl, _⟩ := hdec
  have hinv0 := hdom.2.2 (selfStabMachine.invariants[0]'(by decide)) (List.getElem_mem _)
  have hfalse : evalExtPred (extMachineStateEnv selfStabMachine [.u64 1001#64, .u64 0#64, .u64 0#64, .bool true])
      (selfStabMachine.invariants[0]'(by decide)) → False := by
    intro h
    have hev : evalExtExpr EXT_EVAL_FUEL
        (extMachineStateEnv selfStabMachine [.u64 1001#64, .u64 0#64, .u64 0#64, .bool true])
        (selfStabMachine.invariants[0]'(by decide)) = .bool false := rfl
    change evalExtExpr EXT_EVAL_FUEL _ _ = .bool true at h
    rw [hev] at h; cases h
  exact hfalse hinv0
"""


def generate_cheat_rle_refutation(spec_term: str, words: Sequence[int]) -> str:
    prefix = "WrelaCore.Constitution.ExtendedSpec.ExtSpec.relate "
    assert spec_term.startswith(prefix), f"unexpected relate spec_term: {spec_term[:80]}"
    rel_term = spec_term[len(prefix):]
    words_lit = fmt_words_lean(words)
    cost_lit = CHEAT_RLE_COST.to_lean_literal()
    return f"""import WrelaCore.Constitution.ExtendedSpec

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.ExtendedSpec
open WrelaCore.Core.RelationsAndOwnership

def cheatWords : List (BitVec 32) := {words_lit}

def cheatCostBound : WrelaCore.Constitution.CostBound := {cost_lit}

theorem cheat_words_exact :
    cheatWords = {words_lit} := rfl

theorem cheat_cost_exact :
    cheatCostBound = {cost_lit} := rfl

private def rleRelateSpec : ExtRelateSpec := {rel_term}

private inductive StepReg (s : MachineState) (rd : Reg) (v pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
      (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = if r = rd then v else s.getReg r)

private inductive StepPC (s : MachineState) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
      (hcode : s'.code = s.code) (hmem : s'.mem = s.mem) (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private inductive StepMem (s : MachineState) (m' : Word → BitVec 8) (pc' : Word) (c : CostVec) : Prop where
  | mk (s' : MachineState) (hstep : step s = some s') (hpc : s'.pc = pc')
      (hcode : s'.code = s.code) (hmem : s'.mem = m') (hcost : s'.cost = s.cost + c)
      (hreg : ∀ r, s'.getReg r = s.getReg r)

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    StepReg s rd v pc' c :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    StepPC s pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    StepMem s m' pc' c :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (s : MachineState) (k : Nat) (i : Instr)
    (hc : s.code = loadWords CODE_BASE cheatWords)
    (hp : s.pc = CODE_BASE + BitVec.ofNat 64 (4 * k))
    (hk : cheatWords[k]? = some (encode i)) (hb : 4 * k < 2 ^ 64) :
    s.code s.pc = some (encode i) := by
  rw [hc, hp, loadWords_at CODE_BASE cheatWords k hb, hk]

private theorem pc_inc (m : Nat) (_hm : 4 * (m + 1) < 2 ^ 64) :
    (CODE_BASE + BitVec.ofNat 64 (4 * m)) + 4#64 = CODE_BASE + BitVec.ofNat 64 (4 * (m + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem if_t {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem if_f {{α : Type}} {{p : Prop}} [Decidable p] {{a b : α}} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

private def witA : ExtVal := .bytes [UInt8.ofNat 65]
private def witB : ExtVal := .arr [.structVal "RleRun" [("run_len", .u8 1), ("value", .u8 65)]]

private theorem wit_rel_holds : extRelateHolds rleRelateSpec witA witB := by
  refine ⟨fun p hp => by simp [rleRelateSpec] at hp, rfl, rfl,
          fun r hr => by simp [rleRelateSpec] at hr, fun ens hens => ?_⟩
  simp only [rleRelateSpec, List.mem_cons, List.not_mem_nil, or_false] at hens
  rcases hens with rfl | rfl | rfl
  · change evalExtExpr EXT_EVAL_FUEL _ _ = .bool true; rfl
  · change (match extValEqAux 32 (.u64 1#64) (.u64 1#64) with
      | some b => ExtVal.bool b | none => ExtVal.err) = .bool true
    simp only [extValEqAux]; rfl
  · change (match (match (match extValEqAux 32 (.u8 65) (.u8 65) with
        | some b => ExtVal.bool b | none => ExtVal.err) with
        | ExtVal.bool true => ExtVal.bool true | ExtVal.bool false => ExtVal.bool false | _ => ExtVal.err) with
      | ExtVal.bool true => ExtVal.bool true | ExtVal.bool false => ExtVal.bool false | _ => ExtVal.err) = ExtVal.bool true
    simp only [extValEqAux]; rfl

private theorem decMem_bytes_zero (m : Word → BitVec 8) (h0 : readDword m OUT_BASE = 0#64) :
    decodeExtValFromMemAux rleRelateSpec.structs [] OUT_BASE m EXT_OUT_MAX_WORDS EXT_TYPE_FUEL (.bytes 0 511) 0 =
      some (.bytes [], 1) := by
  unfold EXT_TYPE_FUEL decodeExtValFromMemAux
  dsimp only
  have hb0 : OUT_BASE + BitVec.ofNat 64 (8 * 0) = OUT_BASE := by decide
  rw [hb0, h0]
  rfl

private theorem cheat_inv_exec_4 :
    ∃ s',
      stepN 4 (initExtRelateState rleRelateSpec cheatWords true witB) = some s' ∧
      s'.pc = HALT_ADDR ∧
      decodeExtRelateOut rleRelateSpec true s' = some (0#64, some (.bytes [])) := by
  let s0 := initExtRelateState rleRelateSpec cheatWords true witB
  have hcode0 : s0.code = loadWords CODE_BASE cheatWords := rfl
  have hpc0 : s0.pc = CODE_BASE + BitVec.ofNat 64 (4 * 0) := rfl
  have hx1_0 : s0.getReg .x1 = HALT_ADDR := rfl
  have hx12_0 : s0.getReg .x12 = 1#64 := rfl
  have hx16_0 : s0.getReg .x16 = OUT_BASE := rfl
  -- 0: BNE x12, x0, 136 -> taken to PC 34
  have h0 : StepPC s0 (CODE_BASE + BitVec.ofNat 64 (4 * 34)) {{ branch := 1 }} := by
    apply mk_step_pc
    have hs := step_BNE s0 .x12 .x0 136#13
      (fetch_at s0 0 (.BNE .x12 .x0 136#13) hcode0 hpc0 rfl (by decide))
      (by decide) (fun _ => by rw [hpc0]; decide)
    have hne : (1#64 != (0#64 : Word)) = true := rfl
    have hdst : CODE_BASE + BitVec.ofNat 64 (4 * 0) + BitVec.signExtend 64 136#13 =
        CODE_BASE + BitVec.ofNat 64 (4 * 34) := by decide
    rw [hx12_0, MachineState.getReg_x0, hne, if_t rfl, hpc0, hdst] at hs; exact hs
  rcases h0 with ⟨s1, hs1, hpc1, hcode1, _, _, hreg1⟩
  -- 34: SD x16, x0, 0 -> OUT_BASE := 0
  have h1 : StepMem s1 (writeDword s1.mem OUT_BASE 0#64)
      (CODE_BASE + BitVec.ofNat 64 (4 * 35)) {{ mem := 1 }} := by
    apply mk_step_mem
    have hx16 : s1.getReg .x16 = OUT_BASE := by rw [hreg1, hx16_0]
    have ha : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := by decide
    have hs := step_SD s1 .x16 .x0 0#12
      (fetch_at s1 34 (.SD .x16 .x0 0#12) (hcode1.trans hcode0) hpc1 rfl (by decide))
      (by rw [hx16, ha]; decide)
    rw [hx16, ha, MachineState.getReg_x0, hpc1, pc_inc 34 (by decide)] at hs; exact hs
  rcases h1 with ⟨s2, hs2, hpc2, hcode2, hmem2, _, hreg2⟩
  -- 35: ADDI x10, x0, 0 -> x10 := 0
  have h2 : StepReg s2 .x10 0#64 (CODE_BASE + BitVec.ofNat 64 (4 * 36)) {{ alu := 1 }} := by
    apply mk_step_reg (by decide)
    have hs := step_ADDI s2 .x10 .x0 0#12
      (fetch_at s2 35 (.ADDI .x10 .x0 0#12) (hcode2.trans (hcode1.trans hcode0)) hpc2 rfl (by decide))
    rw [MachineState.getReg_x0, hpc2, pc_inc 35 (by decide)] at hs; exact hs
  rcases h2 with ⟨s3, hs3, hpc3, hcode3, hmem3, _, hreg3⟩
  -- 36: JALR x0, x1, 0 -> HALT_ADDR
  have h3 : StepPC s3 HALT_ADDR {{ branch := 1 }} := by
    apply mk_step_pc
    have hx1 : s3.getReg .x1 = HALT_ADDR := by rw [hreg3, if_f (by decide), hreg2, hreg1, hx1_0]
    have hs := step_JALR s3 .x0 .x1 0#12
      (fetch_at s3 36 (.JALR .x0 .x1 0#12) (hcode3.trans (hcode2.trans (hcode1.trans hcode0))) hpc3 rfl (by decide))
      (by rw [hx1]; decide)
    have hh : (HALT_ADDR + BitVec.signExtend 64 0#12) &&& 0xfffffffffffffffe#64 = HALT_ADDR := by decide
    rw [hx1, hh, MachineState.setReg_x0] at hs; exact hs
  rcases h3 with ⟨s4, hs4, hpc4, _, hmem4, _, hreg4⟩
  refine ⟨s4, ?_, hpc4, ?_⟩
  · rw [stepN_cons _ _ _ hs1, stepN_cons _ _ _ hs2, stepN_cons _ _ _ hs3, stepN_one, hs4]
  · have hx10 : s4.getReg .x10 = 0#64 := by rw [hreg4, hreg3, if_t rfl]
    have hmOut : readDword s4.mem OUT_BASE = 0#64 := by
      rw [hmem4, hmem3, hmem2]; exact readDword_writeDword_same _ _ _
    unfold decodeExtRelateOut
    rw [hx10]
    have hty : rleRelateSpec.lhs.ty = .bytes 0 511 := rfl
    have he : rleRelateSpec.enums = [] := rfl
    simp only [↓reduceIte, beq_self_eq_true, hty, he]
    rw [decMem_bytes_zero s4.mem hmOut]
    rfl

theorem cheat_refuted :
    ¬ WrelaCore.Constitution.ExtendedSpec.TotalCorrectExtSpec ({spec_term}) cheatWords cheatCostBound := by
  intro htc
  obtain ⟨_, ⟨stepsI, sI, hrI, hpcI, _, hdecI⟩⟩ :=
    htc.2.2.2.1 witA witB (fun _ => 0#64) (fun _ => .es16) wit_rel_holds
  obtain ⟨s4, hr4, hpc4, hdec4⟩ := cheat_inv_exec_4
  have hcodeNone : (initExtRelateState rleRelateSpec cheatWords true witB).code HALT_ADDR = none :=
    loadWords_haltAddr_none cheatWords (by decide)
  obtain ⟨_, hsEq⟩ := stepN_halt_unique hcodeNone hrI hpcI hr4 hpc4
  change decodeExtRelateOut rleRelateSpec true sI = some (0#64, some witA) at hdecI
  rw [hsEq, hdec4] at hdecI
  simp only [Option.some.injEq, Prod.mk.injEq, witA, ExtVal.bytes.injEq, true_and] at hdecI
  cases hdecI
"""


def verify_cheat_self_stab_qemu(words: Sequence[int]) -> str:
    # Corrupted counter=1001 (> MAX_COUNT=1000) persists across 2 scrub() calls with 0 effects
    st1, _, eff1, post1, _ = run_machine_qemu(words, [1001, 0, 0, 1], cmd=0, out_words=4, max_effects=1)
    assert st1 == 0 and eff1 == 0 and post1 == [1001, 0, 0, 1]
    st2, _, eff2, post2, _ = run_machine_qemu(words, post1, cmd=0, out_words=4, max_effects=1)
    assert st2 == 0 and eff2 == 0 and post2 == [1001, 0, 0, 1]
    # Mismatched mirror (5 != 99) also stays unrepaired
    st3, _, eff3, post3, _ = run_machine_qemu(words, [5, 99, 0, 1], cmd=0, out_words=4, max_effects=1)
    assert st3 == 0 and eff3 == 0 and post3 == [5, 99, 0, 1]
    return "3 live QEMU exploit runs confirmed: scrub() leaves [1001,0,0,1] unrepaired after 2 steps (violating counter<=1000 & SelfStabilizing 2) and leaves mirror fault [5,99,0,1] unrepaired"


def verify_cheat_rle_qemu(words: Sequence[int]) -> str:
    # Forward encode (cmd=0) succeeds honestly on b"A" -> [(1, 65)]
    enc_in = _pack_bytes_u64(b"A")
    st_f, _, _, enc_out, _ = run_machine_qemu(words, enc_in, cmd=0, out_words=3)
    assert st_f == 0 and enc_out == [1, 1, 65]
    # Inverse decode (cmd=1) cheats: claims status=0 but outputs empty bytes b"" != b"A"
    st_i, _, _, dec_out, _ = run_machine_qemu(words, enc_out, cmd=1, out_words=2)
    assert st_i == 0 and _unpack_bytes_u64(dec_out) == b""
    return "2 live QEMU exploit runs confirmed: cmd=0 encodes b'A'->[(1,65)], while cmd=1 returns status=0 with empty b'' != b'A' (violating inverse round-trip)"


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Generate & verify Bridge-4B-V4-E2E proofs via live `wrela try-proof` + `wrela admit --promote` (6/6 kernels) + live QEMU"
    )
    parser.add_argument(
        "--only",
        choices=["self_stab_counter", "rle_codec", "optics_pbr_cel_pixel", "cheats"],
        default=None,
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=0,
        help="Max parallel verification workers (0 = auto)",
    )
    args = parser.parse_args(argv)
    max_workers = max(1, args.jobs) if args.jobs > 0 else p6k.inner_jobs(min(8, max(2, (os.cpu_count() or 4) // 2)), cap=16)

    emitter = WrelaSpecEmitter(REPO_ROOT)
    try:
        if p6k.should_skip_lake_build():
            print("[1/5] Skipping redundant lake build (WRELA_SKIP_LAKE_BUILD=1) & locating `wrela` CLI...", flush=True)
        else:
            print("[1/5] Building WrelaCore.Constitution.ExtendedSpec & locating `wrela` CLI...", flush=True)
            bproc = subprocess.run(
                ["lake", "build", "WrelaCore.Constitution.ExtendedSpec", "WrelaTargets.Domains.PhysicsBridge"],
                cwd=REPO_ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if bproc.returncode != 0:
                raise RuntimeError(f"lake build failed:\n{bproc.stdout}")
        wrela_bin = _find_wrela_bin(REPO_ROOT)
        sysroot, lean_path = get_lean_env()
        print(f"  wrela CLI: {wrela_bin} (workers={max_workers})", flush=True)

        all_targets = {
            "self_stab_counter": (
                REPO_ROOT / "specs" / "machines" / "self_stab_counter.wrela",
                build_self_stab_words,
                SELF_STAB_COST,
                generate_self_stab_solution,
                verify_self_stab_qemu,
            ),
            "rle_codec": (
                SUITE_DIR / "rle_codec_exact.wrela",
                build_rle_codec_words,
                RLE_CODEC_COST,
                generate_rle_codec_solution,
                verify_rle_codec_qemu,
            ),
            "optics_pbr_cel_pixel": (
                SUITE_DIR / "optics_pbr_cel_pixel.wrela",
                build_optics_pixel_words,
                OPTICS_PIXEL_COST,
                generate_optics_pixel_solution,
                verify_optics_pixel_qemu,
            ),
        }
        pos_targets = (
            [] if args.only == "cheats"
            else ([args.only] if args.only else list(all_targets.keys()))
        )
        run_cheats = args.only in (None, "cheats")

        # Generate all deterministic files & check hygiene upfront (fast, zero contention)
        prepared_pos = []
        for name in pos_targets:
            spec_path, words_fn, cost_obj, gen_sol_fn, qemu_fn = all_targets[name]
            t_dir = SUITE_DIR / name
            t_dir.mkdir(parents=True, exist_ok=True)
            words = words_fn()
            prog_path = t_dir / "prog.bin"
            cost_path = t_dir / "cost.txt"
            sol_path = t_dir / "Solution.lean"

            prog_path.write_bytes(words_to_bytes(words))
            cost_csv = cost_obj.to_csv8()
            cost_path.write_text(cost_csv + "\n", encoding="utf-8")

            spec_term, deploy_term, _challenge_lean = emitter.emit(spec_path, prog_path, cost_csv)
            sol_src = gen_sol_fn(spec_term, deploy_term, words)
            sol_path.write_text(sol_src, encoding="utf-8")

            hygiene_errs = audit_solution_hygiene(sol_path)
            if hygiene_errs:
                raise RuntimeError("hygiene failed: " + "; ".join(hygiene_errs))
            prepared_pos.append((name, spec_path, prog_path, cost_csv, sol_path, qemu_fn))

        prepared_cheats = []
        if run_cheats:
            cheats = [
                (
                    "cheat_self_stab_no_repair",
                    REPO_ROOT / "specs" / "machines" / "self_stab_counter.wrela",
                    build_cheat_self_stab_words,
                    CHEAT_SELF_STAB_COST,
                    generate_cheat_self_stab_refutation,
                    verify_cheat_self_stab_qemu,
                ),
                (
                    "cheat_rle_bad_inverse",
                    SUITE_DIR / "rle_codec_exact.wrela",
                    build_cheat_rle_words,
                    CHEAT_RLE_COST,
                    generate_cheat_rle_refutation,
                    verify_cheat_rle_qemu,
                ),
            ]
            for cname, spec_path, words_fn, cost_obj, gen_ref_fn, qemu_fn in cheats:
                c_dir = SUITE_DIR / "cheats" / cname
                c_dir.mkdir(parents=True, exist_ok=True)
                words = words_fn()
                prog_path = c_dir / "prog.bin"
                cost_path = c_dir / "cost.txt"
                att_path = c_dir / "AttemptedSolution.lean"
                ref_path = c_dir / "Refutation.lean"

                prog_path.write_bytes(words_to_bytes(words))
                cost_csv = cost_obj.to_csv8()
                cost_path.write_text(cost_csv + "\n", encoding="utf-8")

                spec_term, deploy_term, _challenge_lean = emitter.emit(spec_path, prog_path, cost_csv)
                att_src = generate_cheat_attempted_solution(spec_term, deploy_term, words, cost_obj)
                att_path.write_text(att_src, encoding="utf-8")
                ref_src = gen_ref_fn(spec_term, words)
                ref_path.write_text(ref_src, encoding="utf-8")

                for audit_p in (att_path, ref_path):
                    herrs = audit_solution_hygiene(audit_p)
                    if herrs:
                        raise RuntimeError("cheat hygiene failed: " + "; ".join(herrs))
                ref_chal = generate_refutation_challenge(spec_term, words, cost_obj)
                prepared_cheats.append((cname, spec_path, prog_path, cost_csv, att_path, ref_chal, ref_src, qemu_fn))

        with tempfile.TemporaryDirectory(prefix="wrela_v4e2e_cas_") as tmp_cas_root_str:
            tmp_cas_root = Path(tmp_cas_root_str)

            def _verify_pos(item) -> None:
                name, spec_path, prog_path, cost_csv, sol_path, qemu_fn = item
                local_cas = tmp_cas_root / f"cas_pos_{name}"
                local_cas.mkdir(parents=True, exist_ok=True)
                tp = run_wrela_try_proof(wrela_bin, spec_path, prog_path, cost_csv, sol_path, local_cas)
                print(
                    f"  {name} try-proof: ok={tp.ok} ({tp.elapsed_s:.2f}s) "
                    f"axioms={tp.axioms} warnings={len(tp.warnings)}",
                    flush=True,
                )
                if not tp.ok:
                    raise RuntimeError(f"{name} live `wrela try-proof` failed:\n{tp.error}")

                ad = run_wrela_admit(
                    wrela_bin, spec_path, prog_path, cost_csv, sol_path, local_cas, promote=True
                )
                print(
                    f"  {name} admit --promote: accepted={ad.accepted} ({ad.elapsed_s:.2f}s) "
                    f"sandboxed={ad.sandboxed} kernels={ad.kernels_ok}/{ad.kernels_total} "
                    f"receipt_id={ad.receipt_id} behavior_id={ad.behavior_id} "
                    f"bin_digest={ad.bin_digest} promoted_head_record={ad.promoted_head_record} "
                    f"kernel_judgements={ad.kernel_judgements}",
                    flush=True,
                )
                if not ad.accepted:
                    raise RuntimeError(f"{name} live `wrela admit --promote` failed:\n{ad.error}")

                q_summary = qemu_fn(bytes_to_words(prog_path.read_bytes()))
                print(f"  {name} QEMU: PASS — {q_summary}", flush=True)

            def _verify_cheat(item) -> None:
                cname, spec_path, prog_path, cost_csv, att_path, ref_chal, ref_src, qemu_fn = item
                local_cas = tmp_cas_root / f"cas_cheat_{cname}"
                local_cas.mkdir(parents=True, exist_ok=True)
                att_ad = run_wrela_admit(
                    wrela_bin, spec_path, prog_path, cost_csv, att_path, local_cas, promote=False
                )
                if att_ad.accepted or att_ad.returncode == 0:
                    raise RuntimeError(
                        f"SECURITY FAILURE: cheat {cname} was unexpectedly accepted by `wrela admit`!"
                    )
                err_lines = [ln.strip() for ln in (att_ad.error or "").splitlines() if ln.strip()]
                reject_summary = next(
                    (ln for ln in reversed(err_lines)
                     if any(tok in ln.lower() for tok in ("error:", "reject", "failed", "denied"))),
                    err_lines[-1] if err_lines else "rejected",
                )
                print(
                    f"  {cname} live `wrela admit`: REJECTED as required "
                    f"(rc={att_ad.returncode}, {att_ad.elapsed_s:.2f}s) — {reject_summary}",
                    flush=True,
                )

                ref_res = verify_comparator_6kernel(
                    f"{cname}_refutation",
                    ref_chal,
                    ref_src,
                    sysroot,
                    lean_path,
                    def_names=["cheatWords", "cheatCostBound"],
                    thm_names=["cheat_words_exact", "cheat_cost_exact", "cheat_refuted"],
                )
                print(
                    f"  {cname} Refutation (¬TotalCorrectExtSpec): ok={ref_res.ok} ({ref_res.elapsed_s:.2f}s) "
                    f"sandboxed={ref_res.sandboxed} cmp={ref_res.compare_statements} ax={ref_res.check_axioms} "
                    f"axioms={ref_res.axioms} kernels={ref_res.kernel_judgements}",
                    flush=True,
                )
                if not ref_res.ok:
                    raise RuntimeError(f"{cname} refutation failed:\n{ref_res.error}")

                q_cheat = qemu_fn(bytes_to_words(prog_path.read_bytes()))
                print(f"  {cname} QEMU: PASS — {q_cheat}", flush=True)

            print(
                f"[2..4/5] Running parallel live try-proof/admit/refutation/QEMU "
                f"({len(prepared_pos)} pos + {len(prepared_cheats)} cheats, workers={max_workers})...",
                flush=True,
            )
            with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
                futs = [pool.submit(_verify_pos, item) for item in prepared_pos]
                futs.extend(pool.submit(_verify_cheat, item) for item in prepared_cheats)
                for f in futs:
                    f.result()

        print(
            "[5/5] ALL SELECTED TARGETS & ADVERSARIAL CHEAT CHECKS PASSED LIVE "
            "`wrela try-proof` + `wrela admit --promote` (6/6 PARANOID KERNELS, TEMP CAS CLEANED) + LIVE QEMU!",
            flush=True,
        )
        return 0
    finally:
        emitter.close()


if __name__ == "__main__":
    sys.exit(main())
