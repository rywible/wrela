#!/usr/bin/env python3
"""
Compiler Driver & Live RV64IM Differential Verifier (`cas_seed/ir/ir_compiler.py`).

Extracts the exact Lean-verified RV64IM machine words and certified `CostBound`
values from `WrelaIRToRv64`, checks the pre-proof code-size headroom gate
(`words.length <= 510`, i.e., `<= 50%` of `MAX_CODE_WORDS = 1020`), builds static
RV64IM ELF64 executables matching Wrela's flat-memory ABI (`standardFrame`), and
executes ALL FOUR compiled RV64IM binaries live on `qemu-riscv64` with 3-way
differential parity against Lean `evalIRProg` and Lean `WrelaCore.Isa.Rv64.stepN`.

Tier 3 untrusted tooling — never trusted without Tier 0 admission.
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import shutil
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

# Wrela flat-memory ABI constants (must match `WrelaCore.Isa.Rv64` & `Bridge.lean`)
RAM_BASE = 0x40000000
IN_BASE = 0x40000000
OUT_BASE = 0x40004000
EFFECT_BASE = 0x40006000
SCRATCH_BASE = 0x40008000
INIT_SP = 0x4000FFF0
RAM_SIZE = 0x10000  # 64 KiB [0x40000000, 0x40010000)

HARNESS_BASE = 0x50000000
HARNESS_SIZE = 0x1000

CODE_BASE = 0x80000000
HALT_ADDR = 0x80001000
ENTRY_ADDR = 0x80001800
CODE_SIZE = 0x2000

MAX_CODE_WORDS = 1020
HEADROOM_LIMIT = 510  # <= 50% of 1020
MASK64 = (1 << 64) - 1

PROGRAMS = [
    ("search_argmin", "WrelaIRSpecLib.searchArgminIR", "WrelaIRToRv64.rv64SearchArgminWords"),
    ("funded_ledger", "WrelaIRSpecLib.fundedLedgerIR", "WrelaIRToRv64.rv64FundedLedgerWords"),
    ("seats_bitset", "WrelaIRSpecLib.seatsBitsetIR", "WrelaIRToRv64.rv64SeatsBitsetWords"),
    ("seats_sorted_set", "WrelaIRSpecLib.seatsSortedSetIR", "WrelaIRToRv64.rv64SeatsSortedSetWords"),
]


# ---------------------------------------------------------------------------
# Minimal RV64I instruction encoders for the ELF64 entry shim & halt trampoline
# ---------------------------------------------------------------------------

def _enc_i(imm: int, rs1: int, funct3: int, rd: int, opcode: int) -> int:
    return (((imm & 0xFFF) << 20) | ((rs1 & 0x1F) << 15) | ((funct3 & 0x7) << 12)
            | ((rd & 0x1F) << 7) | (opcode & 0x7F))


def _enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
    u = imm & 0xFFF
    hi7 = (u >> 5) & 0x7F
    lo5 = u & 0x1F
    return ((hi7 << 25) | ((rs2 & 0x1F) << 20) | ((rs1 & 0x1F) << 15)
            | ((funct3 & 0x7) << 12) | (lo5 << 7) | (opcode & 0x7F))


def _enc_u(imm20: int, rd: int, opcode: int) -> int:
    return ((imm20 & 0xFFFFF) << 12) | ((rd & 0x1F) << 7) | (opcode & 0x7F)


def _enc_j(imm: int, rd: int, opcode: int = 0x6F) -> int:
    assert imm % 2 == 0 and -(1 << 20) <= imm <= (1 << 20) - 2
    u = imm & 0x1FFFFF
    b20 = (u >> 20) & 0x1
    b10_1 = (u >> 1) & 0x3FF
    b11 = (u >> 11) & 0x1
    b19_12 = (u >> 12) & 0xFF
    return ((b20 << 31) | (b10_1 << 21) | (b11 << 20) | (b19_12 << 12)
            | ((rd & 0x1F) << 7) | (opcode & 0x7F))


def ADDI(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x0, rd, 0x13)


def LUI(rd: int, imm20: int) -> int:
    return _enc_u(imm20, rd, 0x37)


def LD(rd: int, rs1: int, imm: int) -> int:
    return _enc_i(imm, rs1, 0x3, rd, 0x03)


def SD(rs1: int, rs2: int, imm: int) -> int:
    return _enc_s(imm, rs2, rs1, 0x3)


def JAL(rd: int, imm: int) -> int:
    return _enc_j(imm, rd)


ECALL = 0x00000073


@dataclass
class CompiledProgram:
    name: str
    mode: str
    out_words: int
    max_effects: int
    words: List[int]
    cost_bound: Dict[str, int]
    cost_csv: str = ""
    abi: str = "internal"


@dataclass
class QemuRunResult:
    x10: int
    x11: int
    x12: int
    out_words: List[int]
    effects: List[Tuple[int, int, int, int]]


def build_rv64im_elf64(
    words: Sequence[int],
    mode: str,
    in_words: Sequence[int],
    args: Tuple[int, int, int, int],
    out_words: int,
    max_effects: int,
) -> bytes:
    """Build a static RV64IM ELF64 executable matching Wrela `standardFrame`."""
    if len(words) > MAX_CODE_WORDS:
        raise ValueError(f"Program exceeds MAX_CODE_WORDS ({len(words)} > {MAX_CODE_WORDS})")

    ram = bytearray(RAM_SIZE)
    for idx, w in enumerate(in_words):
        struct.pack_into("<Q", ram, idx * 8, w & MASK64)

    # Initial GPR image at HARNESS_BASE + 0x000..0x0FF matching `initPureRegsAt` / `initMachineRegsAt`
    regs = [0] * 32
    regs[1] = HALT_ADDR
    regs[2] = INIT_SP
    regs[10] = IN_BASE
    regs[11] = len(in_words) & MASK64
    regs[12] = args[0] & MASK64
    regs[13] = args[1] & MASK64
    regs[14] = args[2] & MASK64
    regs[15] = args[3] & MASK64
    regs[16] = OUT_BASE
    if mode == "machine":
        regs[17] = EFFECT_BASE

    harness = bytearray(HARNESS_SIZE)
    for r in range(32):
        struct.pack_into("<Q", harness, r * 8, regs[r] & MASK64)

    code = bytearray(CODE_SIZE)
    for idx, w in enumerate(words):
        struct.pack_into("<I", code, idx * 4, w & 0xFFFFFFFF)

    # Halt & dump trampoline at HALT_ADDR = 0x80001000:
    # Saves x10, x11, x12 to HARNESS_BASE + 0x100..0x117, writes them + OUT_BASE + EFFECT_BASE to stdout.
    tramp: List[int] = [
        LUI(5, HARNESS_BASE >> 12),
        SD(5, 10, 0x100),
        SD(5, 11, 0x108),
        SD(5, 12, 0x110),
        # write(1, 0x50000100, 24)
        ADDI(10, 0, 1),
        ADDI(11, 5, 0x100),
        ADDI(12, 0, 24),
        ADDI(17, 0, 64),
        ECALL,
    ]
    out_bytes = out_words * 8
    if out_bytes > 0:
        assert out_bytes <= 2040, f"out_bytes too large: {out_bytes}"
        tramp.extend([
            ADDI(10, 0, 1),
            LUI(11, OUT_BASE >> 12),
            ADDI(12, 0, out_bytes),
            ADDI(17, 0, 64),
            ECALL,
        ])
    eff_bytes = max_effects * 32
    if eff_bytes > 0:
        assert eff_bytes <= 2040, f"eff_bytes too large: {eff_bytes}"
        tramp.extend([
            ADDI(10, 0, 1),
            LUI(11, EFFECT_BASE >> 12),
            ADDI(12, 0, eff_bytes),
            ADDI(17, 0, 64),
            ECALL,
        ])
    # exit_group(0)
    tramp.extend([
        ADDI(10, 0, 0),
        ADDI(17, 0, 94),
        ECALL,
    ])
    assert len(tramp) * 4 <= 0x800
    for idx, w in enumerate(tramp):
        struct.pack_into("<I", code, 0x1000 + idx * 4, w & 0xFFFFFFFF)

    # Entry shim at ENTRY_ADDR = 0x80001800: loads x1..x31 from HARNESS_BASE and jumps to CODE_BASE
    entry: List[int] = [LUI(31, HARNESS_BASE >> 12)]
    for r in range(1, 31):
        entry.append(LD(r, 31, 8 * r))
    entry.append(LD(31, 31, 8 * 31))
    cur_pc = ENTRY_ADDR + len(entry) * 4
    entry.append(JAL(0, CODE_BASE - cur_pc))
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
    header_page = ehdr + phdrs + b"\x00" * (0x1000 - len(ehdr) - len(phdrs))
    return header_page + bytes(ram) + bytes(harness) + bytes(code)


_BPF_LD_W_ABS = 0x20
_BPF_JMP_JEQ_K = 0x15
_BPF_JMP_JSET_K = 0x45
_BPF_RET_K = 0x06
_SECCOMP_RET_KILL_PROCESS = 0x8000_0000
_SECCOMP_RET_ALLOW = 0x7FFF_0000
_SECCOMP_RET_ERRNO_ENOSYS = 0x0005_0026
_AUDIT_ARCH_X86_64 = 0xC000_003E
_OPENAT_FORBIDDEN_WRITE_FLAGS = 0x0040_0643

_QEMU_X86_64_ALLOW = sorted(set([
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21,
    22, 24, 25, 27, 28, 32, 33, 35, 39, 53, 56, 59, 60, 61, 63, 72, 79, 89, 97,
    99, 102, 104, 107, 108, 110, 125, 127, 131, 137, 138, 143, 145, 146, 147,
    157, 158, 160, 186, 200, 202, 204, 217, 218, 221, 228, 229, 230, 231, 232,
    233, 234, 254, 262, 267, 270, 271, 273, 281, 290, 291, 292, 293, 294, 302,
    309, 318, 319, 324, 330, 331, 332, 334, 435,
]))
_IO_URING_X86_64_ENOSYS = [425, 426, 427]


def _bpf(code: int, jt: int, jf: int, k: int) -> bytes:
    return struct.pack("<HBBI", code, jt, jf, k)


def _build_qemu_seccomp_bpf_x86_64() -> bytes:
    assert platform.machine() == "x86_64", f"expected x86_64, got {platform.machine()}"
    allow = _QEMU_X86_64_ALLOW
    enosys = _IO_URING_X86_64_ENOSYS
    prog = bytearray()
    prog += _bpf(_BPF_LD_W_ABS, 0, 0, 4)
    prog += _bpf(_BPF_JMP_JEQ_K, 1, 0, _AUDIT_ARCH_X86_64)
    prog += _bpf(_BPF_RET_K, 0, 0, _SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(_BPF_LD_W_ABS, 0, 0, 0)
    # Deny write/create openat
    prog += _bpf(_BPF_JMP_JEQ_K, 0, 6, 257)
    prog += _bpf(_BPF_LD_W_ABS, 0, 0, 36)
    prog += _bpf(_BPF_JMP_JEQ_K, 0, 3, 0)
    prog += _bpf(_BPF_LD_W_ABS, 0, 0, 32)
    prog += _bpf(_BPF_JMP_JSET_K, 1, 0, _OPENAT_FORBIDDEN_WRITE_FLAGS)
    prog += _bpf(_BPF_RET_K, 0, 0, _SECCOMP_RET_ALLOW)
    prog += _bpf(_BPF_RET_K, 0, 0, _SECCOMP_RET_KILL_PROCESS)
    m = len(enosys)
    n = len(allow)
    for i, nr in enumerate(enosys):
        prog += _bpf(_BPF_JMP_JEQ_K, m + n + 1 - i, 0, nr)
    for j, nr in enumerate(allow):
        prog += _bpf(_BPF_JMP_JEQ_K, n - j, 0, nr)
    prog += _bpf(_BPF_RET_K, 0, 0, _SECCOMP_RET_KILL_PROCESS)
    prog += _bpf(_BPF_RET_K, 0, 0, _SECCOMP_RET_ALLOW)
    prog += _bpf(_BPF_RET_K, 0, 0, _SECCOMP_RET_ERRNO_ENOSYS)
    return bytes(prog)


_CACHED_QEMU_BPF: Optional[bytes] = None


def run_rv64im_qemu(
    prog: CompiledProgram,
    in_words: Sequence[int],
    args: Tuple[int, int, int, int],
    tmpdir: Path,
) -> QemuRunResult:
    """Execute a compiled RV64IM binary live inside `bwrap + seccomp-bpf + qemu-riscv64`."""
    global _CACHED_QEMU_BPF
    bwrap_bin = shutil.which("bwrap")
    qemu_bin = shutil.which("qemu-riscv64")
    if not bwrap_bin:
        raise RuntimeError("bwrap not found on PATH; refusing unsandboxed qemu-riscv64 execution")
    if not qemu_bin:
        raise RuntimeError("qemu-riscv64 not found on PATH")
    qemu_resolved = str(Path(qemu_bin).resolve())
    if _CACHED_QEMU_BPF is None:
        _CACHED_QEMU_BPF = _build_qemu_seccomp_bpf_x86_64()

    elf_bytes = build_rv64im_elf64(
        prog.words, prog.mode, in_words, args, prog.out_words, prog.max_effects
    )
    elf_path = tmpdir / f"{prog.name}.elf"
    elf_path.write_bytes(elf_bytes)
    os.chmod(elf_path, 0o755)

    sandbox_dir = "/sandbox_elfs"
    cmd: List[str] = [bwrap_bin]
    seen_dsts: Set[str] = set()
    for d in ("/usr", "/lib", "/lib64", "/bin"):
        if os.path.exists(d):
            cmd += ["--ro-bind", d, d]
            seen_dsts.add(d)
    qemu_parent = str(Path(qemu_resolved).parent)
    if not any(qemu_parent == p or qemu_parent.startswith(p + "/") for p in ("/usr", "/bin", "/lib", "/lib64")):
        if qemu_parent not in seen_dsts:
            cmd += ["--ro-bind", qemu_parent, qemu_parent]
            seen_dsts.add(qemu_parent)
    cmd += [
        "--size", "67108864",
        "--tmpfs", "/tmp",
        "--dev", "/dev",
        "--proc", "/proc",
        "--ro-bind", str(tmpdir), sandbox_dir,
        "--clearenv",
        "--setenv", "PATH", "/usr/bin:/bin",
        "--unshare-all",
        "--cap-drop", "ALL",
        "--hostname", "wrela-rv64-sandbox",
        "--new-session",
        "--die-with-parent",
    ]
    with tempfile.TemporaryFile() as bpf_file:
        bpf_file.write(_CACHED_QEMU_BPF)
        bpf_file.flush()
        bpf_file.seek(0)
        fd = bpf_file.fileno()
        full_cmd = cmd + ["--seccomp", str(fd), "--", qemu_resolved, f"{sandbox_dir}/{elf_path.name}"]
        proc = subprocess.run(
            full_cmd,
            capture_output=True,
            pass_fds=(fd,),
            timeout=30,
            check=False,
        )
    if proc.returncode != 0:
        raise RuntimeError(
            f"bwrap + seccomp + qemu-riscv64 failed for {prog.name} (rc={proc.returncode}): "
            f"{proc.stderr.decode('utf-8', errors='replace')}"
        )
    expected_bytes = 24 + prog.out_words * 8 + prog.max_effects * 32
    if len(proc.stdout) != expected_bytes:
        raise RuntimeError(
            f"qemu-riscv64 output size mismatch for {prog.name}: "
            f"got {len(proc.stdout)}, expected {expected_bytes}"
        )
    x10, x11, x12 = struct.unpack_from("<QQQ", proc.stdout, 0)
    off = 24
    out_words = list(struct.unpack_from(f"<{prog.out_words}Q", proc.stdout, off)) if prog.out_words else []
    off += prog.out_words * 8
    eff_count = x12 if prog.mode == "machine" else 0
    if eff_count > prog.max_effects:
        raise RuntimeError(f"{prog.name} emitted {eff_count} effects > max_effects={prog.max_effects}")
    effects: List[Tuple[int, int, int, int]] = []
    for k in range(eff_count):
        tag, a0, a1, a2 = struct.unpack_from("<QQQQ", proc.stdout, off + k * 32)
        effects.append((tag, a0, a1, a2))
    return QemuRunResult(x10=x10, x11=x11, x12=x12, out_words=out_words, effects=effects)


# ---------------------------------------------------------------------------
# Extract compiled RV64IM binaries + Lean IR/RV64 reference outputs from Lean
# ---------------------------------------------------------------------------

EXTRACT_LEAN_DRIVER = r'''
import Lean
import WrelaIR
import WrelaIRSpecLib
import WrelaIRToRv64

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open Lean Meta
open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution
open WrelaIR
open WrelaIRSpecLib
open WrelaIRToRv64

private def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def jsonU64List (xs : List U64) : String :=
  "[" ++ String.intercalate "," (xs.map (fun w => toString w.toNat)) ++ "]"

private def jsonEffNat (e : Nat × Nat × Nat × Nat) : String :=
  s!"[{e.1},{e.2.1},{e.2.2.1},{e.2.2.2}]"

private def jsonEff (e : EffectRecord) : String :=
  s!"[{e.tag.toNat},{e.arg0.toNat},{e.arg1.toNat},{e.arg2.toNat}]"

private def jsonEffList (es : List EffectRecord) : String :=
  "[" ++ String.intercalate "," (es.map jsonEff) ++ "]"

private def runRv64UntilHalt (fuel : Nat) (s : MachineState) : Option (Nat × MachineState) :=
  go 0 fuel s
where
  go (done : Nat) : Nat → MachineState → Option (Nat × MachineState)
    | 0, cur => if cur.pc == HALT_ADDR then some (done, cur) else none
    | k + 1, cur =>
        if cur.pc == HALT_ADDR then some (done, cur)
        else match step cur with
          | some nxt => go (done + 1) k nxt
          | none => none

private partial def decodeNatExpr (e : Expr) : MetaM Nat := do
  let e ← whnf e
  if let some n := e.rawNatLit? then
    return n
  if e.isConstOf ``Nat.zero then
    return 0
  if e.isAppOfArity ``Nat.succ 1 then
    return (← decodeNatExpr (e.getArg! 0)) + 1
  if e.isAppOfArity ``OfNat.ofNat 3 then
    return (← decodeNatExpr (e.getArg! 1))
  throwError "decodeNatExpr: unexpected expr {e}"

private def decodeBvExpr (w : Nat) (e : Expr) : MetaM Nat := do
  let eNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) e
  decodeNatExpr eNat

private partial def decodeListExpr (decElem : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let mut cur := e
  let mut acc : Array α := #[]
  while true do
    cur ← whnf cur
    if cur.isAppOf ``List.nil then
      break
    else if cur.isAppOfArity ``List.cons 3 then
      let hd ← decElem (cur.getArg! 1)
      acc := acc.push hd
      cur := cur.getArg! 2
    else
      throwError "decodeListExpr: unexpected expr {cur}"
  return acc.toList

private def decodeAxisBound (e : Expr) : MetaM AxisBound := do
  let e ← whnf e
  let args := e.getAppArgs
  if args.size != 5 then
    throwError "decodeAxisBound: expected 5 args, got {args.size} in {e}"
  return {
    linNum := ← decodeNatExpr args[0]!
    linDen := ← decodeNatExpr args[1]!
    logMul := ← decodeNatExpr args[2]!
    quadMul := ← decodeNatExpr args[3]!
    constVal := ← decodeNatExpr args[4]!
  }

private def decodeCostBound (e : Expr) : MetaM CostBound := do
  let e ← whnf e
  let args := e.getAppArgs
  if args.size != 4 then
    throwError "decodeCostBound: expected 4 args, got {args.size} in {e}"
  return {
    alu := ← decodeAxisBound args[0]!
    mem := ← decodeAxisBound args[1]!
    branch := ← decodeAxisBound args[2]!
    mulDiv := ← decodeAxisBound args[3]!
  }

private def axisCsv (a : AxisBound) : String :=
  s!"{a.linNum},{a.linDen},{a.logMul},{a.quadMul},{a.constVal}"

private def costBoundCsv (cb : CostBound) : String :=
  s!"{axisCsv cb.alu},{axisCsv cb.mem},{axisCsv cb.branch},{axisCsv cb.mulDiv}"

private def decodeEffectRecord (e : Expr) : MetaM (Nat × Nat × Nat × Nat) := do
  let e ← whnf e
  let args := e.getAppArgs
  if args.size != 4 then
    throwError "decodeEffectRecord: expected 4 args, got {args.size}"
  return (← decodeBvExpr 64 args[0]!, ← decodeBvExpr 64 args[1]!,
          ← decodeBvExpr 64 args[2]!, ← decodeBvExpr 64 args[3]!)

private def decodeOptIRResultJson (e : Expr) : MetaM String := do
  let e ← whnf e
  if e.isAppOf ``Option.none then
    return "null"
  if e.isAppOfArity ``Option.some 2 then
    let r ← whnf (e.getArg! 1)
    let args := r.getAppArgs
    if args.size != 4 then
      throwError "decodeOptIRResultJson: expected 4 args on IRResult, got {args.size}"
    let st ← decodeBvExpr 64 args[0]!
    let rep ← decodeBvExpr 64 args[1]!
    let ow ← decodeListExpr (decodeBvExpr 64) args[2]!
    let ef ← decodeListExpr decodeEffectRecord args[3]!
    let efStr := "[" ++ String.intercalate "," (ef.map jsonEffNat) ++ "]"
    return s!"\{\"status\":{st},\"reply\":{rep},\"out_words\":{jsonNatList ow},\"effects\":{efStr}}"
  throwError "decodeOptIRResultJson: unexpected Option {e}"

private def emitProgMeta (name mode : String) (outWords maxEffects : Nat)
    (wordsConst cbFn progConst : Name) : MetaM (List InstWord × String) := do
  let wordsNat ← decodeListExpr (decodeBvExpr 32) (mkConst wordsConst)
  let words : List InstWord := wordsNat.map (BitVec.ofNat 32)
  let cb ← decodeCostBound (mkApp (mkConst cbFn) (mkConst progConst))
  let cv := cb.eval outWords
  let j := s!"\{\"name\":\"{name}\",\"mode\":\"{mode}\",\"out_words\":{outWords},\"max_effects\":{maxEffects},\"word_count\":{words.length},\"words\":{jsonNatList wordsNat},\"cost_csv\":\"{costBoundCsv cb}\",\"cost_bound\":\{\"alu\":{cv.alu},\"mem\":{cv.mem},\"branch\":{cv.branch},\"mulDiv\":{cv.mulDiv}}}"
  return (words, j)

private def checkParityMeta (label : String) (isPure : Bool) (outWords : Nat)
    (irExpr : Expr) (words : List InstWord) (inWords : List U64) (a1 a2 a3 a4 : U64) : MetaM String := do
  let irStr ← decodeOptIRResultJson irExpr
  let s0 :=
    if isPure then initPureState words { arrays := [inWords], scalars := [a1, a2, a3, a4] }
    else initMachineState words inWords a1 a2 a3 a4
  let rvStr := match runRv64UntilHalt 50000 s0 with
    | none => "null"
    | some (steps, ms) =>
        let effCnt := if isPure then 0 else (ms.getReg .x12).toNat
        let ow := readOutWords ms.mem outWords
        let ef := readEffects ms.mem effCnt
        s!"\{\"steps\":{steps},\"x10\":{(ms.getReg .x10).toNat},\"x11\":{(ms.getReg .x11).toNat},\"x12\":{(ms.getReg .x12).toNat},\"out_words\":{jsonU64List ow},\"effects\":{jsonEffList ef}}"
  return s!"\{\"label\":\"{label}\",\"ir\":{irStr},\"rv64\":{rvStr}}"

private noncomputable def irEvalCase1 : Option IRResult :=
  evalIRProg searchArgminIR (IRInput.ofPureArray [10#64, 5#64, 5#64, 5#64] 0#64 0#64 0#64 0#64)
private noncomputable def irEvalCase2 : Option IRResult :=
  evalIRProg searchArgminIR (IRInput.ofPureArray [9#64, 3#64, 7#64, 3#64, 1#64, 5#64] 0#64 0#64 0#64 0#64)
private noncomputable def irEvalCase3 : Option IRResult :=
  evalIRProg fundedLedgerIR (IRInput.ofMachine [1000#64, 500#64, 200#64, 100#64, 0#64, 0#64, 0#64, 0#64] 0#64 0#64 3#64 250#64)
private noncomputable def irEvalCase4 : Option IRResult :=
  evalIRProg fundedLedgerIR (IRInput.ofMachine [1000#64, 500#64, 200#64, 100#64, 0#64, 0#64, 0#64, 0#64] 0#64 1#64 0#64 501#64)
private noncomputable def irEvalCase5 : Option IRResult :=
  evalIRProg seatsBitsetIR (IRInput.ofMachine [0#64] 0#64 0#64 0#64 0#64)
private noncomputable def irEvalCase6 : Option IRResult :=
  evalIRProg seatsSortedSetIR (IRInput.ofMachine sortedSetInit 0#64 0#64 0#64 0#64)

#eval show MetaM Unit from do
  let (wArgmin, jArgmin) ← emitProgMeta "search_argmin" "pure" 0 0
    ``rv64SearchArgminWords ``irRv64CostBound ``searchArgminIR
  let (wLedger, jLedger) ← emitProgMeta "funded_ledger" "machine" 8 1
    ``rv64FundedLedgerWords ``irRv64CostBound ``fundedLedgerIR
  let (wBitset, jBitset) ← emitProgMeta "seats_bitset" "machine" 1 0
    ``rv64SeatsBitsetWords ``irRv64CostBound ``seatsBitsetIR
  let (wSorted, jSorted) ← emitProgMeta "seats_sorted_set" "machine" 65 0
    ``rv64SeatsSortedSetWords ``irRv64CostBound ``seatsSortedSetIR

  let (_, jcArgmin) ← emitProgMeta "search_argmin" "pure" 0 0
    ``rv64CanonSearchArgminWords ``irRv64CanonCostBound ``searchArgminIR
  let (_, jcLedger) ← emitProgMeta "funded_ledger" "machine" 8 1
    ``rv64CanonFundedLedgerWords ``irRv64CanonCostBound ``fundedLedgerCanonIR
  let (_, jcBitset) ← emitProgMeta "seats_bitset" "machine" 1 0
    ``rv64CanonSeatsBitsetWords ``irRv64CanonCostBound ``seatsBitsetIR
  let (_, jcSorted) ← emitProgMeta "seats_sorted_set" "machine" 1 0
    ``rv64CanonSeatsSortedSetWords ``irRv64CanonCostBound ``seatsSortedSetInterchangeIR

  let ledgerSt : List U64 := [1000#64, 500#64, 200#64, 100#64, 0#64, 0#64, 0#64, 0#64]
  let sortedInit : List U64 := sortedSetInit
  let checks ← [
    checkParityMeta "argmin_tie" true 0 (mkConst ``irEvalCase1) wArgmin [10#64, 5#64, 5#64, 5#64] 0#64 0#64 0#64 0#64,
    checkParityMeta "argmin_min4" true 0 (mkConst ``irEvalCase2) wArgmin [9#64, 3#64, 7#64, 3#64, 1#64, 5#64] 0#64 0#64 0#64 0#64,
    checkParityMeta "ledger_ok" false 8 (mkConst ``irEvalCase3) wLedger ledgerSt 0#64 0#64 3#64 250#64,
    checkParityMeta "ledger_rej_funds" false 8 (mkConst ``irEvalCase4) wLedger ledgerSt 0#64 1#64 0#64 501#64,
    checkParityMeta "seats_bitset_res0" false 1 (mkConst ``irEvalCase5) wBitset [0#64] 0#64 0#64 0#64 0#64,
    checkParityMeta "seats_sorted_res0" false 65 (mkConst ``irEvalCase6) wSorted sortedInit 0#64 0#64 0#64 0#64
  ].mapM id
  let progs := [jArgmin, jLedger, jBitset, jSorted]
  let canonProgs := [jcArgmin, jcLedger, jcBitset, jcSorted]
  IO.println ("{\"programs\":[" ++ String.intercalate "," progs ++ "],\"canonical_programs\":[" ++ String.intercalate "," canonProgs ++ "],\"lean_parity\":[" ++ String.intercalate "," checks ++ "]}")
'''


def ensure_oleans(repo_root: Path, olean_dir: Path) -> None:
    """Compile WrelaIR, WrelaIRSpecLib, WrelaIRToRv64 into `olean_dir` if missing."""
    olean_dir.mkdir(parents=True, exist_ok=True)
    ir_dir = repo_root / "cas_seed" / "ir"
    for mod in ("WrelaIR", "WrelaIRSpecLib", "WrelaIRToRv64"):
        out_olean = olean_dir / f"{mod}.olean"
        if out_olean.exists():
            continue
        cmd = [
            "lake", "env", "bash", "-c",
            f'LEAN_PATH="{olean_dir}:$LEAN_PATH" lean -o "{out_olean}" "{ir_dir / (mod + ".lean")}"',
        ]
        proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise RuntimeError(
                f"Failed to compile {mod}.lean:\n{proc.stdout}\n{proc.stderr}"
            )


def extract_from_lean(repo_root: Path, olean_dir: Path, tmpdir: Path) -> Dict[str, Any]:
    """Run the transient Lean MetaM extractor to fetch exact compiled RV64IM words & Lean parity data."""
    ensure_oleans(repo_root, olean_dir)
    driver_path = tmpdir / "extract_ir_rv64.lean"
    driver_path.write_text(EXTRACT_LEAN_DRIVER, encoding="utf-8")
    cmd = [
        "lake", "env", "bash", "-c",
        f'LEAN_PATH="{olean_dir}:$LEAN_PATH" lean "{driver_path}"',
    ]
    proc = subprocess.run(cmd, cwd=repo_root, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean extractor failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    for line in reversed(proc.stdout.strip().splitlines()):
        line = line.strip()
        if line.startswith("{"):
            return json.loads(line)
    raise RuntimeError(f"Lean extractor produced no JSON:\n{proc.stdout}")


# ---------------------------------------------------------------------------
# Comprehensive live QEMU test suites for ALL FOUR compiled RV64IM binaries
# ---------------------------------------------------------------------------

def verify_search_argmin_qemu(prog: CompiledProgram, tmpdir: Path) -> int:
    cases: List[Tuple[str, List[int], int]] = [
        ("single", [42], 0),
        ("unique_min", [9, 3, 7, 3, 1, 5], 4),
        ("tie_smallest", [10, 5, 5, 5], 1),
        ("descending", [100, 90, 80, 70, 60], 4),
        ("u64_max_tie", [MASK64, MASK64 - 1, MASK64 - 1, MASK64], 1),
        ("all_zeros", [0, 0, 0, 0, 0, 0, 0, 0], 0),
        ("min_at_end", [50, 40, 30, 20, 10, 0], 5),
    ]
    for label, arr, expected in cases:
        res = run_rv64im_qemu(prog, arr, (0, 0, 0, 0), tmpdir)
        if res.x10 != expected:
            raise AssertionError(
                f"search_argmin QEMU mismatch on {label}: got x10={res.x10}, expected {expected}"
            )
    return len(cases)


def verify_funded_ledger_qemu(prog: CompiledProgram, tmpdir: Path) -> int:
    base_state = [1000, 500, 200, 100, 0, 0, 0, 0]
    cases = 0

    # 1. Valid transfer 0 -> 3 amount 250
    r = run_rv64im_qemu(prog, base_state, (0, 0, 3, 250), tmpdir)
    assert (r.x10, r.x11, r.x12) == (1, 250, 1), f"ledger valid header: {r}"
    assert r.out_words == [750, 500, 200, 350, 0, 0, 0, 0], f"ledger valid state: {r.out_words}"
    assert sum(r.out_words) == sum(base_state), "ledger conservation violated!"
    assert r.effects == [(1, 0, 3, 250)], f"ledger valid effects: {r.effects}"
    cases += 1

    # 2. Exact drain valid transfer 1 -> 4 amount 500
    r = run_rv64im_qemu(prog, base_state, (0, 1, 4, 500), tmpdir)
    assert (r.x10, r.x11, r.x12) == (1, 500, 1)
    assert r.out_words == [1000, 0, 200, 100, 500, 0, 0, 0]
    assert sum(r.out_words) == sum(base_state)
    assert r.effects == [(1, 1, 4, 500)]
    cases += 1

    # 3. Reject: self-transfer
    r = run_rv64im_qemu(prog, base_state, (0, 2, 2, 10), tmpdir)
    assert (r.x10, r.x11, r.x12) == (0, 1, 0)
    assert r.out_words == base_state and r.effects == []
    cases += 1

    # 4. Reject: out-of-bounds src / dst
    for (src, dst) in [(8, 1), (1, 9), (99, 100)]:
        r = run_rv64im_qemu(prog, base_state, (0, src, dst, 10), tmpdir)
        assert (r.x10, r.x11, r.x12) == (0, 1, 0)
        assert r.out_words == base_state and r.effects == []
        cases += 1

    # 5. Reject: insufficient funds
    r = run_rv64im_qemu(prog, base_state, (0, 1, 0, 501), tmpdir)
    assert (r.x10, r.x11, r.x12) == (0, 1, 0)
    assert r.out_words == base_state and r.effects == []
    cases += 1

    # 6. Reject: u64 overflow on destination balance
    ov_state = [100, MASK64 - 10, 0, 0, 0, 0, 0, 0]
    r = run_rv64im_qemu(prog, ov_state, (0, 0, 1, 20), tmpdir)
    assert (r.x10, r.x11, r.x12) == (0, 1, 0), f"ledger overflow must reject: {r}"
    assert r.out_words == ov_state and r.effects == []
    cases += 1

    # 7. Reject: nonzero cmd
    r = run_rv64im_qemu(prog, base_state, (1, 0, 1, 10), tmpdir)
    assert (r.x10, r.x11, r.x12) == (0, 1, 0)
    assert r.out_words == base_state and r.effects == []
    cases += 1

    return cases


def verify_seats_dual_repr_parity_qemu(
    bitset_prog: CompiledProgram,
    sorted_prog: CompiledProgram,
    tmpdir: Path,
) -> int:
    """Execute 81 reserve/release commands on BOTH RV64IM binaries and assert step-for-step parity."""
    st_bitset: List[int] = [0]
    st_sorted: List[int] = [0] * 65
    ref_set: set[int] = set()

    # Build a rich 81-step sequence covering: fill 0..63, Full reject x2, interior/boundary
    # releases (including idempotent duplicate release), re-reserves in min(free) order, and Full again.
    ops: List[Tuple[str, int]] = [("reserve", 0)] * 66
    ops += [
        ("release", 31),
        ("release", 0),
        ("release", 63),
        ("release", 7),
        ("release", 31),  # idempotent release of already-free seat
        ("reserve", 0),   # must pick 0
        ("reserve", 0),   # must pick 7
        ("reserve", 0),   # must pick 31
        ("reserve", 0),   # must pick 63
        ("reserve", 0),   # Full!
        ("release", 15),
        ("release", 2),
        ("reserve", 0),   # must pick 2
        ("reserve", 0),   # must pick 15
        ("reserve", 0),   # Full!
    ]

    for step_idx, (op, arg) in enumerate(ops):
        args = (0, 0, 0, 0) if op == "reserve" else (1, arg, 0, 0)

        rb = run_rv64im_qemu(bitset_prog, st_bitset, args, tmpdir)
        rs = run_rv64im_qemu(sorted_prog, st_sorted, args, tmpdir)

        # Reference abstract `SeatSet` semantics
        if op == "reserve":
            free = [s for s in range(64) if s not in ref_set]
            if free:
                pick = free[0]
                ref_set.add(pick)
                exp_obs = (1, pick, 0, [])
            else:
                exp_obs = (0, 1, 0, [])
        else:
            ref_set.discard(arg)
            exp_obs = (1, 0, 0, [])

        obs_b = (rb.x10, rb.x11, rb.x12, rb.effects)
        obs_s = (rs.x10, rs.x11, rs.x12, rs.effects)

        if obs_b != obs_s:
            raise AssertionError(
                f"Dual-representation parity FAILED at step {step_idx} ({op} {arg}): "
                f"bitset={obs_b} != sorted_set={obs_s}"
            )
        if obs_b != exp_obs:
            raise AssertionError(
                f"Seats abstract spec mismatch at step {step_idx} ({op} {arg}): "
                f"got={obs_b} != expected={exp_obs}"
            )

        # Verify sorted-set structural invariant (len, strictly increasing, zero tail)
        slen = rs.out_words[0]
        assert 0 <= slen <= 64, f"invalid sorted len {slen}"
        elems = rs.out_words[1 : 1 + slen]
        assert elems == sorted(ref_set), f"sorted elems mismatch: {elems} != {sorted(ref_set)}"
        assert all(w == 0 for w in rs.out_words[1 + slen :]), "non-zero tail in sorted_set"
        # Verify bitset invariant
        mask = rb.out_words[0]
        assert {i for i in range(64) if (mask >> i) & 1} == ref_set, "bitset mask mismatch"

        st_bitset = rb.out_words
        st_sorted = rs.out_words

    return len(ops)


def verify_three_way_lean_qemu_parity(
    progs: Dict[str, CompiledProgram],
    lean_parity: List[Dict[str, Any]],
    tmpdir: Path,
) -> int:
    """Confirm Lean IR == Lean RV64 == live qemu-riscv64 on all extracted parity cases."""
    ledger_st = [1000, 500, 200, 100, 0, 0, 0, 0]
    case_inputs: Dict[str, Tuple[str, List[int], Tuple[int, int, int, int]]] = {
        "argmin_tie": ("search_argmin", [10, 5, 5, 5], (0, 0, 0, 0)),
        "argmin_min4": ("search_argmin", [9, 3, 7, 3, 1, 5], (0, 0, 0, 0)),
        "ledger_ok": ("funded_ledger", ledger_st, (0, 0, 3, 250)),
        "ledger_rej_funds": ("funded_ledger", ledger_st, (0, 1, 0, 501)),
        "seats_bitset_res0": ("seats_bitset", [0], (0, 0, 0, 0)),
        "seats_sorted_res0": ("seats_sorted_set", [0] * 65, (0, 0, 0, 0)),
    }
    for entry in lean_parity:
        label = entry["label"]
        ir_res = entry["ir"]
        rv_res = entry["rv64"]
        assert ir_res is not None and rv_res is not None, f"Lean parity failed for {label}: {entry}"
        prog_name, in_words, args = case_inputs[label]
        prog = progs[prog_name]
        q_res = run_rv64im_qemu(prog, in_words, args, tmpdir)

        if prog.mode == "pure":
            assert ir_res["reply"] == rv_res["x10"] == q_res.x10, (
                f"3-way pure mismatch on {label}: ir={ir_res}, lean_rv={rv_res}, qemu={q_res}"
            )
        else:
            assert (ir_res["status"], ir_res["reply"], len(ir_res["effects"])) == (
                rv_res["x10"], rv_res["x11"], rv_res["x12"]
            ) == (q_res.x10, q_res.x11, q_res.x12), (
                f"3-way machine regs mismatch on {label}: ir={ir_res}, lean_rv={rv_res}, qemu={q_res}"
            )
            assert ir_res["out_words"] == rv_res["out_words"] == q_res.out_words, (
                f"3-way out_words mismatch on {label}"
            )
            q_effs = [list(e) for e in q_res.effects]
            assert ir_res["effects"] == rv_res["effects"] == q_effs, (
                f"3-way effects mismatch on {label}"
            )
    return len(lean_parity)


def words_from_bin_bytes(data: bytes) -> List[int]:
    """Unpack little-endian 32-bit RV64IM instruction words from raw binary bytes."""
    if len(data) % 4 != 0:
        raise ValueError(f"RV64IM binary length must be a multiple of 4, got {len(data)}")
    return [struct.unpack_from("<I", data, i)[0] for i in range(0, len(data), 4)]


def verify_canonical_search_argmin_qemu(words: Sequence[int], tmpdir: Path) -> int:
    """Execute a canonical-ABI `search_argmin` RV64IM binary (e.g. from `.cas/objects/`)."""
    prog = CompiledProgram(
        name="canon_search_argmin",
        mode="pure",
        out_words=0,
        max_effects=0,
        words=list(words),
        cost_bound={},
        abi="canonical",
    )
    cases: List[Tuple[str, List[int], int]] = [
        ("single", [42], 0),
        ("unique_min", [9, 3, 7, 3, 1, 5], 4),
        ("tie_smallest", [10, 5, 5, 5], 1),
        ("descending", [100, 90, 80, 70, 60], 4),
        ("u64_max_tie", [MASK64, MASK64 - 1, MASK64 - 1, MASK64], 1),
        ("all_zeros", [0, 0, 0, 0, 0, 0, 0, 0], 0),
        ("min_at_end", [50, 40, 30, 20, 10, 0], 5),
    ]
    for label, arr, expected in cases:
        res = run_rv64im_qemu(prog, arr, (0, 0, 0, 0), tmpdir)
        if res.x11 != 0 or res.x10 != expected:
            raise AssertionError(
                f"canonical search_argmin QEMU mismatch on {label}: "
                f"got (x10={res.x10}, x11={res.x11}), expected ({expected}, 0)"
            )
    return len(cases)


def verify_canonical_funded_ledger_qemu(words: Sequence[int], tmpdir: Path) -> int:
    """Execute a canonical-ABI `funded_ledger` RV64IM binary (0=ok, 1=reject, tag=0)."""
    prog = CompiledProgram(
        name="canon_funded_ledger",
        mode="machine",
        out_words=8,
        max_effects=1,
        words=list(words),
        cost_bound={},
        abi="canonical",
    )
    base_state = [1000, 500, 250, 100, 50, 50, 25, 25]
    cases = 0

    # 1. Valid transfer 0 -> 3 amount 250 (canonical ABI: x10=0 ok, x11=amt, x12=1, tag=0)
    r = run_rv64im_qemu(prog, base_state, (0, 0, 3, 250), tmpdir)
    assert (r.x10, r.x11, r.x12) == (0, 250, 1), f"canon ledger valid header: {r}"
    assert r.out_words == [750, 500, 250, 350, 50, 50, 25, 25], f"canon ledger valid state: {r.out_words}"
    assert sum(r.out_words) == 2000, "canon ledger conservation violated"
    assert r.effects == [(0, 0, 3, 250)], f"canon ledger valid effects: {r.effects}"
    cases += 1

    # 2. Exact drain 1 -> 4 amount 500
    r = run_rv64im_qemu(prog, base_state, (0, 1, 4, 500), tmpdir)
    assert (r.x10, r.x11, r.x12) == (0, 500, 1)
    assert r.out_words == [1000, 0, 250, 100, 550, 50, 25, 25]
    assert sum(r.out_words) == 2000
    assert r.effects == [(0, 1, 4, 500)]
    cases += 1

    # 3. Reject: self-transfer (canonical ABI: x10=1 reject, x11=1, x12=0)
    r = run_rv64im_qemu(prog, base_state, (0, 2, 2, 10), tmpdir)
    assert (r.x10, r.x11, r.x12) == (1, 1, 0)
    assert r.out_words == base_state and r.effects == []
    cases += 1

    # 4. Reject: out-of-bounds src/dst
    for (src, dst) in [(8, 1), (1, 9)]:
        r = run_rv64im_qemu(prog, base_state, (0, src, dst, 10), tmpdir)
        assert (r.x10, r.x11, r.x12) == (1, 1, 0)
        assert r.out_words == base_state and r.effects == []
        cases += 1

    # 5. Reject: insufficient funds
    r = run_rv64im_qemu(prog, base_state, (0, 1, 0, 501), tmpdir)
    assert (r.x10, r.x11, r.x12) == (1, 1, 0)
    assert r.out_words == base_state and r.effects == []
    cases += 1

    return cases


def verify_canonical_seats_dual_repr_parity_qemu(
    bitset_words: Sequence[int],
    sorted_words: Sequence[int],
    tmpdir: Path,
) -> int:
    """Execute 81 reserve/release steps on BOTH canonical-ABI `seats` binaries (1-word `[mask]`
    state, 0=ok/1=reject) and assert bit-for-bit identical observable & state trajectories."""
    bitset_prog = CompiledProgram(
        name="canon_seats_bitset",
        mode="machine",
        out_words=1,
        max_effects=0,
        words=list(bitset_words),
        cost_bound={},
        abi="canonical",
    )
    sorted_prog = CompiledProgram(
        name="canon_seats_sorted_set",
        mode="machine",
        out_words=1,
        max_effects=0,
        words=list(sorted_words),
        cost_bound={},
        abi="canonical",
    )
    st_bitset: List[int] = [0]
    st_sorted: List[int] = [0]
    ref_set: set[int] = set()

    ops: List[Tuple[str, int]] = [("reserve", 0)] * 66
    ops += [
        ("release", 31),
        ("release", 0),
        ("release", 63),
        ("release", 7),
        ("release", 31),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
        ("release", 15),
        ("release", 2),
        ("reserve", 0),
        ("reserve", 0),
        ("reserve", 0),
    ]

    for step_idx, (op, arg) in enumerate(ops):
        args = (0, 0, 0, 0) if op == "reserve" else (1, arg, 0, 0)
        rb = run_rv64im_qemu(bitset_prog, st_bitset, args, tmpdir)
        rs = run_rv64im_qemu(sorted_prog, st_sorted, args, tmpdir)

        if op == "reserve":
            free = [s for s in range(64) if s not in ref_set]
            if free:
                pick = free[0]
                ref_set.add(pick)
                exp_obs = (0, pick, 0, [])
            else:
                exp_obs = (1, 1, 0, [])
        else:
            ref_set.discard(arg)
            exp_obs = (0, 0, 0, [])

        obs_b = (rb.x10, rb.x11, rb.x12, rb.effects)
        obs_s = (rs.x10, rs.x11, rs.x12, rs.effects)

        if obs_b != obs_s or rb.out_words != rs.out_words:
            raise AssertionError(
                f"Canonical seats dual-repr parity FAILED at step {step_idx} ({op} {arg}): "
                f"bitset=({obs_b}, {rb.out_words}) != sorted_set=({obs_s}, {rs.out_words})"
            )
        if obs_b != exp_obs:
            raise AssertionError(
                f"Canonical seats abstract spec mismatch at step {step_idx} ({op} {arg}): "
                f"got={obs_b} != expected={exp_obs}"
            )
        mask = rb.out_words[0]
        assert {i for i in range(64) if (mask >> i) & 1} == ref_set
        st_bitset = rb.out_words
        st_sorted = rs.out_words

    return len(ops)


def run_compiler_and_verify(
    repo_root: Path,
    olean_dir: Optional[Path] = None,
    out_dir: Optional[Path] = None,
) -> Dict[str, Any]:
    if shutil.which("qemu-riscv64") is None:
        raise RuntimeError("qemu-riscv64 not found on PATH (live RV64IM execution required; zero mocks!)")

    with tempfile.TemporaryDirectory(prefix="wrela_ir_rv64_") as td:
        tmp_path = Path(td)
        effective_olean = olean_dir if olean_dir is not None else (tmp_path / "oleans")
        extracted = extract_from_lean(repo_root, effective_olean, tmp_path)

        progs: Dict[str, CompiledProgram] = {}
        prog_reports: Dict[str, Any] = {}
        for p in extracted["programs"]:
            cp = CompiledProgram(
                name=p["name"],
                mode=p["mode"],
                out_words=p["out_words"],
                max_effects=p["max_effects"],
                words=p["words"],
                cost_bound=p["cost_bound"],
                cost_csv=p.get("cost_csv", ""),
                abi="internal",
            )
            wc = len(cp.words)
            if wc > HEADROOM_LIMIT:
                raise AssertionError(
                    f"Pre-proof headroom gate FAILED for {cp.name}: "
                    f"{wc} words > {HEADROOM_LIMIT} (50% of {MAX_CODE_WORDS})"
                )
            progs[cp.name] = cp
            prog_reports[cp.name] = {
                "mode": cp.mode,
                "out_words": cp.out_words,
                "max_effects": cp.max_effects,
                "word_count": wc,
                "max_code_words": MAX_CODE_WORDS,
                "headroom_limit": HEADROOM_LIMIT,
                "headroom_pct_of_1020": round(100.0 * wc / MAX_CODE_WORDS, 2),
                "headroom_ok": wc <= HEADROOM_LIMIT,
                "cost_bound": cp.cost_bound,
            }
            if out_dir is not None:
                out_dir.mkdir(parents=True, exist_ok=True)
                bin_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in cp.words)
                (out_dir / f"{cp.name}.rv64.bin").write_bytes(bin_bytes)

        canon_reports: Dict[str, Any] = {}
        canon_words: Dict[str, List[int]] = {}
        for p in extracted["canonical_programs"]:
            wc = len(p["words"])
            if wc > HEADROOM_LIMIT:
                raise AssertionError(
                    f"Canonical pre-proof headroom gate FAILED for {p['name']}: "
                    f"{wc} words > {HEADROOM_LIMIT} (50% of {MAX_CODE_WORDS})"
                )
            canon_words[p["name"]] = p["words"]
            canon_reports[p["name"]] = {
                "mode": p["mode"],
                "out_words": p["out_words"],
                "max_effects": p["max_effects"],
                "word_count": wc,
                "max_code_words": MAX_CODE_WORDS,
                "headroom_limit": HEADROOM_LIMIT,
                "headroom_pct_of_1020": round(100.0 * wc / MAX_CODE_WORDS, 2),
                "headroom_ok": wc <= HEADROOM_LIMIT,
                "cost_bound": p["cost_bound"],
                "cost_csv": p["cost_csv"],
                "words": p["words"],
            }

        n_argmin = verify_search_argmin_qemu(progs["search_argmin"], tmp_path)
        n_ledger = verify_funded_ledger_qemu(progs["funded_ledger"], tmp_path)
        n_seats = verify_seats_dual_repr_parity_qemu(
            progs["seats_bitset"], progs["seats_sorted_set"], tmp_path
        )
        n_parity = verify_three_way_lean_qemu_parity(progs, extracted["lean_parity"], tmp_path)
        n_canon_argmin = verify_canonical_search_argmin_qemu(canon_words["search_argmin"], tmp_path)
        n_canon_ledger = verify_canonical_funded_ledger_qemu(canon_words["funded_ledger"], tmp_path)
        n_canon_seats = verify_canonical_seats_dual_repr_parity_qemu(
            canon_words["seats_bitset"], canon_words["seats_sorted_set"], tmp_path
        )

        return {
            "programs": prog_reports,
            "canonical_programs": canon_reports,
            "qemu_checks": {
                "search_argmin_cases": n_argmin,
                "funded_ledger_cases": n_ledger,
                "seats_dual_repr_parity_steps": n_seats,
                "three_way_lean_ir_rv64_qemu_cases": n_parity,
                "canonical_search_argmin_cases": n_canon_argmin,
                "canonical_funded_ledger_cases": n_canon_ledger,
                "canonical_seats_dual_repr_parity_steps": n_canon_seats,
            },
        }


def main() -> int:
    parser = argparse.ArgumentParser(description="WrelaIR -> RV64IM compiler driver & sandboxed QEMU verifier")
    parser.add_argument("--olean-dir", type=Path, default=None, help="Optional prebuilt .olean directory")
    parser.add_argument("--out-dir", type=Path, default=None, help="Optional directory to write .rv64.bin files")
    parser.add_argument("--json", action="store_true", help="Emit JSON summary")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parents[2]
    report = run_compiler_and_verify(repo_root, olean_dir=args.olean_dir, out_dir=args.out_dir)
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("=== WrelaIR -> RV64IM Compiler & Live Sandboxed QEMU Verification ===")
        for name, info in report["programs"].items():
            print(
                f"  {name:18s}: {info['word_count']:3d} / {info['max_code_words']} words "
                f"({info['headroom_pct_of_1020']:5.2f}%, limit <= {info['headroom_limit']}) "
                f"cost_bound={info['cost_bound']}"
            )
        qc = report["qemu_checks"]
        print(
            f"  QEMU live checks  : search_argmin={qc['search_argmin_cases']} PASS, "
            f"funded_ledger={qc['funded_ledger_cases']} PASS, "
            f"seats_bitset==seats_sorted_set={qc['seats_dual_repr_parity_steps']} steps PASS, "
            f"3-way Lean/RV64/QEMU={qc['three_way_lean_ir_rv64_qemu_cases']} PASS"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
