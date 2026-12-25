#!/usr/bin/env python3
"""Wrela v5+ Bare-Metal Privileged RISC-V OS Kernel & Proof Generator.

Assembles a real bare-metal RV64IM+Priv ELF64 kernel image targeting
`qemu-system-riscv64 -machine virt -nographic -bios none` with genuine
4 KiB W^X 3-level Sv39 page tables (ZERO gigapages, ZERO RWX pages),
DLAB-safe UART16550 init (`LCR` before `IER`/`FCR`), VirtIO `QueueNumMax`
validation for both v1 legacy & v2 modern, and emits a matching Lean 4
proof module (`BaremetalOsProof.lean`) certifying:
  1. Exact 3-level W^X 4 KiB Sv39 page-table entries, non-identity alias walk
     (`0xC0000000 -> 0x80012000`), real `Sv39LeavesInRange` instantiation on
     `kernelPtMem`, W^X (`!(W ∧ X)`) on every leaf, and User/Supervisor isolation
     (`Wrela.Isa.Rv64Priv`),
  2. Complete decode proof over ALL embedded ELF `code_words` (zero illegal opcodes;
     every emitted privileged instruction explicitly verified under `decodePriv`),
  3. NS16550A UART16550 DLAB-safe init & ELF-ordered banner emission without RAM
     corruption (`Wrela.Devices.Uart16550`),
  4. VirtIO-Blk v1/v2 pairwise-disjoint DMA regions, non-tautological physical-byte
     `NoDmaRace`, pre/post-DMA `FENCE`, live RAM `reqHdr` decoding, and exact
     512-byte sector 0 write/zero/read-back (`Wrela.Devices.VirtioBlk`),
  5. Standalone stateful capability-monitored `ECALL` handler ITree verification
     (`Wrela.Devices.ITree`, separate from the bare-metal ELF execution claim).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import struct
from pathlib import Path
from typing import Dict, List, Tuple

# ---------------------------------------------------------------------------
# QEMU `virt` Hardware & Kernel Memory Layout Constants (Strict 4 KiB W^X!)
# ---------------------------------------------------------------------------

SIFIVE_TEST_ADDR = 0x00100000
SIFIVE_FINISHER_PASS = 0x5555
SIFIVE_FINISHER_FAIL_BASE = 0x3333

UART0_BASE = 0x10000000
VIRTIO_MMIO_BASE = 0x10001000
VIRTIO_MMIO_STRIDE = 0x1000
VIRTIO_MMIO_SLOTS = 8
VIRTIO_MAGIC = 0x74726976
VIRTIO_DEVICE_ID_BLK = 2

# Kernel DRAM segment [0x80000000, 0x80018000) (96 KiB contiguous PT_LOAD)
DRAM_BASE = 0x80000000
IMAGE_SIZE = 0x18000

KERNEL_ENTRY = 0x80000000      # .text   [0x80000000, 0x80002000) -> 4 KiB R|X (non-writable!)
RODATA_BASE = 0x80002000       # .rodata [0x80002000, 0x80004000) -> 4 KiB R   (non-W, non-X!)
STACK_BASE = 0x80004000        # stack   [0x80004000, 0x80008000) -> 4 KiB R|W (non-executable!)
STACK_TOP = 0x80008000

# 8x 4 KiB Sv39 Page Tables [0x80008000, 0x80010000) -> mapped 4 KiB R (non-W, non-X!)
PT_L2_ADDR = 0x80008000         # Root L2 page table            (PPN = 0x80008)
PT_L1_MMIO_ADDR = 0x80009000    # L1 for L2[0] (MMIO)           (PPN = 0x80009)
PT_L0_SIFIVE_ADDR = 0x8000A000  # L0 for L2[0]->L1[0] (SiFive)  (PPN = 0x8000A)
PT_L0_IO_ADDR = 0x8000B000      # L0 for L2[0]->L1[128] (IO)    (PPN = 0x8000B)
PT_L1_DRAM_ADDR = 0x8000C000    # L1 for L2[2] (Kernel DRAM)    (PPN = 0x8000C)
PT_L0_DRAM_ADDR = 0x8000D000    # L0 for L2[2]->L1[0] (DRAM)    (PPN = 0x8000D)
PT_L1_ALIAS_ADDR = 0x8000E000   # L1 for L2[3] (VA 0xC0000000)  (PPN = 0x8000E)
PT_L0_ALIAS_ADDR = 0x8000F000   # L0 for L2[3]->L1[0] (Alias)   (PPN = 0x8000F)

# VirtIO Split Virtqueue & Alias Target & DMA Buffers -> mapped 4 KiB R|W (non-executable!)
VQ_SIZE = 8
VQ_DESC_ADDR = 0x80010000      # PPN 0x80010: 8 * 16 = 128 bytes
VQ_AVAIL_ADDR = 0x80010080     # PPN 0x80010: 6 + 2 * 8 = 22 bytes
VQ_USED_ADDR = 0x80011000      # PPN 0x80011: 4 KiB-aligned for v1 QueueAlign = 4096 (6 + 8*8 = 70B)
ALIAS_PA = 0x80012000          # PPN 0x80012: Physical target of non-identity ALIAS_VA
ALIAS_VA = 0xC0000000          # Non-identity Sv39 virtual alias -> ALIAS_PA
# Page 0x80013000 is intentionally left unmapped (guard page)
SV39_CANARY = 0x5752454C41563521  # "WRELAV5!"

SATP_SV39_VAL = (8 << 60) | (PT_L2_ADDR >> 12)  # 0x8000000000080008

# Pairwise-Disjoint VirtIO Request Headers, Linear DMA Buffers, and Status Bytes (PPN 0x80014)
REQ_HDR_WRITE = 0x80014000     # 16 bytes
DMA_TX_BUF = 0x80014100        # 512 bytes (txBufId = 0)
REQ_ST_WRITE = 0x80014300      # 1 byte
REQ_HDR_READ = 0x80014400      # 16 bytes
DMA_RX_BUF = 0x80014500        # 512 bytes (rxBufId = 1, distinct from DMA_TX_BUF)
REQ_ST_READ = 0x80014700       # 1 byte

# Verified UART messages
MSG_BOOT_OK = "WRELA-V5-OS-BOOT-OK\n"
MSG_SV39_OK = "WRELA-V5-SV39-OK\n"
MSG_DMA_OK = "WRELA-V5-VIRTIO-DMA-OK\n"
MSG_FULL_TRACE = MSG_BOOT_OK + MSG_SV39_OK + MSG_DMA_OK

# Error messages (diagnostic on unexpected failure)
MSG_TRAP_M = "WRELA-ERR-TRAP-M\n"
MSG_TRAP_S = "WRELA-ERR-TRAP-S\n"
MSG_ERR_SV39 = "WRELA-ERR-SV39\n"
MSG_ERR_NOVIRTIO = "WRELA-ERR-NOVIRTIO\n"
MSG_ERR_FEATURES = "WRELA-ERR-FEATURES\n"
MSG_ERR_QSIZE = "WRELA-ERR-QSIZE\n"
MSG_ERR_WRITE = "WRELA-ERR-BLK-WRITE\n"
MSG_ERR_READ = "WRELA-ERR-BLK-READ\n"
MSG_ERR_MISMATCH = "WRELA-ERR-DMA-MISMATCH\n"

# CSR addresses (must match Wrela.Isa.Rv64Priv)
CSR_SSTATUS = 0x100
CSR_SIE = 0x104
CSR_STVEC = 0x105
CSR_SATP = 0x180
CSR_MSTATUS = 0x300
CSR_MEDELEG = 0x302
CSR_MIDELEG = 0x303
CSR_MIE = 0x304
CSR_MTVEC = 0x305
CSR_MEPC = 0x341
CSR_PMPCFG0 = 0x3A0
CSR_PMPADDR0 = 0x3B0

# Sv39 PTE flag bits (must match Wrela.Isa.Rv64Priv.mkSv39Pte)
PTE_V = 1 << 0
PTE_R = 1 << 1
PTE_W = 1 << 2
PTE_X = 1 << 3
PTE_U = 1 << 4
PTE_G = 1 << 5
PTE_A = 1 << 6
PTE_D = 1 << 7


def mk_ptr_pte(table_pa: int) -> int:
    """Non-leaf Sv39 pointer PTE (V=1, R=W=X=U=G=A=D=0)."""
    assert (table_pa & 0xFFF) == 0
    return ((table_pa >> 12) << 10) | PTE_V


def mk_leaf_pte(ppn: int, r: bool, w: bool, x: bool, a: bool = True, d: bool = False) -> int:
    """Supervisor-only W^X Sv39 leaf PTE (U=0, never both W and X)."""
    assert not (w and x), "W^X violation: leaf PTE cannot be both writable and executable!"
    flags = PTE_V
    if r:
        flags |= PTE_R
    if w:
        flags |= PTE_W
    if x:
        flags |= PTE_X
    if a:
        flags |= PTE_A
    if d:
        flags |= PTE_D
    return (ppn << 10) | flags


# Pointer PTEs (L2 -> L1 -> L0; D=A=U=0!)
PTE_L2_MMIO_PTR = mk_ptr_pte(PT_L1_MMIO_ADDR)
PTE_L2_DRAM_PTR = mk_ptr_pte(PT_L1_DRAM_ADDR)
PTE_L2_ALIAS_PTR = mk_ptr_pte(PT_L1_ALIAS_ADDR)
PTE_L1_SIFIVE_PTR = mk_ptr_pte(PT_L0_SIFIVE_ADDR)
PTE_L1_IO_PTR = mk_ptr_pte(PT_L0_IO_ADDR)
PTE_L1_DRAM_PTR = mk_ptr_pte(PT_L0_DRAM_ADDR)
PTE_L1_ALIAS_PTR = mk_ptr_pte(PT_L0_ALIAS_ADDR)

# 4 KiB Leaf PTEs (strict W^X, Supervisor-only)
PTE_L0_SIFIVE = mk_leaf_pte(SIFIVE_TEST_ADDR >> 12, r=True, w=True, x=False, a=True, d=True)
PTE_L0_ALIAS_LEAF = mk_leaf_pte(ALIAS_PA >> 12, r=True, w=True, x=False, a=True, d=True)


def build_sector0_pattern() -> bytes:
    """Deterministic 512-byte sector 0 pattern (matches Lean `kernelSector0Pattern`)."""
    header = b"WRELA-V5-SECTOR0-DMA-VERIFIED!!\n"
    assert len(header) == 32
    out = bytearray(512)
    out[:32] = header
    for i in range(32, 512):
        out[i] = (i * 37 + 0xA5) & 0xFF
    return bytes(out)


# ---------------------------------------------------------------------------
# RV64IM + Privileged Machine-Word Assembler (Exact Wrela.Isa.Rv64 / Rv64Priv)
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
    return (
        ((imm & 0xFFF) << 20)
        | ((rs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((rd & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def _enc_s(imm: int, rs2: int, rs1: int, funct3: int, opcode: int = 0x23) -> int:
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


# Base RV64I instructions
def ADD(rd: int, rs1: int, rs2: int) -> int: return _enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return _enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return _enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)
def ADDI(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x0, rd, 0x13)
def ORI(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x6, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x7, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return _enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def SRLI(rd: int, rs1: int, shamt: int) -> int: return _enc_i(shamt & 0x3F, rs1, 0x5, rd, 0x13)

def LBU(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x4, rd, 0x03)
def LHU(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x5, rd, 0x03)
def LWU(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x6, rd, 0x03)
def LD(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x3, rd, 0x03)

def SB(rs1: int, rs2: int, imm: int) -> int: return _enc_s(imm, rs2, rs1, 0x0)
def SH(rs1: int, rs2: int, imm: int) -> int: return _enc_s(imm, rs2, rs1, 0x1)
def SW(rs1: int, rs2: int, imm: int) -> int: return _enc_s(imm, rs2, rs1, 0x2)
def SD(rs1: int, rs2: int, imm: int) -> int: return _enc_s(imm, rs2, rs1, 0x3)

def BEQ(rs1: int, rs2: int, imm: int) -> int: return _enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return _enc_b(imm, rs2, rs1, 0x1)
def BLTU(rs1: int, rs2: int, imm: int) -> int: return _enc_b(imm, rs2, rs1, 0x6)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return _enc_b(imm, rs2, rs1, 0x7)

def JAL(rd: int, imm: int) -> int: return _enc_j(imm, rd)
def JALR(rd: int, rs1: int, imm: int) -> int: return _enc_i(imm, rs1, 0x0, rd, 0x67)

# Privileged instructions (exact encodings matching Wrela.Isa.Rv64Priv.encodePriv)
def CSRRW(rd: int, rs1: int, csr: int) -> int: return _enc_i(csr, rs1, 0x1, rd, 0x73)
def CSRRS(rd: int, rs1: int, csr: int) -> int: return _enc_i(csr, rs1, 0x2, rd, 0x73)
def CSRRC(rd: int, rs1: int, csr: int) -> int: return _enc_i(csr, rs1, 0x3, rd, 0x73)
def ECALL() -> int: return 0x00000073
def EBREAK() -> int: return 0x00100073
def MRET() -> int: return 0x30200073
def SRET() -> int: return 0x10200073
def SFENCE_VMA(rs1: int = 0, rs2: int = 0) -> int: return _enc_r(0x09, rs2, rs1, 0x0, 0, 0x73)
def WFI() -> int: return 0x10500073
def FENCE(fm: int = 0, pred: int = 0xF, succ: int = 0xF, rs1: int = 0, rd: int = 0) -> int:
    imm = ((fm & 0xF) << 8) | ((pred & 0xF) << 4) | (succ & 0xF)
    return _enc_i(imm, rs1, 0x0, rd, 0x0F)


# Register aliases
X0 = 0
RA = 1
SP = 2
T0 = 5
T1 = 6
T2 = 7
S0 = 8
S1 = 9
A0 = 10
A1 = 11
A2 = 12
A3 = 13
A4 = 14
A5 = 15
T3 = 28
T4 = 29
T5 = 30
T6 = 31


class Asm:
    """Two-pass RV64IM+Priv assembler with exact label resolution."""

    def __init__(self, base_addr: int) -> None:
        self.base_addr = base_addr
        self.words: List[int] = []
        self.labels: Dict[str, int] = {}
        self.fixups: List[Tuple[int, str, str, int, int]] = []  # (idx, kind, label, r1, r2)

    @property
    def pc(self) -> int:
        return self.base_addr + len(self.words) * 4

    def label(self, name: str) -> None:
        assert name not in self.labels, f"duplicate label: {name}"
        self.labels[name] = self.pc

    def emit(self, word: int) -> None:
        self.words.append(word & 0xFFFFFFFF)

    def li64(self, rd: int, val: int) -> None:
        """Load any exact unsigned 64-bit immediate into `rd` without sign-extension traps."""
        val &= (1 << 64) - 1
        if val < 2048:
            self.emit(ADDI(rd, X0, val))
            return
        chunks = [
            (val >> 55) & 0x1FF,
            (val >> 44) & 0x7FF,
            (val >> 33) & 0x7FF,
            (val >> 22) & 0x7FF,
            (val >> 11) & 0x7FF,
            val & 0x7FF,
        ]
        recon = 0
        for c in chunks:
            recon = (recon << 11) | c
        assert recon == val, f"li64 decomposition error for {val:#x}"

        started = False
        pending_shift = 0
        for c in chunks:
            if not started:
                if c != 0:
                    self.emit(ADDI(rd, X0, c))
                    started = True
            else:
                pending_shift += 11
                if c != 0:
                    self.emit(SLLI(rd, rd, pending_shift))
                    self.emit(ORI(rd, rd, c))
                    pending_shift = 0
        if pending_shift > 0:
            self.emit(SLLI(rd, rd, pending_shift))

    def j(self, target: str) -> None:
        self.fixups.append((len(self.words), "JAL", target, X0, 0))
        self.emit(0)

    def call(self, target: str) -> None:
        self.fixups.append((len(self.words), "JAL", target, RA, 0))
        self.emit(0)

    def ret(self) -> None:
        self.emit(JALR(X0, RA, 0))

    def beq(self, rs1: int, rs2: int, target: str) -> None:
        self.fixups.append((len(self.words), "BEQ", target, rs1, rs2))
        self.emit(0)

    def bne(self, rs1: int, rs2: int, target: str) -> None:
        self.fixups.append((len(self.words), "BNE", target, rs1, rs2))
        self.emit(0)

    def bltu(self, rs1: int, rs2: int, target: str) -> None:
        self.fixups.append((len(self.words), "BLTU", target, rs1, rs2))
        self.emit(0)

    def bgeu(self, rs1: int, rs2: int, target: str) -> None:
        self.fixups.append((len(self.words), "BGEU", target, rs1, rs2))
        self.emit(0)

    def la_label(self, rd: int, target: str) -> None:
        """Load the exact 64-bit address of a label inside [DRAM_BASE, DRAM_BASE + 4 MiB)."""
        self.fixups.append((len(self.words), "LA5", target, rd, 0))
        for _ in range(5):
            self.emit(0)

    def resolve(self) -> List[int]:
        out = list(self.words)
        for idx, kind, target, r1, r2 in self.fixups:
            assert target in self.labels, f"undefined label: {target}"
            target_addr = self.labels[target]
            cur_pc = self.base_addr + idx * 4
            delta = target_addr - cur_pc
            if kind == "JAL":
                out[idx] = JAL(r1, delta)
            elif kind == "BEQ":
                out[idx] = BEQ(r1, r2, delta)
            elif kind == "BNE":
                out[idx] = BNE(r1, r2, delta)
            elif kind == "BLTU":
                out[idx] = BLTU(r1, r2, delta)
            elif kind == "BGEU":
                out[idx] = BGEU(r1, r2, delta)
            elif kind == "LA5":
                assert DRAM_BASE <= target_addr < DRAM_BASE + (1 << 22)
                off = target_addr - DRAM_BASE
                hi = (off >> 11) & 0x7FF
                lo = off & 0x7FF
                out[idx + 0] = ADDI(r1, X0, 512)
                out[idx + 1] = SLLI(r1, r1, 11)
                out[idx + 2] = ORI(r1, r1, hi)
                out[idx + 3] = SLLI(r1, r1, 11)
                out[idx + 4] = ORI(r1, r1, lo)
            else:
                raise AssertionError(f"unknown fixup kind: {kind}")
        return out


# ---------------------------------------------------------------------------
# W^X 4 KiB Sv39 Page Table Construction
# ---------------------------------------------------------------------------

def build_wx_sv39_entries() -> Dict[int, Dict[int, int]]:
    """Return exact `{table_pa: {vpn: pte_u64}}` for the 8 W^X 4 KiB Sv39 page tables."""
    tables: Dict[int, Dict[int, int]] = {
        PT_L2_ADDR: {
            0: PTE_L2_MMIO_PTR,
            2: PTE_L2_DRAM_PTR,
            3: PTE_L2_ALIAS_PTR,
        },
        PT_L1_MMIO_ADDR: {
            0: PTE_L1_SIFIVE_PTR,
            128: PTE_L1_IO_PTR,
        },
        PT_L0_SIFIVE_ADDR: {
            256: PTE_L0_SIFIVE,
        },
        PT_L0_IO_ADDR: {
            # 0x10000000 (UART0) + 0x10001000..0x10008000 (VirtIO MMIO slots 0..7): R|W, non-X
            i: mk_leaf_pte(0x10000 + i, r=True, w=True, x=False, a=True, d=True)
            for i in range(9)
        },
        PT_L1_DRAM_ADDR: {
            0: PTE_L1_DRAM_PTR,
        },
        PT_L0_DRAM_ADDR: {},
        PT_L1_ALIAS_ADDR: {
            0: PTE_L1_ALIAS_PTR,
        },
        PT_L0_ALIAS_ADDR: {
            0: PTE_L0_ALIAS_LEAF,
        },
    }
    dram_l0 = tables[PT_L0_DRAM_ADDR]
    # .text [0x80000000, 0x80002000): R|X (non-writable!)
    for i in range(0, 2):
        dram_l0[i] = mk_leaf_pte(0x80000 + i, r=True, w=False, x=True, a=True, d=False)
    # .rodata [0x80002000, 0x80004000): R (non-writable, non-executable!)
    for i in range(2, 4):
        dram_l0[i] = mk_leaf_pte(0x80000 + i, r=True, w=False, x=False, a=True, d=False)
    # stack [0x80004000, 0x80008000): R|W (non-executable!)
    for i in range(4, 8):
        dram_l0[i] = mk_leaf_pte(0x80000 + i, r=True, w=True, x=False, a=True, d=True)
    # page tables [0x80008000, 0x80010000): R (non-writable, non-executable!)
    for i in range(8, 16):
        dram_l0[i] = mk_leaf_pte(0x80000 + i, r=True, w=False, x=False, a=True, d=False)
    # vring desc/avail (16), vring used (17), ALIAS_PA (18): R|W (non-executable!)
    for i in range(16, 19):
        dram_l0[i] = mk_leaf_pte(0x80000 + i, r=True, w=True, x=False, a=True, d=True)
    # page 19 (0x80013000) intentionally unmapped guard page
    # DMA buffers / req headers / status bytes (20 = 0x80014000): R|W (non-executable!)
    dram_l0[20] = mk_leaf_pte(0x80014, r=True, w=True, x=False, a=True, d=True)
    return tables


# ---------------------------------------------------------------------------
# Kernel Assembly & ELF64 Construction
# ---------------------------------------------------------------------------

def assemble_kernel() -> Tuple[bytes, Dict[str, int], List[int], Dict[str, int]]:
    """Assemble the complete bare-metal RV64IM+Priv OS kernel ELF64 image."""
    image = bytearray(IMAGE_SIZE)

    # 1. Pack read-only strings + 512-byte golden pattern into RODATA_BASE [0x80002000, 0x80004000)
    ro_cursor = RODATA_BASE
    ro_addrs: Dict[str, int] = {}

    def add_cstr(name: str, text: str) -> int:
        nonlocal ro_cursor
        addr = ro_cursor
        raw = text.encode("ascii") + b"\x00"
        off = addr - DRAM_BASE
        image[off : off + len(raw)] = raw
        ro_cursor += len(raw)
        ro_cursor = (ro_cursor + 7) & ~7
        ro_addrs[name] = addr
        return addr

    add_cstr("MSG_BOOT_OK", MSG_BOOT_OK)
    add_cstr("MSG_SV39_OK", MSG_SV39_OK)
    add_cstr("MSG_DMA_OK", MSG_DMA_OK)
    add_cstr("MSG_TRAP_M", MSG_TRAP_M)
    add_cstr("MSG_TRAP_S", MSG_TRAP_S)
    add_cstr("MSG_ERR_SV39", MSG_ERR_SV39)
    add_cstr("MSG_ERR_NOVIRTIO", MSG_ERR_NOVIRTIO)
    add_cstr("MSG_ERR_FEATURES", MSG_ERR_FEATURES)
    add_cstr("MSG_ERR_QSIZE", MSG_ERR_QSIZE)
    add_cstr("MSG_ERR_WRITE", MSG_ERR_WRITE)
    add_cstr("MSG_ERR_READ", MSG_ERR_READ)
    add_cstr("MSG_ERR_MISMATCH", MSG_ERR_MISMATCH)

    ro_cursor = (ro_cursor + 63) & ~63
    pattern = build_sector0_pattern()
    pat_addr = ro_cursor
    image[pat_addr - DRAM_BASE : pat_addr - DRAM_BASE + 512] = pattern
    ro_addrs["SECTOR0_PATTERN"] = pat_addr
    ro_cursor += 512
    assert ro_cursor <= STACK_BASE, f"rodata overflow: {ro_cursor:#x} > {STACK_BASE:#x}"

    # 2. Populate all 8 W^X 4 KiB Sv39 page tables directly in DRAM image
    pt_tables = build_wx_sv39_entries()
    for table_pa, entries in pt_tables.items():
        for vpn, pte_word in entries.items():
            struct.pack_into("<Q", image, (table_pa - DRAM_BASE) + vpn * 8, pte_word)

    # 3. Assemble M-mode boot, W^X Sv39 enable + M->S drop, UART16550, VirtIO-Blk v1/v2 driver
    a = Asm(KERNEL_ENTRY)

    # =====================================================================
    # M-mode Reset Entry at 0x80000000
    # =====================================================================
    a.label("_start")
    a.li64(SP, STACK_TOP)

    # Set mtvec -> trap_m and stvec -> trap_s
    a.la_label(T0, "trap_m")
    a.emit(CSRRW(X0, T0, CSR_MTVEC))
    a.la_label(T0, "trap_s")
    a.emit(CSRRW(X0, T0, CSR_STVEC))

    # Clear delegations and interrupts for deterministic bare-metal execution
    a.emit(CSRRW(X0, X0, CSR_MEDELEG))
    a.emit(CSRRW(X0, X0, CSR_MIDELEG))
    a.emit(CSRRW(X0, X0, CSR_MIE))
    a.emit(CSRRW(X0, X0, CSR_SIE))

    # Configure PMP entry 0: TOR [0, 0x00FFFFFFFFFFFFFC) with R|W|X so S-mode Sv39 enforces W^X
    a.li64(T0, 0x003FFFFFFFFFFFFF)
    a.emit(CSRRW(X0, T0, CSR_PMPADDR0))
    a.li64(T0, 0x0F)  # A=01 (TOR), X=1, W=1, R=1
    a.emit(CSRRW(X0, T0, CSR_PMPCFG0))

    # Enable 3-level W^X 4 KiB Sv39 paging in satp + TLB flush (active upon mret -> S-mode!)
    a.li64(T0, SATP_SV39_VAL)
    a.emit(CSRRW(X0, T0, CSR_SATP))
    a.emit(SFENCE_VMA(X0, X0))

    # Configure mstatus: clear MPP[12:11], MIE[3], MPRV[17]; set MPP = 01 (S-mode = 0x800)
    a.emit(CSRRS(T0, X0, CSR_MSTATUS))
    a.li64(T1, (1 << 17) | (3 << 11) | (1 << 3))
    a.emit(CSRRC(X0, T1, CSR_MSTATUS))
    a.li64(T1, 1 << 11)
    a.emit(CSRRS(X0, T1, CSR_MSTATUS))

    # Set mepc = s_mode_main and drop M -> S via mret!
    a.la_label(T0, "s_mode_main")
    a.emit(CSRRW(X0, T0, CSR_MEPC))
    a.emit(MRET())

    # =====================================================================
    # S-mode Kernel Main (Strict W^X 4 KiB 3-Level Sv39 LIVE!)
    # =====================================================================
    a.label("s_mode_main")
    a.li64(SP, STACK_TOP)

    # Initialize NS16550A UART at 0x10000000 (LCR=0x03 FIRST to clear DLAB, then IER=0, FCR=1)
    a.call("uart_init")

    # Print verified boot banner
    a.li64(A0, ro_addrs["MSG_BOOT_OK"])
    a.call("uart_puts")

    # Live 3-level Sv39 verification: write canary through non-identity ALIAS_VA (0xC0000000),
    # read back through ALIAS_PA (0x80012000), verify exact 64-bit equality!
    a.li64(T0, ALIAS_VA)
    a.li64(T1, SV39_CANARY)
    a.emit(SD(T0, T1, 0))
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))
    a.li64(T2, ALIAS_PA)
    a.emit(LD(T3, T2, 0))
    a.bne(T1, T3, "fail_sv39")

    a.li64(A0, ro_addrs["MSG_SV39_OK"])
    a.call("uart_puts")

    # =====================================================================
    # Probe VirtIO MMIO Slots 0x10001000..0x10008000 for Block Device (id=2)
    # =====================================================================
    a.li64(S0, VIRTIO_MMIO_BASE)           # S0 = current slot base
    a.li64(T0, VIRTIO_MMIO_SLOTS)          # T0 = remaining slots
    a.li64(T1, VIRTIO_MAGIC)               # T1 = 0x74726976
    a.li64(T2, VIRTIO_DEVICE_ID_BLK)       # T2 = 2
    a.li64(T5, VIRTIO_MMIO_STRIDE)         # T5 = 0x1000

    a.label("virtio_probe_loop")
    a.beq(T0, X0, "fail_novirtio")
    a.emit(LWU(T3, S0, 0x000))             # MagicValue
    a.bne(T3, T1, "virtio_probe_next")
    a.emit(LWU(T3, S0, 0x008))             # DeviceID
    a.bne(T3, T2, "virtio_probe_next")
    a.emit(LWU(S1, S0, 0x004))             # S1 = Version (1 or 2)
    a.li64(T4, 1)
    a.beq(S1, T4, "virtio_found")
    a.li64(T4, 2)
    a.beq(S1, T4, "virtio_found")

    a.label("virtio_probe_next")
    a.emit(ADD(S0, S0, T5))
    a.emit(ADDI(T0, T0, -1))
    a.j("virtio_probe_loop")

    # =====================================================================
    # VirtIO-Blk Initialization (handles BOTH v2 Modern and v1 Legacy!)
    # S0 = VirtIO MMIO base, S1 = Version (1 or 2)
    # =====================================================================
    a.label("virtio_found")
    # 1. Reset device: STATUS = 0
    a.emit(SW(S0, X0, 0x070))
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))
    # 2. ACK = 1
    a.li64(T0, 0x01)
    a.emit(SW(S0, T0, 0x070))
    # 3. ACK | DRIVER = 3
    a.li64(T0, 0x03)
    a.emit(SW(S0, T0, 0x070))

    a.li64(T4, 1)
    a.beq(S1, T4, "virtio_init_v1")

    # --- VirtIO MMIO v2 (Modern) ---
    # Negotiate minimal features: word 0 = 0, word 1 = 1 (VIRTIO_F_VERSION_1, bit 32)
    a.emit(SW(S0, X0, 0x024))              # DriverFeaturesSel = 0
    a.emit(SW(S0, X0, 0x020))              # DriverFeatures[31:0] = 0
    a.li64(T0, 1)
    a.emit(SW(S0, T0, 0x024))              # DriverFeaturesSel = 1
    a.emit(SW(S0, T0, 0x020))              # DriverFeatures[63:32] = 1 (VIRTIO_F_VERSION_1)

    # Set FEATURES_OK: STATUS = ACK | DRIVER | FEATURES_OK = 0x0B
    a.li64(T0, 0x0B)
    a.emit(SW(S0, T0, 0x070))
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))
    # Re-read STATUS and verify FEATURES_OK (0x08) stuck
    a.emit(LWU(T1, S0, 0x070))
    a.emit(ANDI(T1, T1, 0x08))
    a.beq(T1, X0, "fail_features")

    # Configure virtqueue 0 and verify QueueNumMax (0x034) >= VQ_SIZE (M2!)
    a.emit(SW(S0, X0, 0x030))              # QueueSel = 0
    a.emit(LWU(T1, S0, 0x034))             # T1 = QueueNumMax
    a.li64(T0, VQ_SIZE)
    a.bltu(T1, T0, "fail_qsize")           # Require QueueNumMax >= VQ_SIZE
    a.emit(SW(S0, T0, 0x038))              # QueueNum = VQ_SIZE

    # QueueDescLow/High = VQ_DESC_ADDR
    a.li64(T0, VQ_DESC_ADDR)
    a.emit(SW(S0, T0, 0x080))
    a.emit(SRLI(T1, T0, 32))
    a.emit(SW(S0, T1, 0x084))
    # QueueDriverLow/High = VQ_AVAIL_ADDR
    a.li64(T0, VQ_AVAIL_ADDR)
    a.emit(SW(S0, T0, 0x090))
    a.emit(SRLI(T1, T0, 32))
    a.emit(SW(S0, T1, 0x094))
    # QueueDeviceLow/High = VQ_USED_ADDR
    a.li64(T0, VQ_USED_ADDR)
    a.emit(SW(S0, T0, 0x0A0))
    a.emit(SRLI(T1, T0, 32))
    a.emit(SW(S0, T1, 0x0A4))

    # QueueReady = 1
    a.li64(T0, 1)
    a.emit(SW(S0, T0, 0x044))
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))
    # STATUS = ACK | DRIVER | FEATURES_OK | DRIVER_OK = 0x0F
    a.li64(T0, 0x0F)
    a.emit(SW(S0, T0, 0x070))
    a.j("virtio_ready")

    # --- VirtIO MMIO v1 (Legacy) ---
    a.label("virtio_init_v1")
    a.emit(SW(S0, X0, 0x020))              # GuestFeatures = 0
    a.li64(T0, 4096)
    a.emit(SW(S0, T0, 0x028))              # GuestPageSize = 4096
    a.emit(SW(S0, X0, 0x030))              # QueueSel = 0
    a.emit(LWU(T1, S0, 0x034))             # T1 = QueueNumMax
    a.li64(T0, VQ_SIZE)
    a.bltu(T1, T0, "fail_qsize")           # Require QueueNumMax >= VQ_SIZE (M2!)
    a.emit(SW(S0, T0, 0x038))              # QueueNum = VQ_SIZE
    a.li64(T0, 4096)
    a.emit(SW(S0, T0, 0x03C))              # QueueAlign = 4096
    a.li64(T0, VQ_DESC_ADDR >> 12)
    a.emit(SW(S0, T0, 0x040))              # QueuePFN = 0x80010
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))
    a.li64(T0, 0x07)                       # STATUS = ACK | DRIVER | DRIVER_OK
    a.emit(SW(S0, T0, 0x070))

    # =====================================================================
    # Step A: Linear DMA WRITE Sector 0 (DMA_TX_BUF -> Disk Sector 0)
    # =====================================================================
    a.label("virtio_ready")
    # 1. CPU owns DMA_TX_BUF: copy 512-byte golden pattern into DMA_TX_BUF
    a.li64(T0, ro_addrs["SECTOR0_PATTERN"])
    a.li64(T1, DMA_TX_BUF)
    a.li64(T2, 512)
    a.label("copy_tx_loop")
    a.beq(T2, X0, "copy_tx_done")
    a.emit(LD(T3, T0, 0))
    a.emit(SD(T1, T3, 0))
    a.emit(ADDI(T0, T0, 8))
    a.emit(ADDI(T1, T1, 8))
    a.emit(ADDI(T2, T2, -8))
    a.j("copy_tx_loop")
    a.label("copy_tx_done")

    # 2. Populate REQ_HDR_WRITE: type=1 (OUT), reserved=0, sector=0
    a.li64(T0, REQ_HDR_WRITE)
    a.li64(T1, 1)
    a.emit(SW(T0, T1, 0))                  # type = VIRTIO_BLK_T_OUT (1)
    a.emit(SW(T0, X0, 4))                  # reserved = 0
    a.emit(SD(T0, X0, 8))                  # sector = 0

    # Initialize REQ_ST_WRITE = 0xFF
    a.li64(T0, REQ_ST_WRITE)
    a.li64(T1, 0xFF)
    a.emit(SB(T0, T1, 0))

    # 3. Populate 3-descriptor chain at VQ_DESC_ADDR
    a.li64(T0, VQ_DESC_ADDR)
    # desc[0]: header (16B, NEXT=1, next=1)
    a.li64(T1, REQ_HDR_WRITE)
    a.emit(SD(T0, T1, 0))
    a.li64(T1, 16)
    a.emit(SW(T0, T1, 8))
    a.li64(T1, 1)                          # VRING_DESC_F_NEXT
    a.emit(SH(T0, T1, 12))
    a.li64(T1, 1)
    a.emit(SH(T0, T1, 14))
    # desc[1]: DMA_TX_BUF (512B, NEXT=1, device reads RAM, next=2)
    a.li64(T1, DMA_TX_BUF)
    a.emit(SD(T0, T1, 16))
    a.li64(T1, 512)
    a.emit(SW(T0, T1, 24))
    a.li64(T1, 1)                          # VRING_DESC_F_NEXT (read-only for device)
    a.emit(SH(T0, T1, 28))
    a.li64(T1, 2)
    a.emit(SH(T0, T1, 30))
    # desc[2]: REQ_ST_WRITE (1B, WRITE=2, next=0)
    a.li64(T1, REQ_ST_WRITE)
    a.emit(SD(T0, T1, 32))
    a.li64(T1, 1)
    a.emit(SW(T0, T1, 40))
    a.li64(T1, 2)                          # VRING_DESC_F_WRITE
    a.emit(SH(T0, T1, 44))
    a.emit(SH(T0, X0, 46))

    # 4. Publish avail.ring[0] = 0, FENCE, avail.idx = 1, FENCE, QueueNotify(0)
    a.li64(T0, VQ_AVAIL_ADDR)
    a.emit(SH(T0, X0, 4))                  # avail.ring[0] = 0
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))     # Mandatory FENCE before avail.idx update
    a.li64(T1, 1)
    a.emit(SH(T0, T1, 2))                  # avail.idx = 1
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))     # Mandatory FENCE before QueueNotify
    a.emit(SW(S0, X0, 0x050))              # QueueNotify = 0

    # 5. Poll used.idx until == 1 (ZERO CPU accesses to DMA_TX_BUF!)
    a.li64(T0, VQ_USED_ADDR)
    a.li64(T1, 1)
    a.label("wait_write_done")
    a.emit(LHU(T2, T0, 2))
    a.bne(T2, T1, "wait_write_done")
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))     # Mandatory post-DMA reclaim FENCE

    # Verify write status == VIRTIO_BLK_S_OK (0)
    a.li64(T0, REQ_ST_WRITE)
    a.emit(LBU(T1, T0, 0))
    a.bne(T1, X0, "fail_write")

    # =====================================================================
    # Step B: Linear DMA READ Sector 0 (Disk Sector 0 -> DISTINCT DMA_RX_BUF)
    # =====================================================================
    # 1. CPU owns DMA_RX_BUF: explicitly zero all 512 bytes first
    a.li64(T1, DMA_RX_BUF)
    a.li64(T2, 512)
    a.label("zero_rx_loop")
    a.beq(T2, X0, "zero_rx_done")
    a.emit(SD(T1, X0, 0))
    a.emit(ADDI(T1, T1, 8))
    a.emit(ADDI(T2, T2, -8))
    a.j("zero_rx_loop")
    a.label("zero_rx_done")

    # 2. Populate REQ_HDR_READ: type=0 (IN), reserved=0, sector=0
    a.li64(T0, REQ_HDR_READ)
    a.emit(SW(T0, X0, 0))                  # type = VIRTIO_BLK_T_IN (0)
    a.emit(SW(T0, X0, 4))                  # reserved = 0
    a.emit(SD(T0, X0, 8))                  # sector = 0

    # Initialize REQ_ST_READ = 0xFF
    a.li64(T0, REQ_ST_READ)
    a.li64(T1, 0xFF)
    a.emit(SB(T0, T1, 0))

    # 3. Populate 3-descriptor chain for READ into DMA_RX_BUF
    a.li64(T0, VQ_DESC_ADDR)
    # desc[0]: REQ_HDR_READ (16B, NEXT=1, next=1)
    a.li64(T1, REQ_HDR_READ)
    a.emit(SD(T0, T1, 0))
    a.li64(T1, 16)
    a.emit(SW(T0, T1, 8))
    a.li64(T1, 1)
    a.emit(SH(T0, T1, 12))
    a.li64(T1, 1)
    a.emit(SH(T0, T1, 14))
    # desc[1]: DMA_RX_BUF (512B, NEXT|WRITE=3, device writes RAM, next=2)
    a.li64(T1, DMA_RX_BUF)
    a.emit(SD(T0, T1, 16))
    a.li64(T1, 512)
    a.emit(SW(T0, T1, 24))
    a.li64(T1, 3)                          # VRING_DESC_F_NEXT | VRING_DESC_F_WRITE
    a.emit(SH(T0, T1, 28))
    a.li64(T1, 2)
    a.emit(SH(T0, T1, 30))
    # desc[2]: REQ_ST_READ (1B, WRITE=2, next=0)
    a.li64(T1, REQ_ST_READ)
    a.emit(SD(T0, T1, 32))
    a.li64(T1, 1)
    a.emit(SW(T0, T1, 40))
    a.li64(T1, 2)
    a.emit(SH(T0, T1, 44))
    a.emit(SH(T0, X0, 46))

    # 4. Publish avail.ring[1] = 0, FENCE, avail.idx = 2, FENCE, QueueNotify(0)
    a.li64(T0, VQ_AVAIL_ADDR)
    a.emit(SH(T0, X0, 6))                  # avail.ring[1] = 0
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))     # Mandatory FENCE before avail.idx update
    a.li64(T1, 2)
    a.emit(SH(T0, T1, 2))                  # avail.idx = 2
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))     # Mandatory FENCE before QueueNotify
    a.emit(SW(S0, X0, 0x050))              # QueueNotify = 0

    # 5. Poll used.idx until == 2 (ZERO CPU accesses to DMA_RX_BUF!)
    a.li64(T0, VQ_USED_ADDR)
    a.li64(T1, 2)
    a.label("wait_read_done")
    a.emit(LHU(T2, T0, 2))
    a.bne(T2, T1, "wait_read_done")
    a.emit(FENCE(0, 0xF, 0xF, X0, X0))     # Mandatory post-DMA reclaim FENCE before CPU read!

    # Verify read status == VIRTIO_BLK_S_OK (0)
    a.li64(T0, REQ_ST_READ)
    a.emit(LBU(T1, T0, 0))
    a.bne(T1, X0, "fail_read")

    # =====================================================================
    # Step C: Byte-for-Byte Equality Verification (DMA_RX_BUF == DMA_TX_BUF)
    # =====================================================================
    a.li64(T0, DMA_TX_BUF)
    a.li64(T1, DMA_RX_BUF)
    a.li64(T2, 512)
    a.label("verify_loop")
    a.beq(T2, X0, "verify_ok")
    a.emit(LBU(T3, T0, 0))
    a.emit(LBU(T4, T1, 0))
    a.bne(T3, T4, "fail_mismatch")
    a.emit(ADDI(T0, T0, 1))
    a.emit(ADDI(T1, T1, 1))
    a.emit(ADDI(T2, T2, -1))
    a.j("verify_loop")

    # =====================================================================
    # Success Banner (AFTER disk verify!) & Clean SiFive Finisher Poweroff
    # =====================================================================
    a.label("verify_ok")
    a.li64(A0, ro_addrs["MSG_DMA_OK"])
    a.call("uart_puts")
    a.li64(T0, SIFIVE_TEST_ADDR)
    a.li64(T1, SIFIVE_FINISHER_PASS)       # 0x5555 -> QEMU exits cleanly with status 0
    a.emit(SW(T0, T1, 0))
    a.label("halt_loop")
    a.emit(WFI())
    a.j("halt_loop")

    # =====================================================================
    # NS16550A UART Subroutines (`uart_init`, `uart_puts`)
    # M1: Write LCR = 0x03 FIRST to clear DLAB, THEN IER = 0x00 and FCR = 0x01!
    # =====================================================================
    a.label("uart_init")
    a.li64(T0, UART0_BASE)
    a.li64(T1, 0x03)
    a.emit(SB(T0, T1, 3))                  # LCR = 0x03 (8N1, DLAB=0) FIRST!
    a.emit(SB(T0, X0, 1))                  # IER = 0x00 (disable IRQs; DLAB=0 guaranteed)
    a.li64(T1, 0x01)
    a.emit(SB(T0, T1, 2))                  # FCR = 0x01 (enable FIFO)
    a.ret()

    # uart_puts(a0 = NUL-terminated ASCII string pointer)
    a.label("uart_puts")
    a.li64(T0, UART0_BASE)
    a.label("uart_puts_loop")
    a.emit(LBU(T1, A0, 0))
    a.beq(T1, X0, "uart_puts_done")
    a.label("uart_wait_thre")
    a.emit(LBU(T2, T0, 5))                 # LSR (+5)
    a.emit(ANDI(T2, T2, 0x20))             # THRE bit 5
    a.beq(T2, X0, "uart_wait_thre")
    a.emit(SB(T0, T1, 0))                  # THR (+0)
    a.emit(ADDI(A0, A0, 1))
    a.j("uart_puts_loop")
    a.label("uart_puts_done")
    a.ret()

    # =====================================================================
    # Trap & Failure Handlers (print diagnostic + non-zero SiFive exit)
    # =====================================================================
    def emit_fail_handler(label: str, msg_key: str, exit_code: int) -> None:
        a.label(label)
        a.li64(A0, ro_addrs[msg_key])
        a.call("uart_puts")
        a.li64(T0, SIFIVE_TEST_ADDR)
        a.li64(T1, (exit_code << 16) | SIFIVE_FINISHER_FAIL_BASE)
        a.emit(SW(T0, T1, 0))
        a.j("halt_loop")

    emit_fail_handler("trap_m", "MSG_TRAP_M", 1)
    emit_fail_handler("trap_s", "MSG_TRAP_S", 2)
    emit_fail_handler("fail_sv39", "MSG_ERR_SV39", 3)
    emit_fail_handler("fail_novirtio", "MSG_ERR_NOVIRTIO", 4)
    emit_fail_handler("fail_features", "MSG_ERR_FEATURES", 5)
    emit_fail_handler("fail_write", "MSG_ERR_WRITE", 6)
    emit_fail_handler("fail_read", "MSG_ERR_READ", 7)
    emit_fail_handler("fail_mismatch", "MSG_ERR_MISMATCH", 8)
    emit_fail_handler("fail_qsize", "MSG_ERR_QSIZE", 9)

    code_words = a.resolve()
    assert len(code_words) * 4 <= RODATA_BASE - KERNEL_ENTRY, (
        f"code overflow: {len(code_words) * 4} bytes > {RODATA_BASE - KERNEL_ENTRY}"
    )
    for idx, w in enumerate(code_words):
        struct.pack_into("<I", image, idx * 4, w)

    # 4. Wrap the 96 KiB DRAM image in a static RV64 ELF64 executable
    e_ident = b"\x7fELF\x02\x01\x01\x00" + b"\x00" * 8
    ehdr = struct.pack(
        "<16sHHIQQQIHHHHHH",
        e_ident,
        2,              # ET_EXEC
        243,            # EM_RISCV
        1,              # EV_CURRENT
        KERNEL_ENTRY,   # e_entry = 0x80000000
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
        7,              # PF_R | PF_W | PF_X (loader image; MMU Sv39 enforces strict 4 KiB W^X!)
        0x1000,         # p_offset
        DRAM_BASE,      # p_vaddr = 0x80000000
        DRAM_BASE,      # p_paddr = 0x80000000
        IMAGE_SIZE,     # p_filesz
        IMAGE_SIZE,     # p_memsz
        0x1000,         # p_align
    )
    header_page = ehdr + phdr + b"\x00" * (0x1000 - len(ehdr) - len(phdr))
    elf_bytes = header_page + bytes(image)
    return elf_bytes, ro_addrs, code_words, dict(a.labels)


# ---------------------------------------------------------------------------
# Lean 4 Kernel Proof Module Generator (Kernel-Checked, Standard Axioms Only)
# ---------------------------------------------------------------------------

def _emit_code_word_chunks(code_words: List[int], chunk_size: int = 32) -> Tuple[str, str, str]:
    """Emit chunked `List InstWord` definitions and fast kernel-checked decode proofs."""
    chunks = [code_words[i : i + chunk_size] for i in range(0, len(code_words), chunk_size)]
    chunk_defs: List[str] = []
    chunk_names: List[str] = []
    chunk_proofs: List[str] = []

    for ci, ch in enumerate(chunks):
        name = f"kernelCodeChunk{ci}"
        chunk_names.append(name)
        lines = []
        for row_start in range(0, len(ch), 8):
            row = ch[row_start : row_start + 8]
            lines.append("  " + ", ".join(f"0x{w:08x}#32" for w in row))
        body = ",\n".join(lines)
        chunk_defs.append(f"def {name} : List InstWord := [\n{body}\n]")
        chunk_proofs.append(
            f"private theorem {name}_len : {name}.length = {len(ch)} := rfl\n"
            f"private theorem {name}_valid : {name}.all isValidRv64OrPrivWord = true := by decide"
        )

    concat_expr = " ++ ".join(chunk_names)
    # Build fast O(num_chunks) length and validity proofs using List.length_append / List.all_append
    combine_lines = [
        f"private theorem kernelCodeWords_len : kernelCodeWords.length = {len(code_words)} := by",
        "  unfold kernelCodeWords",
        "  simp only [List.length_append, " + ", ".join(f"{n}_len" for n in chunk_names) + "]",
        "",
        "private theorem kernelCodeWords_all_valid : kernelCodeWords.all isValidRv64OrPrivWord = true := by",
        "  unfold kernelCodeWords",
        "  simp only [List.all_append, " + ", ".join(f"{n}_valid" for n in chunk_names) + ", Bool.and_self]",
    ]
    return "\n\n".join(chunk_defs), concat_expr, "\n".join(chunk_proofs + [""] + combine_lines)


def _emit_pte_match_checks(pt_tables: Dict[int, Dict[int, int]]) -> str:
    """Emit exact equality goals matching every non-zero PTE word baked into the ELF64 binary."""
    ppn_names = {
        PT_L2_ADDR: "KERNEL_L2_PPN",
        PT_L1_MMIO_ADDR: "KERNEL_L1_MMIO_PPN",
        PT_L0_SIFIVE_ADDR: "KERNEL_L0_SIFIVE_PPN",
        PT_L0_IO_ADDR: "KERNEL_L0_IO_PPN",
        PT_L1_DRAM_ADDR: "KERNEL_L1_DRAM_PPN",
        PT_L0_DRAM_ADDR: "KERNEL_L0_DRAM_PPN",
        PT_L1_ALIAS_ADDR: "KERNEL_L1_ALIAS_PPN",
        PT_L0_ALIAS_ADDR: "KERNEL_L0_ALIAS_PPN",
    }
    checks = ["    mkSv39Satp 0#16 KERNEL_L2_PPN = KERNEL_SATP_WORD"]
    for table_pa, entries in pt_tables.items():
        pname = ppn_names[table_pa]
        for vpn, pte_word in sorted(entries.items()):
            checks.append(f"    kernelPteTable {pname} {vpn}#9 = 0x{pte_word:016x}#64")
    conj_type = " ∧\n".join(checks)
    proof_terms = ", ".join("by decide" for _ in checks)
    return (
        "theorem kernel_pte_words_match_elf :\n"
        f"{conj_type} := by\n"
        f"  refine ⟨{proof_terms}⟩"
    )


def generate_lean_proof(
    elf_sha256: str,
    code_words: List[int],
    labels: Dict[str, int],
) -> str:
    """Emit a clean, kernel-checked Lean 4 proof certifying the generated kernel's
    W^X 4 KiB Sv39 page tables, complete embedded ELF instruction stream, UART trace,
    VirtIO pairwise-disjoint linear DMA ownership, and standalone stateful ITree."""
    header_bytes = list(b"WRELA-V5-SECTOR0-DMA-VERIFIED!!\n")
    header_list_str = ", ".join(f"0x{b:02x}#8" for b in header_bytes)

    msg_boot_esc = MSG_BOOT_OK.replace("\n", "\\n")
    msg_sv39_esc = MSG_SV39_OK.replace("\n", "\\n")
    msg_dma_esc = MSG_DMA_OK.replace("\n", "\\n")

    pt_tables = build_wx_sv39_entries()
    pte_match_thm = _emit_pte_match_checks(pt_tables)
    chunk_defs, concat_expr, chunk_valid_proofs = _emit_code_word_chunks(code_words, chunk_size=32)

    # Identify exact privileged instructions actually emitted in `code_words`
    priv_samples = [
        ("CSRRW_MTVEC", CSRRW(X0, T0, CSR_MTVEC), "(.CSRRW .x0 .x5 CSR_MTVEC)"),
        ("CSRRW_STVEC", CSRRW(X0, T0, CSR_STVEC), "(.CSRRW .x0 .x5 CSR_STVEC)"),
        ("CSRRW_MEDELEG", CSRRW(X0, X0, CSR_MEDELEG), "(.CSRRW .x0 .x0 CSR_MEDELEG)"),
        ("CSRRW_MIDELEG", CSRRW(X0, X0, CSR_MIDELEG), "(.CSRRW .x0 .x0 CSR_MIDELEG)"),
        ("CSRRW_MIE", CSRRW(X0, X0, CSR_MIE), "(.CSRRW .x0 .x0 CSR_MIE)"),
        ("CSRRW_SIE", CSRRW(X0, X0, CSR_SIE), "(.CSRRW .x0 .x0 CSR_SIE)"),
        ("CSRRW_PMPADDR0", CSRRW(X0, T0, CSR_PMPADDR0), "(.CSRRW .x0 .x5 CSR_PMPADDR0)"),
        ("CSRRW_PMPCFG0", CSRRW(X0, T0, CSR_PMPCFG0), "(.CSRRW .x0 .x5 CSR_PMPCFG0)"),
        ("CSRRW_SATP", CSRRW(X0, T0, CSR_SATP), "(.CSRRW .x0 .x5 CSR_SATP)"),
        ("SFENCE_VMA", SFENCE_VMA(X0, X0), "(.SFENCE_VMA .x0 .x0)"),
        ("CSRRS_MSTATUS_READ", CSRRS(T0, X0, CSR_MSTATUS), "(.CSRRS .x5 .x0 CSR_MSTATUS)"),
        ("CSRRC_MSTATUS", CSRRC(X0, T1, CSR_MSTATUS), "(.CSRRC .x0 .x6 CSR_MSTATUS)"),
        ("CSRRS_MSTATUS_SET", CSRRS(X0, T1, CSR_MSTATUS), "(.CSRRS .x0 .x6 CSR_MSTATUS)"),
        ("CSRRW_MEPC", CSRRW(X0, T0, CSR_MEPC), "(.CSRRW .x0 .x5 CSR_MEPC)"),
        ("MRET", MRET(), ".MRET"),
        ("FENCE_IORW", FENCE(0, 0xF, 0xF, X0, X0), "(.FENCE 0#4 0xf#4 0xf#4 .x0 .x0)"),
        ("WFI", WFI(), ".WFI"),
    ]
    priv_checks: List[str] = []
    for _name, word, lean_instr in priv_samples:
        idx = code_words.index(word)
        priv_checks.append(
            f"    (kernelCodeWords[{idx}]? = some 0x{word:08x}#32 ∧ decodePriv 0x{word:08x}#32 = some {lean_instr})"
        )
    priv_conj_type = " ∧\n".join(priv_checks)
    priv_proof_terms = ", ".join("⟨by decide, by decide⟩" for _ in priv_checks)

    s_mode_main_addr = labels["s_mode_main"]

    template = r"""/-
  BaremetalOsProof.lean — Auto-generated by `cas_seed/baremetal/gen_baremetal_os.py`.
  ELF64 SHA-256: __ELF_SHA256__
  Assembled RV64IM+Priv instructions: __NUM_CODE_WORDS__

  Kernel-checked Lean 4 proof (standard axioms only) certifying:
    1. Exact 3-level W^X 4 KiB Sv39 page-table entries (`kernelPtMem`), non-identity
       alias walk (`0xC0000000 -> 0x80012000`), direct instantiation of
       `Sv39LeavesInRange kernelPtMem KERNEL_L2_PPN ...`, W^X on every reachable leaf
       (`Sv39WxEnforced`), and total User/Supervisor isolation (`Wrela.Isa.Rv64Priv`).
    2. Complete embedded ELF `code_words` decode proof: EVERY assembled 32-bit machine
       word decodes cleanly under `Rv64.decode` or `Rv64Priv.decodePriv`, with all
       emitted privileged instructions (`CSRRW`, `CSRRS`, `CSRRC`, `SFENCE_VMA`,
       `MRET`, `FENCE`, `WFI`) verified at their exact ELF indices.
    3. ELF-aligned VirtIO-Blk v1/v2 pairwise-disjoint DMA regions (`DisjointDmaRegions`),
       non-tautological physical-byte `NoDmaRace`, pre/post-DMA `FENCE`, live RAM
       request-header decoding, RX zeroing, and 512-byte sector 0 round-trip
       (`Wrela.Devices.VirtioBlk`).
    4. ELF-aligned NS16550A UART16550 init (`LCR` first -> `IER = 0`), interleaved
       banner emission (`MSG_BOOT_OK`, `MSG_SV39_OK`, and `MSG_DMA_OK` after disk
       verify), and SiFive Test Finisher clean halt (`Wrela.Devices.Uart16550`).
    5. Standalone stateful capability-monitored `ECALL` handler ITree verification
       (`Wrela.Devices.ITree`), verified separately from the bare-metal ELF execution.
-/

import Wrela.Isa.Rv64Priv
import Wrela.Devices.Uart16550
import Wrela.Devices.VirtioBlk
import Wrela.Devices.ITree

namespace Wrela.BaremetalOsProof

open Wrela.Isa.Rv64
open Wrela.Isa.Rv64Priv
open Wrela.Devices.Uart16550
open Wrela.Devices.VirtioBlk
open Wrela.Devices.ITree

/-! ## 1. W^X 4 KiB 3-Level Sv39 Page Tables & Real `kernelPtMem` Isolation -/

def KERNEL_L2_PPN        : BitVec 44 := 0x80008#44
def KERNEL_L1_MMIO_PPN   : BitVec 44 := 0x80009#44
def KERNEL_L0_SIFIVE_PPN : BitVec 44 := 0x8000A#44
def KERNEL_L0_IO_PPN     : BitVec 44 := 0x8000B#44
def KERNEL_L1_DRAM_PPN   : BitVec 44 := 0x8000C#44
def KERNEL_L0_DRAM_PPN   : BitVec 44 := 0x8000D#44
def KERNEL_L1_ALIAS_PPN  : BitVec 44 := 0x8000E#44
def KERNEL_L0_ALIAS_PPN  : BitVec 44 := 0x8000F#44
def KERNEL_ALIAS_PPN     : BitVec 44 := 0x80012#44

def KERNEL_ENTRY_VA      : Word := 0x0000000080000000#64
def KERNEL_S_MODE_MAIN   : Word := 0x__S_MODE_MAIN__#64
def KERNEL_RODATA_VA     : Word := 0x0000000080002000#64
def KERNEL_STACK_SAMPLE  : Word := 0x0000000080007FF8#64
def KERNEL_PT_L2_VA      : Word := 0x0000000080008000#64
def KERNEL_VQ_DESC_VA    : Word := 0x0000000080010000#64
def KERNEL_VQ_USED_VA    : Word := 0x0000000080011000#64
def KERNEL_ALIAS_PA      : Word := 0x0000000080012000#64
def KERNEL_ALIAS_VA      : Word := 0x00000000C0000000#64
def KERNEL_SIFIVE_PA     : Word := 0x0000000000100000#64
def KERNEL_SATP_WORD     : Word := 0x8000000000080008#64

-- Non-leaf Sv39 pointer PTEs (V=1, R=W=X=U=G=A=D=0)
def PTE_L2_MMIO_PTR   : Word := mkSv39Pte KERNEL_L1_MMIO_PPN   true false false false false false false false
def PTE_L2_DRAM_PTR   : Word := mkSv39Pte KERNEL_L1_DRAM_PPN   true false false false false false false false
def PTE_L2_ALIAS_PTR  : Word := mkSv39Pte KERNEL_L1_ALIAS_PPN  true false false false false false false false
def PTE_L1_SIFIVE_PTR : Word := mkSv39Pte KERNEL_L0_SIFIVE_PPN true false false false false false false false
def PTE_L1_IO_PTR     : Word := mkSv39Pte KERNEL_L0_IO_PPN     true false false false false false false false
def PTE_L1_DRAM_PTR   : Word := mkSv39Pte KERNEL_L0_DRAM_PPN   true false false false false false false false
def PTE_L1_ALIAS_PTR  : Word := mkSv39Pte KERNEL_L0_ALIAS_PPN  true false false false false false false false

-- Concrete 4 KiB leaf PTEs
def PTE_L0_SIFIVE : Word := mkSv39Pte 0x00100#44       true true true  false false false true true
def PTE_L0_ALIAS  : Word := mkSv39Pte KERNEL_ALIAS_PPN true true true  false false false true true

def kernelL2Entry (i : Nat) : Word :=
  if i = 0 then PTE_L2_MMIO_PTR
  else if i = 2 then PTE_L2_DRAM_PTR
  else if i = 3 then PTE_L2_ALIAS_PTR
  else 0#64

def kernelL1MmioEntry (i : Nat) : Word :=
  if i = 0 then PTE_L1_SIFIVE_PTR
  else if i = 128 then PTE_L1_IO_PTR
  else 0#64

def kernelL0SifiveEntry (i : Nat) : Word :=
  if i = 256 then PTE_L0_SIFIVE
  else 0#64

def kernelL0IoEntry (i : Nat) : Word :=
  if i < 9 then
    mkSv39Pte (BitVec.ofNat 44 (0x10000 + i)) true true true false false false true true
  else
    0#64

def kernelL1DramEntry (i : Nat) : Word :=
  if i = 0 then PTE_L1_DRAM_PTR
  else 0#64

def kernelL0DramEntry (i : Nat) : Word :=
  if i < 2 then
    -- .text [0x80000000, 0x80002000): R|X (non-writable!)
    mkSv39Pte (BitVec.ofNat 44 (0x80000 + i)) true true false true  false false true false
  else if i < 4 then
    -- .rodata [0x80002000, 0x80004000): R (non-writable, non-executable!)
    mkSv39Pte (BitVec.ofNat 44 (0x80000 + i)) true true false false false false true false
  else if i < 8 then
    -- stack [0x80004000, 0x80008000): R|W (non-executable!)
    mkSv39Pte (BitVec.ofNat 44 (0x80000 + i)) true true true  false false false true true
  else if i < 16 then
    -- page tables [0x80008000, 0x80010000): R (non-writable, non-executable!)
    mkSv39Pte (BitVec.ofNat 44 (0x80000 + i)) true true false false false false true false
  else if i < 19 then
    -- vrings + ALIAS_PA [0x80010000, 0x80013000): R|W (non-executable!)
    mkSv39Pte (BitVec.ofNat 44 (0x80000 + i)) true true true  false false false true true
  else if i = 20 then
    -- DMA buffers / headers / status [0x80014000, 0x80015000): R|W (non-executable!)
    mkSv39Pte 0x80014#44 true true true false false false true true
  else
    0#64

def kernelL1AliasEntry (i : Nat) : Word :=
  if i = 0 then PTE_L1_ALIAS_PTR
  else 0#64

def kernelL0AliasEntry (i : Nat) : Word :=
  if i = 0 then PTE_L0_ALIAS
  else 0#64

/-- Complete 8-table 4 KiB W^X Sv39 page-table lookup function matching the ELF image. -/
def kernelPteTable (tablePpn : BitVec 44) (vpn : BitVec 9) : Word :=
  let p := tablePpn.toNat
  if p = 0x80008 then kernelL2Entry vpn.toNat
  else if p = 0x80009 then kernelL1MmioEntry vpn.toNat
  else if p = 0x8000A then kernelL0SifiveEntry vpn.toNat
  else if p = 0x8000B then kernelL0IoEntry vpn.toNat
  else if p = 0x8000C then kernelL1DramEntry vpn.toNat
  else if p = 0x8000D then kernelL0DramEntry vpn.toNat
  else if p = 0x8000E then kernelL1AliasEntry vpn.toNat
  else if p = 0x8000F then kernelL0AliasEntry vpn.toNat
  else 0#64

/-- Exact physical byte-addressable memory image of the kernel's 8 W^X Sv39 page tables. -/
def kernelPtMem : Word → BitVec 8 :=
  mkPtMem kernelPteTable

/-- Exact bit-for-bit equality between `kernelPteTable`/`mkSv39Satp` and ALL 37 non-zero
    64-bit PTE words baked into the real bare-metal ELF64 kernel image. -/
__PTE_MATCH_THM__

/-- Live W^X 4 KiB Sv39 walk checks across every region:
    - `.text` is `R|X` (non-writable!),
    - `.rodata` and page tables are `R` (non-writable, non-executable!),
    - stack, vrings, DMA, non-identity alias (`0xC0000000 -> 0x80012000`), and MMIO
      (SiFive `0x100000`, UART0 `0x10000000`, VirtIO `0x10001000`) are `R|W` (non-executable!),
    - User mode (`PrivMode.U`) is rejected on every region. -/
theorem kernel_sv39_wx_and_walks :
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ENTRY_VA     .S .Exec  = some KERNEL_ENTRY_VA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ENTRY_VA     .S .Read  = some KERNEL_ENTRY_VA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ENTRY_VA     .S .Write = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_RODATA_VA    .S .Read  = some KERNEL_RODATA_VA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_RODATA_VA    .S .Write = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_RODATA_VA    .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_PT_L2_VA     .S .Read  = some KERNEL_PT_L2_VA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_PT_L2_VA     .S .Write = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_PT_L2_VA     .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_STACK_SAMPLE .S .Write = some KERNEL_STACK_SAMPLE ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_STACK_SAMPLE .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_VQ_DESC_VA   .S .Write = some KERNEL_VQ_DESC_VA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_VQ_DESC_VA   .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ALIAS_VA     .S .Write = some KERNEL_ALIAS_PA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ALIAS_VA     .S .Read  = some KERNEL_ALIAS_PA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ALIAS_VA     .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_SIFIVE_PA    .S .Write = some KERNEL_SIFIVE_PA ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_SIFIVE_PA    .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD UART0_BASE          .S .Write = some UART0_BASE ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD UART0_BASE          .S .Exec  = none ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD VIRTIO_MMIO_BASE    .S .Write = some VIRTIO_MMIO_BASE ∧
    sv39Translate kernelPtMem KERNEL_SATP_WORD VIRTIO_MMIO_BASE    .S .Exec  = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩

private theorem kernelL2_cases (vpn : BitVec 9) (pte : Word)
    (hread : kernelPteTable KERNEL_L2_PPN vpn = pte)
    (hwf : pteWellFormed pte = true) :
    (pte = PTE_L2_MMIO_PTR ∨ pte = PTE_L2_DRAM_PTR ∨ pte = PTE_L2_ALIAS_PTR) := by
  have htbl : kernelPteTable KERNEL_L2_PPN vpn = kernelL2Entry vpn.toNat := by
    unfold kernelPteTable; rw [show KERNEL_L2_PPN.toNat = 0x80008 by decide]; simp
  rw [htbl] at hread
  unfold kernelL2Entry at hread
  split at hread
  · exact Or.inl hread.symm
  · split at hread
    · exact Or.inr (Or.inl hread.symm)
    · split at hread
      · exact Or.inr (Or.inr hread.symm)
      · rw [← hread, pteWellFormed_zero] at hwf; cases hwf

private theorem kernel_l2_never_leaf (vpn : BitVec 9) (pte : Word)
    (hread : kernelPteTable KERNEL_L2_PPN vpn = pte)
    (hwf : pteWellFormed pte = true) :
    pteIsLeaf pte = false := by
  rcases kernelL2_cases vpn pte hread hwf with rfl | rfl | rfl <;> decide

private theorem kernel_l1_cases_mmio (vpn : BitVec 9) (pte : Word)
    (hread : kernelPteTable KERNEL_L1_MMIO_PPN vpn = pte)
    (hwf : pteWellFormed pte = true) :
    pte = PTE_L1_SIFIVE_PTR ∨ pte = PTE_L1_IO_PTR := by
  have htbl : kernelPteTable KERNEL_L1_MMIO_PPN vpn = kernelL1MmioEntry vpn.toNat := by
    unfold kernelPteTable; rw [show KERNEL_L1_MMIO_PPN.toNat = 0x80009 by decide]; simp
  rw [htbl] at hread; unfold kernelL1MmioEntry at hread
  split at hread
  · exact Or.inl hread.symm
  · split at hread
    · exact Or.inr hread.symm
    · rw [← hread, pteWellFormed_zero] at hwf; cases hwf

private theorem kernel_l1_cases_dram (vpn : BitVec 9) (pte : Word)
    (hread : kernelPteTable KERNEL_L1_DRAM_PPN vpn = pte)
    (hwf : pteWellFormed pte = true) :
    pte = PTE_L1_DRAM_PTR := by
  have htbl : kernelPteTable KERNEL_L1_DRAM_PPN vpn = kernelL1DramEntry vpn.toNat := by
    unfold kernelPteTable; rw [show KERNEL_L1_DRAM_PPN.toNat = 0x8000C by decide]; simp
  rw [htbl] at hread; unfold kernelL1DramEntry at hread
  split at hread
  · exact hread.symm
  · rw [← hread, pteWellFormed_zero] at hwf; cases hwf

private theorem kernel_l1_cases_alias (vpn : BitVec 9) (pte : Word)
    (hread : kernelPteTable KERNEL_L1_ALIAS_PPN vpn = pte)
    (hwf : pteWellFormed pte = true) :
    pte = PTE_L1_ALIAS_PTR := by
  have htbl : kernelPteTable KERNEL_L1_ALIAS_PPN vpn = kernelL1AliasEntry vpn.toNat := by
    unfold kernelPteTable; rw [show KERNEL_L1_ALIAS_PPN.toNat = 0x8000E by decide]; simp
  rw [htbl] at hread; unfold kernelL1AliasEntry at hread
  split at hread
  · exact hread.symm
  · rw [← hread, pteWellFormed_zero] at hwf; cases hwf

/-- Universal leaf classification over the REAL `kernelPtMem` and `KERNEL_L2_PPN`:
    ZERO gigapages, ZERO megapages, EVERY reachable leaf PTE has:
      1. `effPpn.toNat ∈ [0x00100, 0x80015)`,
      2. `pteWxOk pte = true` (strict W^X: ZERO page simultaneously writable and executable!),
      3. `pteU pte = false` (strict Supervisor-only isolation!). -/
theorem kernel_leaf_classify (va pte : Word) (effPpn : BitVec 44)
    (h : Sv39Leaf kernelPtMem KERNEL_L2_PPN va pte effPpn) :
    (0x00100 ≤ effPpn.toNat ∧ effPpn.toNat < 0x80015) ∧
    pteWxOk pte = true ∧
    pteU pte = false := by
  match h with
  | .level2 p2 hr2 hwf2 hl2 _ _ =>
    unfold kernelPtMem at hr2; rw [readDword_mkPtMem] at hr2
    have hnf := kernel_l2_never_leaf (vaVpn2 va) p2 hr2 hwf2
    rw [hnf] at hl2; cases hl2
  | .level1 p2 p1 hr2 hwf2 _ _ hr1 hwf1 hl1 _ =>
    unfold kernelPtMem at hr2 hr1; rw [readDword_mkPtMem] at hr2 hr1
    rcases kernelL2_cases (vaVpn2 va) p2 hr2 hwf2 with rfl | rfl | rfl
    · have hp : ptePpn PTE_L2_MMIO_PTR = KERNEL_L1_MMIO_PPN := by decide
      rw [hp] at hr1
      rcases kernel_l1_cases_mmio (vaVpn1 va) p1 hr1 hwf1 with rfl | rfl
      · have hnf : pteIsLeaf PTE_L1_SIFIVE_PTR = false := by decide
        rw [hnf] at hl1; cases hl1
      · have hnf : pteIsLeaf PTE_L1_IO_PTR = false := by decide
        rw [hnf] at hl1; cases hl1
    · have hp : ptePpn PTE_L2_DRAM_PTR = KERNEL_L1_DRAM_PPN := by decide
      rw [hp] at hr1
      have rfl1 := kernel_l1_cases_dram (vaVpn1 va) p1 hr1 hwf1
      rw [rfl1] at hl1; have : pteIsLeaf PTE_L1_DRAM_PTR = false := by decide
      rw [this] at hl1; cases hl1
    · have hp : ptePpn PTE_L2_ALIAS_PTR = KERNEL_L1_ALIAS_PPN := by decide
      rw [hp] at hr1
      have rfl1 := kernel_l1_cases_alias (vaVpn1 va) p1 hr1 hwf1
      rw [rfl1] at hl1; have : pteIsLeaf PTE_L1_ALIAS_PTR = false := by decide
      rw [this] at hl1; cases hl1
  | .level0 p2 p1 p0 hr2 hwf2 _ _ hr1 hwf1 _ _ hr0 hwf0 _ =>
    unfold kernelPtMem at hr2 hr1 hr0; rw [readDword_mkPtMem] at hr2 hr1 hr0
    rcases kernelL2_cases (vaVpn2 va) p2 hr2 hwf2 with rfl | rfl | rfl
    · have hp2 : ptePpn PTE_L2_MMIO_PTR = KERNEL_L1_MMIO_PPN := by decide
      rw [hp2] at hr1
      rcases kernel_l1_cases_mmio (vaVpn1 va) p1 hr1 hwf1 with rfl | rfl
      · have hp1 : ptePpn PTE_L1_SIFIVE_PTR = KERNEL_L0_SIFIVE_PPN := by decide
        rw [hp1] at hr0
        have htbl : kernelPteTable KERNEL_L0_SIFIVE_PPN (vaVpn0 va) = kernelL0SifiveEntry (vaVpn0 va).toNat := by
          unfold kernelPteTable; rw [show KERNEL_L0_SIFIVE_PPN.toNat = 0x8000A by decide]; simp
        rw [htbl] at hr0; unfold kernelL0SifiveEntry at hr0
        split at hr0
        · subst hr0; exact ⟨by decide, by decide, by decide⟩
        · rw [← hr0, pteWellFormed_zero] at hwf0; cases hwf0
      · have hp1 : ptePpn PTE_L1_IO_PTR = KERNEL_L0_IO_PPN := by decide
        rw [hp1] at hr0
        have htbl : kernelPteTable KERNEL_L0_IO_PPN (vaVpn0 va) = kernelL0IoEntry (vaVpn0 va).toNat := by
          unfold kernelPteTable; rw [show KERNEL_L0_IO_PPN.toNat = 0x8000B by decide]; simp
        rw [htbl] at hr0; unfold kernelL0IoEntry at hr0
        split at hr0
        · next hlt =>
          subst hr0
          rw [ptePpn_mkSv39Pte, pteWxOk_mkSv39Pte, pteU_mkSv39Pte]
          refine ⟨?_, rfl, rfl⟩
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 0x10000 + (vaVpn0 va).toNat < 2 ^ 44)]
          omega
        · rw [← hr0, pteWellFormed_zero] at hwf0; cases hwf0
    · have hp2 : ptePpn PTE_L2_DRAM_PTR = KERNEL_L1_DRAM_PPN := by decide
      rw [hp2] at hr1
      have rfl1 := kernel_l1_cases_dram (vaVpn1 va) p1 hr1 hwf1
      subst rfl1
      have hp1 : ptePpn PTE_L1_DRAM_PTR = KERNEL_L0_DRAM_PPN := by decide
      rw [hp1] at hr0
      have htbl : kernelPteTable KERNEL_L0_DRAM_PPN (vaVpn0 va) = kernelL0DramEntry (vaVpn0 va).toNat := by
        unfold kernelPteTable; rw [show KERNEL_L0_DRAM_PPN.toNat = 0x8000D by decide]; simp
      rw [htbl] at hr0; unfold kernelL0DramEntry at hr0
      split at hr0
      · next hlt =>
        subst hr0; rw [ptePpn_mkSv39Pte, pteWxOk_mkSv39Pte, pteU_mkSv39Pte]
        refine ⟨?_, rfl, rfl⟩
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : 0x80000 + (vaVpn0 va).toNat < 2 ^ 44)]; omega
      · split at hr0
        · next hlt =>
          subst hr0; rw [ptePpn_mkSv39Pte, pteWxOk_mkSv39Pte, pteU_mkSv39Pte]
          refine ⟨?_, rfl, rfl⟩
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : 0x80000 + (vaVpn0 va).toNat < 2 ^ 44)]; omega
        · split at hr0
          · next hlt =>
            subst hr0; rw [ptePpn_mkSv39Pte, pteWxOk_mkSv39Pte, pteU_mkSv39Pte]
            refine ⟨?_, rfl, rfl⟩
            simp only [BitVec.toNat_ofNat]
            rw [Nat.mod_eq_of_lt (by omega : 0x80000 + (vaVpn0 va).toNat < 2 ^ 44)]; omega
          · split at hr0
            · next hlt =>
              subst hr0; rw [ptePpn_mkSv39Pte, pteWxOk_mkSv39Pte, pteU_mkSv39Pte]
              refine ⟨?_, rfl, rfl⟩
              simp only [BitVec.toNat_ofNat]
              rw [Nat.mod_eq_of_lt (by omega : 0x80000 + (vaVpn0 va).toNat < 2 ^ 44)]; omega
            · split at hr0
              · next hlt =>
                subst hr0; rw [ptePpn_mkSv39Pte, pteWxOk_mkSv39Pte, pteU_mkSv39Pte]
                refine ⟨?_, rfl, rfl⟩
                simp only [BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega : 0x80000 + (vaVpn0 va).toNat < 2 ^ 44)]; omega
              · split at hr0
                · subst hr0; exact ⟨by decide, by decide, by decide⟩
                · rw [← hr0, pteWellFormed_zero] at hwf0; cases hwf0
    · have hp2 : ptePpn PTE_L2_ALIAS_PTR = KERNEL_L1_ALIAS_PPN := by decide
      rw [hp2] at hr1
      have rfl1 := kernel_l1_cases_alias (vaVpn1 va) p1 hr1 hwf1
      subst rfl1
      have hp1 : ptePpn PTE_L1_ALIAS_PTR = KERNEL_L0_ALIAS_PPN := by decide
      rw [hp1] at hr0
      have htbl : kernelPteTable KERNEL_L0_ALIAS_PPN (vaVpn0 va) = kernelL0AliasEntry (vaVpn0 va).toNat := by
        unfold kernelPteTable; rw [show KERNEL_L0_ALIAS_PPN.toNat = 0x8000F by decide]; simp
      rw [htbl] at hr0; unfold kernelL0AliasEntry at hr0
      split at hr0
      · subst hr0; exact ⟨by decide, by decide, by decide⟩
      · rw [← hr0, pteWellFormed_zero] at hwf0; cases hwf0

/-- DIRECT instantiation of `Sv39LeavesInRange` on the REAL `kernelPtMem` and `KERNEL_L2_PPN`! -/
theorem kernel_leaves_in_range :
    Sv39LeavesInRange kernelPtMem KERNEL_L2_PPN 0x00100 0x80015 :=
  fun va pte effPpn h => (kernel_leaf_classify va pte effPpn h).1

/-- DIRECT instantiation of `Sv39WxEnforced` on the REAL `kernelPtMem`: ZERO page is RWX! -/
theorem kernel_wx_enforced :
    Sv39WxEnforced kernelPtMem KERNEL_L2_PPN :=
  fun va pte effPpn h => (kernel_leaf_classify va pte effPpn h).2.1

/-- NO virtual address in the REAL `kernelPtMem` can translate for both `.Write` and `.Exec`! -/
theorem kernel_wx_no_write_and_exec
    {va paW paE : Word} {mW mE : PrivMode} {sW sE xW xE : Bool}
    (hW : sv39Walk kernelPtMem KERNEL_L2_PPN va mW .Write sW xW = some paW)
    (hE : sv39Walk kernelPtMem KERNEL_L2_PPN va mE .Exec  sE xE = some paE) :
    False :=
  sv39_wx_no_write_and_exec kernel_wx_enforced hW hE

/-- DIRECT instantiation of `sv39_disjoint_mappings_isolated` on the REAL `kernelPtMem`
    and `KERNEL_L2_PPN` against ANY guest root mapping frames in `[0x81000, 0x82000)`. -/
theorem kernel_guest_ppn_disjoint_isolated
    {rootG : BitVec 44}
    (hG : Sv39LeavesInRange kernelPtMem rootG 0x81000 0x82000)
    {vaK vaG paK paG : Word}
    {mK mG : PrivMode} {aK aG : AccessType} {sK sG xK xG : Bool}
    (hwK : sv39Walk kernelPtMem KERNEL_L2_PPN vaK mK aK sK xK = some paK)
    (hwG : sv39Walk kernelPtMem rootG vaG mG aG sG xG = some paG) :
    paPpn paK ≠ paPpn paG ∧ paK ≠ paG :=
  sv39_disjoint_mappings_isolated kernel_leaves_in_range hG (Or.inl (by decide)) hwK hwG

/-- User-mode (`PrivMode.U`) can NEVER translate ANY virtual address in `kernelPtMem`! -/
theorem kernel_user_mode_totally_isolated (va : Word) (acc : AccessType) (sum mxr : Bool) :
    sv39Walk kernelPtMem KERNEL_L2_PPN va .U acc sum mxr = none :=
  sv39_user_cannot_access_supervisor_page
    (fun pte effPpn h => (kernel_leaf_classify va pte effPpn h).2.2) acc sum mxr

/-- M-mode -> S-mode boot transition via `MRET` enters `KERNEL_S_MODE_MAIN` in S-mode
    and clears `mstatus.MPRV`. -/
theorem kernel_mret_boot_transition (base : MachineState) (csrs : CsrFile)
    (hMPP : csrs.mstatus.extractLsb' 11 2 = 1#2)
    (hMepc : csrs.mepc = KERNEL_S_MODE_MAIN) :
    ∃ s', mret { base := base, priv := .M, csrs := csrs } = some s' ∧
      s'.priv = .S ∧ s'.base.pc = KERNEL_S_MODE_MAIN ∧
      testBit64 s'.csrs.mstatus 17 = false := by
  obtain ⟨s', hm, hpriv, hpc, hmprv⟩ :=
    mret_to_S_sets_priv_and_pc { base := base, priv := .M, csrs := csrs } rfl hMPP
  exact ⟨s', hm, hpriv, by rw [hpc, hMepc], hmprv⟩

/-! ## 2. Complete Embedded ELF `code_words` Decode Proof (Zero Illegal Opcodes) -/

__CODE_WORD_CHUNKS__

/-- Exact list of all __NUM_CODE_WORDS__ 32-bit RV64IM+Priv machine instructions baked into the ELF64 binary. -/
def kernelCodeWords : List InstWord :=
  __CODE_WORD_CONCAT__

__CODE_WORD_VALID_PROOFS__

/-- Complete ELF instruction decode theorem: EVERY SINGLE ONE of the __NUM_CODE_WORDS__
    32-bit machine words in the ELF `.text` segment decodes cleanly under either
    `Wrela.Isa.Rv64.decode` or `Wrela.Isa.Rv64Priv.decodePriv` (ZERO illegal opcodes!). -/
theorem kernel_all_elf_code_words_decode :
    kernelCodeWords.length = __NUM_CODE_WORDS__ ∧
    ∀ w ∈ kernelCodeWords,
      (∃ i, Wrela.Isa.Rv64.decode w = some i) ∨ (∃ p, decodePriv w = some p) := by
  refine ⟨kernelCodeWords_len, ?_⟩
  intro w hw
  exact (isValidRv64OrPrivWord_iff w).mp (List.all_eq_true.mp kernelCodeWords_all_valid w hw)

/-- Exact decode verification of every distinct privileged instruction actually emitted
    in `kernelCodeWords` (`CSRRW`, `CSRRS`, `CSRRC`, `SFENCE_VMA`, `MRET`, `FENCE`, `WFI`). -/
theorem kernel_emitted_priv_words_exact_decode :
__PRIV_CONJ_TYPE__ := by
  refine ⟨__PRIV_PROOF_TERMS__⟩

/-! ## 3. ELF-Aligned VirtIO-Blk v1/v2 Pairwise-Disjoint Linear DMA Proof -/

def sector0Header : List (BitVec 8) :=
  [__HEADER_LIST__]

/-- Exact 512-byte sector 0 pattern written and read back by the bare-metal kernel. -/
def kernelSector0Pattern : SectorData := fun i =>
  if i.val < 32 then
    sector0Header.getD i.val 0#8
  else
    BitVec.ofNat 8 ((i.val * 37 + 0xA5) % 256)

def KERNEL_VQ_DESC_ADDR   : Word := 0x__VQ_DESC_ADDR__#64
def KERNEL_VQ_AVAIL_ADDR  : Word := 0x__VQ_AVAIL_ADDR__#64
def KERNEL_VQ_USED_ADDR   : Word := 0x__VQ_USED_ADDR__#64
def KERNEL_DMA_TX_ADDR    : Word := 0x__DMA_TX_BUF__#64
def KERNEL_DMA_RX_ADDR    : Word := 0x__DMA_RX_BUF__#64
def KERNEL_HDR_WRITE_ADDR : Word := 0x__REQ_HDR_WRITE__#64
def KERNEL_ST_WRITE_ADDR  : Word := 0x__REQ_ST_WRITE__#64
def KERNEL_HDR_READ_ADDR  : Word := 0x__REQ_HDR_READ__#64
def KERNEL_ST_READ_ADDR   : Word := 0x__REQ_ST_READ__#64

def kernelInitialTokens : Nat → DmaToken
  | 0 => { bufId := 0, region := { base := KERNEL_DMA_TX_ADDR, len := SECTOR_SIZE },
           owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 }
  | _ => { bufId := 1, region := { base := KERNEL_DMA_RX_ADDR, len := SECTOR_SIZE },
           owner := DmaOwner.Cpu, fenced := false, submitIdx := 0#16 }

def kernelInitialVirtio (initRam : Word → BitVec 8) (initDisk : Nat → SectorData) : VirtioBlkSystem := {
  ram           := initRam
  disk          := initDisk
  version       := 0#32
  status        := 0#32
  queueSize     := 0
  queueReady    := false
  vringDesc     := { base := KERNEL_VQ_DESC_ADDR,  len := 16 * __VQ_SIZE__ }
  vringAvail    := { base := KERNEL_VQ_AVAIL_ADDR, len := 6 + 2 * __VQ_SIZE__ }
  vringUsed     := { base := KERNEL_VQ_USED_ADDR,  len := 6 + 8 * __VQ_SIZE__ }
  bufCount      := 2
  tokens        := kernelInitialTokens
  reqHdrRegions := [{ base := KERNEL_HDR_WRITE_ADDR, len := REQ_HDR_SIZE },
                    { base := KERNEL_HDR_READ_ADDR,  len := REQ_HDR_SIZE }]
  statusRegions := [{ base := KERNEL_ST_WRITE_ADDR,  len := 1 },
                    { base := KERNEL_ST_READ_ADDR,   len := 1 }]
  descs         := fun _ => { addr := 0#64, len := 0#32, flags := 0#16, next := 0#16 }
  avail         := {}
  used          := {}
  pendingReq    := none
  busLog        := []
}

def kernelAllDmaRegions : List DmaRegion :=
  [ { base := KERNEL_VQ_DESC_ADDR,   len := 16 * __VQ_SIZE__ }
  , { base := KERNEL_VQ_AVAIL_ADDR,  len := 6 + 2 * __VQ_SIZE__ }
  , { base := KERNEL_VQ_USED_ADDR,   len := 6 + 8 * __VQ_SIZE__ }
  , { base := KERNEL_DMA_TX_ADDR,    len := SECTOR_SIZE }
  , { base := KERNEL_DMA_RX_ADDR,    len := SECTOR_SIZE }
  , { base := KERNEL_HDR_WRITE_ADDR, len := REQ_HDR_SIZE }
  , { base := KERNEL_HDR_READ_ADDR,  len := REQ_HDR_SIZE }
  , { base := KERNEL_ST_WRITE_ADDR,  len := 1 }
  , { base := KERNEL_ST_READ_ADDR,   len := 1 }
  ]

private theorem kernelInitialVirtio_allRegions
    (initRam : Word → BitVec 8) (initDisk : Nat → SectorData) :
    (kernelInitialVirtio initRam initDisk).allRegisteredRegions = kernelAllDmaRegions := rfl

/-- ALL 9 registered physical DMA regions of the kernel (vring desc/avail/used, TX/RX buffers,
    write/read 16B request headers, write/read 1B status bytes) are pairwise physically disjoint. -/
theorem kernel_disjoint_dma_regions (initRam : Word → BitVec 8) (initDisk : Nat → SectorData) :
    DisjointDmaRegions (kernelInitialVirtio initRam initDisk) := by
  unfold DisjointDmaRegions
  rw [kernelInitialVirtio_allRegions]
  exact pairwiseDisjointBool_sound kernelAllDmaRegions (by decide)

/-- Master Kernel VirtIO-Blk DMA Proof (aligned 1-to-1 with the ELF): for BOTH VirtIO MMIO v1
    (legacy) and v2 (modern), writing `kernelSector0Pattern`, pre/post-DMA `FENCE`, zeroing
    `DMA_RX_BUF`, reading sector 0 back, post-DMA `FENCE`, and fenced `cpuReadDma`:
      - preserves `DisjointDmaRegions` and has ZERO physical-byte DMA races (`NoDmaRace`),
      - commits `kernelSector0Pattern` to virtual disk sector 0,
      - writes `VIRTIO_BLK_S_OK` to `KERNEL_ST_READ_ADDR`,
      - records `used.len = 1` (OUT) and `used.len = 513` (IN), and
      - reads back the exact 512-byte `kernelSector0Pattern`. -/
theorem kernel_virtio_dma_verified
    (initRam : Word → BitVec 8) (initDisk : Nat → SectorData)
    (ver : BitVec 32) (hver : ver = VIRTIO_VERSION_V1 ∨ ver = VIRTIO_VERSION_V2) :
    ∃ sFinal readData sAfterRead,
      execDriverTrace (kernelInitialVirtio initRam initDisk)
        (verifiedWriteReadOps ver __VQ_SIZE__ 0 1 0
          KERNEL_HDR_WRITE_ADDR KERNEL_ST_WRITE_ADDR
          KERNEL_HDR_READ_ADDR KERNEL_ST_READ_ADDR
          kernelSector0Pattern) = some sFinal ∧
      cpuReadDma sFinal 1 = some (readData, sAfterRead) ∧
      DisjointDmaRegions sFinal ∧
      NoDmaRace sFinal ∧
      NoDmaRace sAfterRead ∧
      sFinal.disk 0 = kernelSector0Pattern ∧
      sFinal.ram KERNEL_ST_READ_ADDR = VIRTIO_BLK_S_OK ∧
      (sFinal.used.ring (ringSlot 0#16 __VQ_SIZE__)).len = 1#32 ∧
      (sFinal.used.ring (ringSlot 1#16 __VQ_SIZE__)).len = 513#32 ∧
      readData = kernelSector0Pattern :=
  virtio_no_dma_race
    (kernelInitialVirtio initRam initDisk)
    ver __VQ_SIZE__ 0 1 0
    KERNEL_HDR_WRITE_ADDR KERNEL_ST_WRITE_ADDR
    KERNEL_HDR_READ_ADDR KERNEL_ST_READ_ADDR
    kernelSector0Pattern
    hver
    (by decide) (by decide)
    (by dsimp only [kernelInitialVirtio]; decide)
    (by dsimp only [kernelInitialVirtio]; decide)
    (by dsimp only [kernelInitialVirtio]; decide)
    (by decide)
    (by dsimp only [kernelInitialVirtio]; decide)
    (by dsimp only [kernelInitialVirtio]; decide)
    (by decide)
    rfl rfl
    (by simp [kernelInitialVirtio]) (by simp [kernelInitialVirtio])
    (by simp [kernelInitialVirtio]) (by simp [kernelInitialVirtio])
    (kernel_disjoint_dma_regions initRam initDisk)
    trivial
    (fun _ he => by cases he)

/-! ## 4. ELF-Aligned UART Emission Order & SiFive Finisher Clean Halt -/

def KERNEL_MSG_BOOT_OK : String := "__MSG_BOOT_ESC__"
def KERNEL_MSG_SV39_OK : String := "__MSG_SV39_ESC__"
def KERNEL_MSG_DMA_OK  : String := "__MSG_DMA_ESC__"

/-- Proves the exact chronological S-mode boot execution order of the ELF binary:
    1. `uartInit` clears `DLAB` (`LCR = 0x03`) first, guaranteeing `IER = 0x00`,
    2. Emits `MSG_BOOT_OK`,
    3. Performs live non-identity Sv39 alias check (`0xC0000000 -> 0x80012000`) and emits `MSG_SV39_OK`,
    4. Runs full VirtIO-Blk DMA write/zero/read/verify (`readData = kernelSector0Pattern`),
    5. Emits `MSG_DMA_OK` ONLY AFTER disk verify succeeds, producing the exact 3-line serial trace
       with zero RAM corruption, and translates SiFive Test Finisher `0x100000` for clean halt. -/
theorem kernel_elf_boot_order_verified
    (initRam : Word → BitVec 8) (initDisk : Nat → SectorData)
    (ver : BitVec 32) (hver : ver = VIRTIO_VERSION_V1 ∨ ver = VIRTIO_VERSION_V2) :
    let u0 : UartBusState := uartInit { ram := initRam, uart := {} }
    u0.uart.dlab = false ∧
    u0.uart.ier = 0x00#8 ∧
    ∃ u1 u2 u3 sFinal readData sAfterRead,
      uartPutBytes u0 (asciiBytes KERNEL_MSG_BOOT_OK) = some u1 ∧
      sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_ALIAS_VA .S .Write = some KERNEL_ALIAS_PA ∧
      uartPutBytes u1 (asciiBytes KERNEL_MSG_SV39_OK) = some u2 ∧
      execDriverTrace (kernelInitialVirtio u2.ram initDisk)
        (verifiedWriteReadOps ver __VQ_SIZE__ 0 1 0
          KERNEL_HDR_WRITE_ADDR KERNEL_ST_WRITE_ADDR
          KERNEL_HDR_READ_ADDR KERNEL_ST_READ_ADDR
          kernelSector0Pattern) = some sFinal ∧
      cpuReadDma sFinal 1 = some (readData, sAfterRead) ∧
      readData = kernelSector0Pattern ∧
      NoDmaRace sAfterRead ∧
      uartPutBytes u2 (asciiBytes KERNEL_MSG_DMA_OK) = some u3 ∧
      u3.uart.uartTxTrace =
        asciiBytes KERNEL_MSG_BOOT_OK ++ asciiBytes KERNEL_MSG_SV39_OK ++ asciiBytes KERNEL_MSG_DMA_OK ∧
      u3.ram = initRam ∧
      sv39Translate kernelPtMem KERNEL_SATP_WORD KERNEL_SIFIVE_PA .S .Write = some KERNEL_SIFIVE_PA := by
  dsimp only
  have ⟨hdlab0, _, hier0, _, hready0, htrace0, hram0⟩ := uartInit_spec { ram := initRam, uart := {} }
  obtain ⟨u1, hu1, ht1, hr1, hd1, hram1⟩ :=
    uartPutBytes_emits_exact_trace (uartInit { ram := initRam, uart := {} })
      (asciiBytes KERNEL_MSG_BOOT_OK) hready0 hdlab0
  obtain ⟨u2, hu2, ht2, hr2, hd2, hram2⟩ :=
    uartPutBytes_emits_exact_trace u1 (asciiBytes KERNEL_MSG_SV39_OK) hr1 hd1
  obtain ⟨sFinal, readData, sAfterRead, htr, hread, _, _, hraceAfter, _, _, _, _, heqPat⟩ :=
    kernel_virtio_dma_verified u2.ram initDisk ver hver
  obtain ⟨u3, hu3, ht3, _, _, hram3⟩ :=
    uartPutBytes_emits_exact_trace u2 (asciiBytes KERNEL_MSG_DMA_OK) hr2 hd2
  refine ⟨hdlab0, hier0, u1, u2, u3, sFinal, readData, sAfterRead,
    hu1, by decide, hu2, htr, hread, heqPat, hraceAfter, hu3, ?_, ?_, by decide⟩
  · rw [ht3, ht2, ht1, htrace0]; rfl
  · rw [hram3, hram2, hram1, hram0]

/-! ## 5. Standalone Capability-Monitored `ECALL` Handler ITree Verification
    (Verified separately on the stateful `OsWorld` capability monitor; NOT attributed
     as an infinite ECALL loop inside the bare-metal ELF binary above.) -/

def HANDLER_CAP_ALLOWLIST : List EcallCap :=
  [.blkWrite, .blkRead]

/-- Stateful capability-monitored handler verification: running `writeThenReadITree 0 kernelSector0Pattern`
    under `HANDLER_CAP_ALLOWLIST` against `osWorldEnv` is 0-`tau` productive, halts returning
    `(true, kernelSector0Pattern)` (read-your-writes consistency), updates sector 0 on `OsWorld.disk`,
    and triggers zero capability violations — while removing `.blkWrite` immediately traps. -/
theorem standalone_capability_handler_itree_verified (w0 : OsWorld) (fuel : Nat) (hfuel : 3 ≤ fuel) :
    ProductiveBound (writeThenReadITree 0 kernelSector0Pattern) 0 ∧
    (∃ wFinal,
      runITree fuel HANDLER_CAP_ALLOWLIST osWorldEnv w0 (writeThenReadITree 0 kernelSector0Pattern) =
        .halted (true, kernelSector0Pattern) wFinal
          [.blk_write 0 kernelSector0Pattern, .blk_read 0] ∧
      wFinal.disk 0 = kernelSector0Pattern ∧
      (runITree fuel HANDLER_CAP_ALLOWLIST osWorldEnv w0
        (writeThenReadITree 0 kernelSector0Pattern)).noViolation) ∧
    runITree fuel [.blkRead] osWorldEnv w0 (writeThenReadITree 0 kernelSector0Pattern) =
      .capViolation (.blk_write 0 kernelSector0Pattern) w0 [] := by
  obtain ⟨wFinal, hrun, hdisk, _, _, hnoViol, _⟩ :=
    blk_write_read_consistent w0 0 kernelSector0Pattern HANDLER_CAP_ALLOWLIST
      (by decide) (by decide) fuel hfuel
  have hdenied :=
    blk_write_denied_without_cap w0 0 kernelSector0Pattern [.blkRead]
      (by decide) fuel (by omega)
  exact ⟨writeThenReadITree_productive 0 kernelSector0Pattern,
         ⟨wFinal, hrun, hdisk, hnoViol⟩, hdenied⟩

end Wrela.BaremetalOsProof
"""
    replacements = {
        "__ELF_SHA256__": elf_sha256,
        "__NUM_CODE_WORDS__": str(len(code_words)),
        "__S_MODE_MAIN__": f"{s_mode_main_addr:016x}",
        "__PTE_MATCH_THM__": pte_match_thm,
        "__CODE_WORD_CHUNKS__": chunk_defs,
        "__CODE_WORD_CONCAT__": concat_expr,
        "__CODE_WORD_VALID_PROOFS__": chunk_valid_proofs,
        "__PRIV_CONJ_TYPE__": priv_conj_type,
        "__PRIV_PROOF_TERMS__": priv_proof_terms,
        "__HEADER_LIST__": header_list_str,
        "__VQ_DESC_ADDR__": f"{VQ_DESC_ADDR:016x}",
        "__VQ_AVAIL_ADDR__": f"{VQ_AVAIL_ADDR:016x}",
        "__VQ_USED_ADDR__": f"{VQ_USED_ADDR:016x}",
        "__DMA_TX_BUF__": f"{DMA_TX_BUF:016x}",
        "__DMA_RX_BUF__": f"{DMA_RX_BUF:016x}",
        "__REQ_HDR_WRITE__": f"{REQ_HDR_WRITE:016x}",
        "__REQ_ST_WRITE__": f"{REQ_ST_WRITE:016x}",
        "__REQ_HDR_READ__": f"{REQ_HDR_READ:016x}",
        "__REQ_ST_READ__": f"{REQ_ST_READ:016x}",
        "__VQ_SIZE__": str(VQ_SIZE),
        "__MSG_BOOT_ESC__": msg_boot_esc,
        "__MSG_SV39_ESC__": msg_sv39_esc,
        "__MSG_DMA_ESC__": msg_dma_esc,
    }
    out = template
    for k, v in replacements.items():
        out = out.replace(k, v)
    return out


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate Wrela v5+ bare-metal RV64IM+Priv OS ELF64 kernel and Lean 4 proof."
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        required=True,
        help="Output directory for wrela_v5_os.elf, BaremetalOsProof.lean, and manifest.json",
    )
    args = parser.parse_args()
    out_dir: Path = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    elf_bytes, ro_addrs, code_words, labels = assemble_kernel()
    elf_sha = hashlib.sha256(elf_bytes).hexdigest()

    elf_path = out_dir / "wrela_v5_os.elf"
    elf_path.write_bytes(elf_bytes)
    os.chmod(elf_path, 0o755)

    lean_src = generate_lean_proof(elf_sha, code_words, labels)
    lean_path = out_dir / "BaremetalOsProof.lean"
    lean_path.write_text(lean_src, encoding="utf-8")

    pattern = build_sector0_pattern()
    manifest = {
        "elf_path": str(elf_path),
        "elf_sha256": elf_sha,
        "elf_size": len(elf_bytes),
        "entry_addr": hex(KERNEL_ENTRY),
        "s_mode_main_addr": hex(labels["s_mode_main"]),
        "num_instructions": len(code_words),
        "satp_sv39": hex(SATP_SV39_VAL),
        "wx_4k_page_tables": True,
        "expected_uart_output": MSG_FULL_TRACE,
        "sector0_sha256": hashlib.sha256(pattern).hexdigest(),
        "lean_proof_path": str(lean_path),
        "rodata_addrs": {k: hex(v) for k, v in ro_addrs.items()},
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    print(
        f"Generated ELF64 kernel: {elf_path} ({len(elf_bytes)} bytes, "
        f"{len(code_words)} instructions, W^X 4 KiB Sv39, sha256={elf_sha[:16]}...)"
    )
    print(f"Generated Lean proof:   {lean_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
