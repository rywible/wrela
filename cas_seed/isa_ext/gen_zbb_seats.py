#!/usr/bin/env python3
"""Wrela v3 ISA realization generator: Zbb (`cpop` + `ctz`) `seats.wrela` allocator.

Emits a verified RV64IM + Zbb binary for `specs/machines/seats.wrela` using:
  - `cpop` (1-cycle population count to detect full 64-seat bitset)
  - `ctz`  (1-cycle count trailing zeros on `~~~taken` to pick smallest free seat)

Strict 5D Pareto dominance over scalar RV64IM `wrela_compiler.py` `seats`:
  - Scalar RV64IM : alu=26, mem=2, branch=10, mulDiv=0 (total=38, 59 words / 236 bytes)
  - Zbb `seats`   : alu=11, mem=2, branch=5,  mulDiv=0 (total=18, 35 words / 140 bytes)

CLI:
  python3 cas_seed/isa_ext/gen_zbb_seats.py --out <dir> [--spec specs/machines/seats.wrela]
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import sys
from pathlib import Path
from typing import List, Optional, Tuple


# ---------------------------------------------------------------------------
# RV64IM + Zbb bit-exact instruction encoders (match WrelaCore.Isa.Rv64)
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


def SLL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x1, rd, 0x33)
def SRL(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x5, rd, 0x33)
def OR(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x6, rd, 0x33)
def AND(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x7, rd, 0x33)

def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def XORI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x4, rd, 0x13)
def ANDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x7, rd, 0x13)

def LD(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x3, rd, 0x03)
def SD(rs1: int, rs2: int, imm: int) -> int: return enc_s(imm, rs2, rs1, 0x3)

def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def BGEU(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x7)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)

# RV64 Zbb
def CTZ(rd: int, rs1: int) -> int: return enc_i(0x601, rs1, 0x1, rd, 0x13)
def CPOP(rd: int, rs1: int) -> int: return enc_i(0x602, rs1, 0x1, rd, 0x13)


DEFAULT_SEATS_LOWERED = (
    "(WrelaCore.Semantics.WrelaSpec.machine "
    "{ fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }], "
    "invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le "
    "(WrelaCore.Semantics.WExpr.popcount (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64))) "
    "(WrelaCore.Semantics.WExpr.lit 64#64))], "
    "effects := [], "
    "handlers := ["
    "{ cmdId := 0, argCount := 0, requires := [], "
    "pick := some { lo := (WrelaCore.Semantics.WExpr.lit 0#64), hi := (WrelaCore.Semantics.WExpr.lit 64#64), "
    "pred := (WrelaCore.Semantics.WPred.not (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq "
    "(WrelaCore.Semantics.WExpr.bit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) "
    "(WrelaCore.Semantics.WExpr.bvar 0)) (WrelaCore.Semantics.WExpr.lit 1#64))), "
    "tie := WrelaCore.Semantics.TiePolicy.smallest }, "
    "postReqs := [], "
    "updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), "
    "value := (WrelaCore.Semantics.WExpr.setBit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) "
    "(WrelaCore.Semantics.WExpr.bvar 0)) }], "
    "emits := [], reply := (WrelaCore.Semantics.WExpr.bvar 0) }, "
    "{ cmdId := 1, argCount := 1, "
    "requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.scalar 0) "
    "(WrelaCore.Semantics.WExpr.lit 64#64)), "
    "(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq "
    "(WrelaCore.Semantics.WExpr.bit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) "
    "(WrelaCore.Semantics.WExpr.scalar 0)) (WrelaCore.Semantics.WExpr.lit 1#64))], "
    "pick := none, postReqs := [], "
    "updates := [{ fieldIdx := 0, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), "
    "value := (WrelaCore.Semantics.WExpr.clearBit (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) "
    "(WrelaCore.Semantics.WExpr.scalar 0)) }], "
    "emits := [], reply := (WrelaCore.Semantics.WExpr.lit 0#64) }], "
    "maxEffects := 0, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } })"
)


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


def find_wrela_bin(root: Path) -> Optional[Path]:
    for cand in [
        root / "target" / "release" / "wrela",
        root / "target" / "debug" / "wrela",
        Path.home() / "wrela-v3-base" / "target" / "release" / "wrela",
    ]:
        if cand.is_file():
            return cand
    return None


def load_lowered_spec(spec_path: Optional[Path], root: Path) -> str:
    if spec_path is None:
        return DEFAULT_SEATS_LOWERED
    wrela_bin = find_wrela_bin(root)
    if wrela_bin is None:
        return DEFAULT_SEATS_LOWERED
    proc = subprocess.run(
        [str(wrela_bin), "check-spec", str(spec_path), "--json", "--root", str(root)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"wrela check-spec failed:\n{proc.stderr}{proc.stdout}")
    data = json.loads(proc.stdout)
    lowered = data.get("lowered_lean")
    if not lowered:
        raise RuntimeError(f"spec '{spec_path}' did not produce lowered_lean")
    return lowered.strip()


def fmt_words_lean(words: List[int]) -> str:
    return "[" + ", ".join(f"0x{w & 0xFFFFFFFF:08x}#32" for w in words) + "]"


def build_zbb_seats(lowered_lean: str) -> Tuple[List[int], str, str]:
    assert lowered_lean.startswith("(WrelaCore.Semantics.WrelaSpec.machine ") and lowered_lean.endswith(")")
    inner = lowered_lean[len("(WrelaCore.Semantics.WrelaSpec.machine "):-1].strip()

    # 35 words (140 bytes): uses Zbb `cpop` + `ctz` for 1-cycle full check & smallest-free-seat pick!
    words = [
        LD(5, 10, 0),       # 0  (pc+0):   taken = *IN_BASE                  [mem]
        BNE(12, 0, 52),     # 1  (pc+4):   if cmd != 0 goto chk_rel (pc+56, w14) [branch]
        # === reserve (cmd == 0, pc+8) ===
        CPOP(28, 5),        # 2  (pc+8):   pop = cpop(taken)                 [alu]
        ADDI(7, 0, 64),     # 3  (pc+12):  x7 = 64                           [alu]
        BGEU(28, 7, 104),   # 4  (pc+16):  if pop >= 64 goto reject (pc+120, w30) [branch]
        XORI(6, 5, -1),     # 5  (pc+20):  inv = ~~~taken                    [alu]
        CTZ(11, 6),         # 6  (pc+24):  s = ctz(~~~taken) in 1 cycle!     [alu]
        ADDI(28, 0, 1),     # 7  (pc+28):  mask = 1                          [alu]
        SLL(28, 28, 11),    # 8  (pc+32):  mask = 1 << s                     [alu]
        OR(5, 5, 28),       # 9  (pc+36):  taken' = taken | (1 << s)         [alu]
        SD(16, 5, 0),       # 10 (pc+40):  *OUT_BASE = taken'                [mem]
        ADDI(10, 0, 0),     # 11 (pc+44):  status = 0 (ok)                   [alu]
        ADDI(12, 0, 0),     # 12 (pc+48):  effect_count = 0                  [alu]
        JALR(0, 1, 0),      # 13 (pc+52):  ret (reply x11 = s)               [branch]
        # === chk_rel (cmd == 1, pc+56, w14) ===
        ADDI(7, 0, 1),      # 14 (pc+56):  x7 = 1                            [alu]
        BNE(12, 7, 60),     # 15 (pc+60):  if cmd != 1 goto reject (pc+120, w30) [branch]
        ADDI(7, 0, 64),     # 16 (pc+64):  x7 = 64                           [alu]
        BGEU(13, 7, 52),    # 17 (pc+68):  if s >= 64 goto reject (pc+120, w30) [branch]
        SRL(28, 5, 13),     # 18 (pc+72):  bit = taken >> s                  [alu]
        ANDI(28, 28, 1),    # 19 (pc+76):  bit &= 1                          [alu]
        BEQ(28, 0, 40),     # 20 (pc+80):  if bit == 0 goto reject (pc+120, w30) [branch]
        ADDI(28, 0, 1),     # 21 (pc+84):  mask = 1                          [alu]
        SLL(28, 28, 13),    # 22 (pc+88):  mask = 1 << s                     [alu]
        XORI(28, 28, -1),   # 23 (pc+92):  mask = ~(1 << s)                  [alu]
        AND(5, 5, 28),      # 24 (pc+96):  taken' = taken & ~(1 << s)        [alu]
        SD(16, 5, 0),       # 25 (pc+100): *OUT_BASE = taken'                [mem]
        ADDI(10, 0, 0),     # 26 (pc+104): status = 0 (ok)                   [alu]
        ADDI(11, 0, 0),     # 27 (pc+108): reply = 0                         [alu]
        ADDI(12, 0, 0),     # 28 (pc+112): effect_count = 0                  [alu]
        JALR(0, 1, 0),      # 29 (pc+116): ret                               [branch]
        # === reject (pc+120, w30) ===
        SD(16, 5, 0),       # 30 (pc+120): *OUT_BASE = taken                 [mem]
        ADDI(10, 0, 1),     # 31 (pc+124): status = 1 (reject)               [alu]
        ADDI(11, 0, 0),     # 32 (pc+128): reply = 0                         [alu]
        ADDI(12, 0, 0),     # 33 (pc+132): effect_count = 0                  [alu]
        JALR(0, 1, 0),      # 34 (pc+136): ret                               [branch]
    ]

    # Worst-case path across all handlers is release-ok: alu=11, mem=2, branch=5, mulDiv=0 (total=18).
    cost_csv = "0,1,0,0,11,0,1,0,0,2,0,1,0,0,5,0,1,0,0,0"
    cost_lean = (
        "{ alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 11 }, "
        "mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, "
        "branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, "
        "mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }"
    )
    words_lean = fmt_words_lean(words)

    sol = f"""import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def candidateWords : List (BitVec 32) := {words_lean}

def candidateCostBound : WrelaCore.Constitution.CostBound := {cost_lean}

theorem candidate_words_exact : candidateWords = {words_lean} := rfl

theorem candidate_cost_exact : candidateCostBound = {cost_lean} := rfl

private theorem isSeedWord_encode (i : Instr) (hv : i.validEncoding) :
    isSeedWord (encode i) = false := by
  unfold isSeedWord; rw [decode_encode i hv]

private theorem isSeedWord_encodeExt (e : ExtInstr) (h : ∀ r, e ≠ .seed r) :
    isSeedWord (encodeExt e) = false := by
  unfold isSeedWord
  cases decode (encodeExt e) with
  | some _ => rfl
  | none =>
    rw [decodeExt_encodeExt e]
    cases e with
    | seed r => exact absurd rfl (h r)
    | _ => rfl

private theorem candidateWords_noSeed : ∀ w ∈ candidateWords, isSeedWord w = false := by
  intro w hw
  simp only [candidateWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0x00053283#32 : InstWord) = encode (.LD .x5 .x10 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02061a63#32 : InstWord) = encode (.BNE .x12 .x0 52#13) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0x60229e13#32 : InstWord) = encodeExt (.cpop .x28 .x5) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x04000393#32 : InstWord) = encode (.ADDI .x7 .x0 64#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x067e7463#32 : InstWord) = encode (.BGEU .x28 .x7 104#13) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0xfff2c313#32 : InstWord) = encode (.XORI .x6 .x5 4095#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x60131593#32 : InstWord) = encodeExt (.ctz .x11 .x6) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x00100e13#32 : InstWord) = encode (.ADDI .x28 .x0 1#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00be1e33#32 : InstWord) = encode (.SLL .x28 .x28 .x11) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01c2e2b3#32 : InstWord) = encode (.OR .x5 .x5 .x28) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583023#32 : InstWord) = encode (.SD .x16 .x5 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000513#32 : InstWord) = encode (.ADDI .x10 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000613#32 : InstWord) = encode (.ADDI .x12 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00008067#32 : InstWord) = encode (.JALR .x0 .x1 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00100393#32 : InstWord) = encode (.ADDI .x7 .x0 1#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02761e63#32 : InstWord) = encode (.BNE .x12 .x7 60#13) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0x04000393#32 : InstWord) = encode (.ADDI .x7 .x0 64#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0276fa63#32 : InstWord) = encode (.BGEU .x13 .x7 52#13) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0x00d2de33#32 : InstWord) = encode (.SRL .x28 .x5 .x13) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x001e7e13#32 : InstWord) = encode (.ANDI .x28 .x28 1#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x020e0463#32 : InstWord) = encode (.BEQ .x28 .x0 40#13) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0x00100e13#32 : InstWord) = encode (.ADDI .x28 .x0 1#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00de1e33#32 : InstWord) = encode (.SLL .x28 .x28 .x13) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0xfffe4e13#32 : InstWord) = encode (.XORI .x28 .x28 4095#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01c2f2b3#32 : InstWord) = encode (.AND .x5 .x5 .x28) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583023#32 : InstWord) = encode (.SD .x16 .x5 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000513#32 : InstWord) = encode (.ADDI .x10 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000593#32 : InstWord) = encode (.ADDI .x11 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000613#32 : InstWord) = encode (.ADDI .x12 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00008067#32 : InstWord) = encode (.JALR .x0 .x1 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00583023#32 : InstWord) = encode (.SD .x16 .x5 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00100513#32 : InstWord) = encode (.ADDI .x10 .x0 1#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000593#32 : InstWord) = encode (.ADDI .x11 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00000613#32 : InstWord) = encode (.ADDI .x12 .x0 0#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x00008067#32 : InstWord) = encode (.JALR .x0 .x1 0#12) by decide]; exact isSeedWord_encode _ trivial

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_reg_ext {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0)
    (hstep : step s = some ((((s.setReg rd v).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {{s : MachineState}} {{m' : Word → BitVec 8}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem fetch_ext_at (k : Nat) (w : InstWord) (e : ExtInstr)
    (hk : candidateWords[k]? = some w) (hw : encodeExt e = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encodeExt e) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem xori_neg1 (x : Word) : x ^^^ BitVec.signExtend 64 0xfff#12 = ~~~x := by
  have hall : BitVec.signExtend 64 0xfff#12 = BitVec.allOnes 64 := rfl
  rw [hall]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes]
  simp [hi]

private theorem extCpopNatAux_le (w : Word) : ∀ n, extCpopNatAux w n ≤ n
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold extCpopNatAux
    have := extCpopNatAux_le w k
    cases w.getLsbD k <;> simp <;> omega

private theorem extCpopNat_le_64 (w : Word) : extCpopNat w ≤ 64 :=
  extCpopNatAux_le w 64

private theorem extCpop64_toNat (w : Word) : (extCpop64 w).toNat = extCpopNat w := by
  unfold extCpop64
  rw [BitVec.toNat_ofNat]
  have hle := extCpopNat_le_64 w
  exact Nat.mod_eq_of_lt (by omega)

private theorem extCpopNatAux_eq_n_iff (w : Word) (n : Nat) :
    extCpopNatAux w n = n ↔ ∀ k < n, w.getLsbD k = true := by
  induction n with
  | zero =>
    constructor
    · intro _ k hk; omega
    · intro _; rfl
  | succ m ih =>
    simp only [extCpopNatAux]
    have hle := extCpopNatAux_le w m
    constructor
    · intro h k hk
      cases hb : w.getLsbD m with
      | false => rw [hb] at h; simp at h; omega
      | true =>
        rw [hb] at h; simp at h
        by_cases hkm : k = m
        · subst hkm; exact hb
        · exact (ih.mp h) k (by omega)
    · intro hall
      have hm := hall m (by omega)
      rw [hm]; simp
      exact ih.mpr (fun k hk => hall k (by omega))

private theorem extCpopNat_eq_64_iff (w : Word) :
    extCpopNat w = 64 ↔ ∀ k < 64, w.getLsbD k = true :=
  extCpopNatAux_eq_n_iff w 64

private theorem extCtzNatAux_le (w : Word) (i n : Nat) : extCtzNatAux w i n ≤ n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [extCtzNatAux]
    cases w.getLsbD i
    · simp only [Bool.false_eq_true, ↓reduceIte]; have := ih (i + 1); omega
    · simp

private theorem extCtzNat_le_64 (w : Word) : extCtzNat w ≤ 64 :=
  extCtzNatAux_le w 0 64

private theorem extCtz64_toNat (w : Word) : (extCtz64 w).toNat = extCtzNat w := by
  unfold extCtz64
  rw [BitVec.toNat_ofNat]
  have hle := extCtzNat_le_64 w
  exact Nat.mod_eq_of_lt (by omega)

private theorem extCtzNatAux_bit_false (w : Word) (i n : Nat) :
    ∀ d < extCtzNatAux w i n, w.getLsbD (i + d) = false := by
  induction n generalizing i with
  | zero => intro d hd; simp [extCtzNatAux] at hd
  | succ m ih =>
    intro d hd
    simp only [extCtzNatAux] at hd
    cases hb : w.getLsbD i with
    | true => rw [hb] at hd; simp at hd
    | false =>
      rw [hb] at hd; simp at hd
      cases d with
      | zero => simpa using hb
      | succ d' =>
        have h' := ih (i + 1) d' (by omega)
        have hidx : i + (d' + 1) = (i + 1) + d' := by omega
        rw [hidx]; exact h'

private theorem extCtzNatAux_bit_true (w : Word) (i n : Nat)
    (hlt : extCtzNatAux w i n < n) : w.getLsbD (i + extCtzNatAux w i n) = true := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    simp only [extCtzNatAux] at hlt ⊢
    cases hb : w.getLsbD i with
    | true => simp [hb]
    | false =>
      rw [hb] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      have h' := ih (i + 1) (by omega)
      have hidx : i + (1 + extCtzNatAux w (i + 1) m) = (i + 1) + extCtzNatAux w (i + 1) m := by omega
      rw [hidx]; exact h'

private theorem extCtzNat_not_lt_64_of_pop_lt (taken : Word) (hpop : extCpopNat taken < 64) :
    extCtzNat (~~~taken) < 64 := by
  have hle := extCtzNat_le_64 (~~~taken)
  by_cases hlt : extCtzNat (~~~taken) < 64
  · exact hlt
  · exfalso
    have h64 : extCtzNatAux (~~~taken) 0 64 = 64 := by
      have : extCtzNat (~~~taken) = 64 := by omega
      exact this
    have hall : ∀ k < 64, taken.getLsbD k = true := by
      intro k hk
      have hf := extCtzNatAux_bit_false (~~~taken) 0 64 k (by rw [h64]; exact hk)
      simp only [Nat.zero_add, BitVec.getLsbD_not, hk, decide_true, Bool.true_and, Bool.not_eq_false'] at hf
      exact hf
    have hpop64 := (extCpopNat_eq_64_iff taken).mpr hall
    omega

private theorem extCtzNat_not_free (taken : Word) (hlt : extCtzNat (~~~taken) < 64) :
    taken.getLsbD (extCtzNat (~~~taken)) = false := by
  have hlt' : extCtzNatAux (~~~taken) 0 64 < 64 := hlt
  have ht := extCtzNatAux_bit_true (~~~taken) 0 64 hlt'
  simp only [Nat.zero_add, BitVec.getLsbD_not, hlt', decide_true, Bool.true_and, Bool.not_eq_true'] at ht
  exact ht

private theorem extCtzNat_not_smallest (taken : Word) {{j : Nat}} (hj : j < extCtzNat (~~~taken)) :
    taken.getLsbD j = true := by
  have hle := extCtzNat_le_64 (~~~taken)
  have hj64 : j < 64 := by omega
  have hf := extCtzNatAux_bit_false (~~~taken) 0 64 j hj
  simp only [Nat.zero_add, BitVec.getLsbD_not, hj64, decide_true, Bool.true_and, Bool.not_eq_false'] at hf
  exact hf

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

private def specD : MachineSpecDef := {inner}

private theorem seats_domain_one (w : Word) :
    machineDomain specD [w] := by
  refine ⟨rfl, by decide, by decide, fun inv hinv => ?_⟩
  simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hinv; subst hinv
  simp only [specD, evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero]
  exact seats_inv_ok w

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect {lowered_lean} candidateWords candidateCostBound := by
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
      have hcode0  := fetch_at     0  _ (.LD   .x5  .x10 0#12)     rfl rfl (by decide)
      have hcode1  := fetch_at     1  _ (.BNE  .x12 .x0  52#13)    rfl rfl (by decide)
      have hcode2  := fetch_ext_at 2  _ (.cpop .x28 .x5)           rfl rfl (by decide)
      have hcode3  := fetch_at     3  _ (.ADDI .x7  .x0  64#12)    rfl rfl (by decide)
      have hcode4  := fetch_at     4  _ (.BGEU .x28 .x7  104#13)   rfl rfl (by decide)
      have hcode5  := fetch_at     5  _ (.XORI .x6  .x5  0xfff#12) rfl rfl (by decide)
      have hcode6  := fetch_ext_at 6  _ (.ctz  .x11 .x6)           rfl rfl (by decide)
      have hcode7  := fetch_at     7  _ (.ADDI .x28 .x0  1#12)     rfl rfl (by decide)
      have hcode8  := fetch_at     8  _ (.SLL  .x28 .x28 .x11)    rfl rfl (by decide)
      have hcode9  := fetch_at     9  _ (.OR   .x5  .x5  .x28)     rfl rfl (by decide)
      have hcode10 := fetch_at     10 _ (.SD   .x16 .x5  0#12)     rfl rfl (by decide)
      have hcode11 := fetch_at     11 _ (.ADDI .x10 .x0  0#12)     rfl rfl (by decide)
      have hcode12 := fetch_at     12 _ (.ADDI .x12 .x0  0#12)     rfl rfl (by decide)
      have hcode13 := fetch_at     13 _ (.JALR .x0  .x1  0#12)     rfl rfl (by decide)
      have hcode14 := fetch_at     14 _ (.ADDI .x7  .x0  1#12)     rfl rfl (by decide)
      have hcode15 := fetch_at     15 _ (.BNE  .x12 .x7  60#13)    rfl rfl (by decide)
      have hcode16 := fetch_at     16 _ (.ADDI .x7  .x0  64#12)    rfl rfl (by decide)
      have hcode17 := fetch_at     17 _ (.BGEU .x13 .x7  52#13)    rfl rfl (by decide)
      have hcode18 := fetch_at     18 _ (.SRL  .x28 .x5  .x13)     rfl rfl (by decide)
      have hcode19 := fetch_at     19 _ (.ANDI .x28 .x28 1#12)     rfl rfl (by decide)
      have hcode20 := fetch_at     20 _ (.BEQ  .x28 .x0  40#13)    rfl rfl (by decide)
      have hcode21 := fetch_at     21 _ (.ADDI .x28 .x0  1#12)     rfl rfl (by decide)
      have hcode22 := fetch_at     22 _ (.SLL  .x28 .x28 .x13)     rfl rfl (by decide)
      have hcode23 := fetch_at     23 _ (.XORI .x28 .x28 0xfff#12) rfl rfl (by decide)
      have hcode24 := fetch_at     24 _ (.AND  .x5  .x5  .x28)     rfl rfl (by decide)
      have hcode25 := fetch_at     25 _ (.SD   .x16 .x5  0#12)     rfl rfl (by decide)
      have hcode26 := fetch_at     26 _ (.ADDI .x10 .x0  0#12)     rfl rfl (by decide)
      have hcode27 := fetch_at     27 _ (.ADDI .x11 .x0  0#12)     rfl rfl (by decide)
      have hcode28 := fetch_at     28 _ (.ADDI .x12 .x0  0#12)     rfl rfl (by decide)
      have hcode29 := fetch_at     29 _ (.JALR .x0  .x1  0#12)     rfl rfl (by decide)
      have hcode30 := fetch_at     30 _ (.SD   .x16 .x5  0#12)     rfl rfl (by decide)
      have hcode31 := fetch_at     31 _ (.ADDI .x10 .x0  1#12)     rfl rfl (by decide)
      have hcode32 := fetch_at     32 _ (.ADDI .x11 .x0  0#12)     rfl rfl (by decide)
      have hcode33 := fetch_at     33 _ (.ADDI .x12 .x0  0#12)     rfl rfl (by decide)
      have hcode34 := fetch_at     34 _ (.JALR .x0  .x1  0#12)     rfl rfl (by decide)
      have hrej : ∀ (s : MachineState),
          s.code = loadWords CODE_BASE candidateWords →
          s.pc = CODE_BASE + 120#64 →
          s.getReg .x1 = HALT_ADDR → s.getReg .x5 = taken → s.getReg .x16 = OUT_BASE →
          ∃ s', stepN 5 s = some s' ∧ s'.pc = HALT_ADDR ∧
            s'.getReg .x10 = 1#64 ∧ s'.getReg .x11 = 0#64 ∧ s'.getReg .x12 = 0#64 ∧
            readOutWordsAt OUT_BASE s'.mem 1 = [taken] ∧
            s'.cost = s.cost + {{ alu := 3, mem := 1, branch := 1, mulDiv := 0 }} := by
        intro s hsc hpc hx1 hx5 hx16
        obtain ⟨r1, hr1, hr1_pc', hr1_code', hr1_mem', hr1_cost, hr1_reg⟩ :=
          mk_step_mem (step_SD s .x16 .x5 0#12 (by rw [hsc, hpc]; exact hcode30) (by rw [hx16]; rfl))
        have hr1_pc : r1.pc = CODE_BASE + 124#64 := by rw [hr1_pc', hpc]; rfl
        have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hsc]
        obtain ⟨r2, hr2, hr2_pc', hr2_code', hr2_mem', hr2_cost, hr2_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r1 .x10 .x0 1#12 (by rw [hr1_code, hr1_pc]; exact hcode31))
        have hr2_pc : r2.pc = CODE_BASE + 128#64 := by rw [hr2_pc', hr1_pc]; rfl
        have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
        obtain ⟨r3, hr3, hr3_pc', hr3_code', hr3_mem', hr3_cost, hr3_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r2 .x11 .x0 0#12 (by rw [hr2_code, hr2_pc]; exact hcode32))
        have hr3_pc : r3.pc = CODE_BASE + 132#64 := by rw [hr3_pc', hr2_pc]; rfl
        have hr3_code : r3.code = loadWords CODE_BASE candidateWords := by rw [hr3_code', hr2_code]
        obtain ⟨r4, hr4, hr4_pc', hr4_code', hr4_mem', hr4_cost, hr4_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r3 .x12 .x0 0#12 (by rw [hr3_code, hr3_pc]; exact hcode33))
        have hr4_pc : r4.pc = CODE_BASE + 136#64 := by rw [hr4_pc', hr3_pc]; rfl
        have hr4_x1 : r4.getReg .x1 = HALT_ADDR := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hx1]
        have hr5_raw := step_JALR r4 .x0 .x1 0#12 (by rw [hr4_code', hr3_code, hr4_pc]; exact hcode34) (by rw [hr4_x1]; rfl)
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
      have hp1_cmd_raw := step_BNE p1 .x12 .x0 52#13 (by rw [hp1_code, hp1_pc]; exact hcode1) (by decide) (fun _ => by rw [hp1_pc]; rfl)
      by_cases hcmd0 : cmd = 0#64
      · -- === reserve (cmd == 0) using Zbb CPOP + CTZ ===
        have hcmd0_n : cmd.toNat = 0 := by rw [hcmd0]; rfl
        have hne0 : (p1.getReg .x12 != p1.getReg .x0) = false := by rw [hp1_x12, hcmd0]; rfl
        rw [hne0] at hp1_cmd_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hp1_cmd_raw
        obtain ⟨p2, hp1_cmd, hp2_pc', hp2_code', _, hp2_cost, hp2_reg⟩ := mk_step_pc hp1_cmd_raw
        have hp2_pc : p2.pc = CODE_BASE + 8#64 := by rw [hp2_pc', hp1_pc]; rfl
        have hp2_code : p2.code = loadWords CODE_BASE candidateWords := by rw [hp2_code', hp1_code]
        obtain ⟨p3, hp2, hp3_pc', hp3_code', _, hp3_cost, hp3_reg⟩ :=
          mk_step_reg_ext (by decide) (step_CPOP p2 .x28 .x5 (by rw [hp2_code, hp2_pc]; exact hcode2))
        have hp3_pc : p3.pc = CODE_BASE + 12#64 := by rw [hp3_pc', hp2_pc]; rfl
        have hp3_code : p3.code = loadWords CODE_BASE candidateWords := by rw [hp3_code', hp2_code]
        have hp3_x28 : p3.getReg .x28 = extCpop64 taken := by rw [hp3_reg]; simp [hp2_reg, hp1_x5]
        obtain ⟨p4, hp3, hp4_pc', hp4_code', _, hp4_cost, hp4_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI p3 .x7 .x0 64#12 (by rw [hp3_code, hp3_pc]; exact hcode3))
        have hp4_pc : p4.pc = CODE_BASE + 16#64 := by rw [hp4_pc', hp3_pc]; rfl
        have hp4_code : p4.code = loadWords CODE_BASE candidateWords := by rw [hp4_code', hp3_code]
        have hp4_x7 : p4.getReg .x7 = 64#64 := by rw [hp4_reg]; rfl
        have hp4_x28 : p4.getReg .x28 = extCpop64 taken := by simp [hp4_reg, hp3_x28]
        have hult_pop : BitVec.ult (p4.getReg .x28) (p4.getReg .x7) = decide (extCpopNat taken < 64) := by
          rw [hp4_x28, hp4_x7]; unfold BitVec.ult; rw [extCpop64_toNat]; rfl
        have hp4_raw := step_BGEU p4 .x28 .x7 104#13 (by rw [hp4_code, hp4_pc]; exact hcode4) (by decide) (fun _ => by rw [hp4_pc]; rfl)
        by_cases hpop_lt : extCpopNat taken < 64
        · -- Free seat exists: find smallest free seat in 1 cycle with `ctz`!
          rw [hult_pop, decide_eq_true hpop_lt] at hp4_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp4_raw
          obtain ⟨c1, hp4, hc1_pc', hc1_code', _, hc1_cost, hc1_reg⟩ := mk_step_pc hp4_raw
          have hc1_pc : c1.pc = CODE_BASE + 20#64 := by rw [hc1_pc', hp4_pc]; rfl
          have hc1_code : c1.code = loadWords CODE_BASE candidateWords := by rw [hc1_code', hp4_code]
          obtain ⟨c2, hc1, hc2_pc', hc2_code', _, hc2_cost, hc2_reg⟩ :=
            mk_step_reg (by decide) (step_XORI c1 .x6 .x5 0xfff#12 (by rw [hc1_code, hc1_pc]; exact hcode5))
          have hc2_pc : c2.pc = CODE_BASE + 24#64 := by rw [hc2_pc', hc1_pc]; rfl
          have hc2_code : c2.code = loadWords CODE_BASE candidateWords := by rw [hc2_code', hc1_code]
          have hc2_x6 : c2.getReg .x6 = ~~~taken := by
            rw [hc2_reg]; simp only [↓reduceIte]
            have h1_x5 : c1.getReg .x5 = taken := by simp [hc1_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x5]
            rw [h1_x5]; exact xori_neg1 taken
          obtain ⟨c3, hc2, hc3_pc', hc3_code', _, hc3_cost, hc3_reg⟩ :=
            mk_step_reg_ext (by decide) (step_CTZ c2 .x11 .x6 (by rw [hc2_code, hc2_pc]; exact hcode6))
          have hc3_pc : c3.pc = CODE_BASE + 28#64 := by rw [hc3_pc', hc2_pc]; rfl
          have hc3_code : c3.code = loadWords CODE_BASE candidateWords := by rw [hc3_code', hc2_code]
          let seat : Nat := extCtzNat (~~~taken)
          have hseat_lt : seat < 64 := extCtzNat_not_lt_64_of_pop_lt taken hpop_lt
          have hseat_free : taken.getLsbD seat = false := extCtzNat_not_free taken hseat_lt
          have hseat_min : ∀ j < seat, taken.getLsbD j = true := fun j hj => extCtzNat_not_smallest taken hj
          have hc3_x11 : c3.getReg .x11 = BitVec.ofNat 64 seat := by
            rw [hc3_reg]; simp only [↓reduceIte, hc2_x6]; rfl
          obtain ⟨c4, hc3, hc4_pc', hc4_code', _, hc4_cost, hc4_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI c3 .x28 .x0 1#12 (by rw [hc3_code, hc3_pc]; exact hcode7))
          have hc4_pc : c4.pc = CODE_BASE + 32#64 := by rw [hc4_pc', hc3_pc]; rfl
          have hc4_code : c4.code = loadWords CODE_BASE candidateWords := by rw [hc4_code', hc3_code]
          obtain ⟨c5, hc4, hc5_pc', hc5_code', _, hc5_cost, hc5_reg⟩ :=
            mk_step_reg (by decide) (step_SLL c4 .x28 .x28 .x11 (by rw [hc4_code, hc4_pc]; exact hcode8))
          have hc5_pc : c5.pc = CODE_BASE + 36#64 := by rw [hc5_pc', hc4_pc]; rfl
          have hc5_code : c5.code = loadWords CODE_BASE candidateWords := by rw [hc5_code', hc4_code]
          obtain ⟨c6, hc5, hc6_pc', hc6_code', _, hc6_cost, hc6_reg⟩ :=
            mk_step_reg (by decide) (step_OR c5 .x5 .x5 .x28 (by rw [hc5_code, hc5_pc]; exact hcode9))
          have hc6_pc : c6.pc = CODE_BASE + 40#64 := by rw [hc6_pc', hc5_pc]; rfl
          have hc6_code : c6.code = loadWords CODE_BASE candidateWords := by rw [hc6_code', hc5_code]
          have hc6_x16 : c6.getReg .x16 = OUT_BASE := by
            simp [hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x16]
          have hc6_x5 : c6.getReg .x5 = taken ||| (1#64 <<< seat) := by
            rw [hc6_reg]; simp only [↓reduceIte]
            have h5_x5 : c5.getReg .x5 = taken := by
              simp [hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x5]
            have h4_x28 : c4.getReg .x28 = 1#64 := by rw [hc4_reg]; rfl
            have h4_x11 : c4.getReg .x11 = BitVec.ofNat 64 seat := by simp [hc4_reg, hc3_x11]
            have h5_x28 : c5.getReg .x28 = 1#64 <<< seat := by
              rw [hc5_reg]; simp only [↓reduceIte, h4_x28, h4_x11]
              have hmod : (BitVec.ofNat 64 seat).toNat % 64 = seat := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod]
            rw [h5_x5, h5_x28]
          obtain ⟨c7, hc6, hc7_pc', hc7_code', hc7_mem', hc7_cost, hc7_reg⟩ :=
            mk_step_mem (step_SD c6 .x16 .x5 0#12 (by rw [hc6_code, hc6_pc]; exact hcode10) (by rw [hc6_x16]; rfl))
          have hc7_pc : c7.pc = CODE_BASE + 44#64 := by rw [hc7_pc', hc6_pc]; rfl
          have hc7_code : c7.code = loadWords CODE_BASE candidateWords := by rw [hc7_code', hc6_code]
          obtain ⟨c8, hc7, hc8_pc', hc8_code', hc8_mem', hc8_cost, hc8_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI c7 .x10 .x0 0#12 (by rw [hc7_code, hc7_pc]; exact hcode11))
          have hc8_pc : c8.pc = CODE_BASE + 48#64 := by rw [hc8_pc', hc7_pc]; rfl
          have hc8_code : c8.code = loadWords CODE_BASE candidateWords := by rw [hc8_code', hc7_code]
          obtain ⟨c9, hc8, hc9_pc', hc9_code', hc9_mem', hc9_cost, hc9_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI c8 .x12 .x0 0#12 (by rw [hc8_code, hc8_pc]; exact hcode12))
          have hc9_pc : c9.pc = CODE_BASE + 52#64 := by rw [hc9_pc', hc8_pc]; rfl
          have hc9_x1 : c9.getReg .x1 = HALT_ADDR := by
            simp [hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_reg, hc2_reg, hc1_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x1]
          have hc10_raw := step_JALR c9 .x0 .x1 0#12 (by rw [hc9_code', hc8_code, hc9_pc]; exact hcode13) (by rw [hc9_x1]; rfl)
          simp only [MachineState.setReg_x0] at hc10_raw
          obtain ⟨c10, hc9, hc10_pc', _, hc10_mem', hc10_cost, hc10_reg⟩ := mk_step_pc hc10_raw
          have hout_c10 : readOutWordsAt OUT_BASE c10.mem 1 = [taken ||| (1#64 <<< seat)] := by
            change readOutWords c10.mem 1 = [taken ||| (1#64 <<< seat)]
            rw [readOutWords_one, hc10_mem', hc9_mem', hc8_mem', hc7_mem', hc6_x16, hc6_x5]
            have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
            rw [h0, readDword_writeDword_same]
          have hx12_c10 : c10.getReg .x12 = 0#64 := by simp only [hc10_reg, hc9_reg, ↓reduceIte]; rfl
          refine ⟨14, c10,
            (show stepN 14 s0 = some c10 by
              rw [stepN_cons 13 s0 p1 hp0, stepN_cons 12 p1 p2 hp1_cmd, stepN_cons 11 p2 p3 hp2,
                  stepN_cons 10 p3 p4 hp3, stepN_cons 9 p4 c1 hp4, stepN_cons 8 c1 c2 hc1,
                  stepN_cons 7 c2 c3 hc2, stepN_cons 6 c3 c4 hc3, stepN_cons 5 c4 c5 hc4,
                  stepN_cons 4 c5 c6 hc5, stepN_cons 3 c6 c7 hc6, stepN_cons 2 c7 c8 hc7,
                  stepN_cons 1 c8 c9 hc8, stepN_cons 0 c9 c10 hc9, stepN_zero]),
            by rw [hc10_pc', hc9_x1]; rfl, ?_, by rw [hx12_c10]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hout_c10]; exact seats_domain_one _, ?_⟩
          · rw [hc10_cost, hc9_cost, hc8_cost, hc7_cost, hc6_cost, hc5_cost, hc4_cost, hc3_cost, hc2_cost, hc1_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_c10, hx12_c10]
            left
            have hseat_tn : (BitVec.ofNat 64 seat).toNat = seat := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            refine ⟨fun _ h => (by cases h), Nat.le_refl _, BitVec.ofNat 64 seat, ?_, fun _ h => (by cases h),
              by simp only [hc10_reg, hc9_reg, hc8_reg, reduceCtorEq, ↓reduceIte]; rfl, ?_, rfl, ?_⟩
            · refine ⟨⟨Nat.zero_le _, by simp only [evalExpr, hseat_tn]; exact hseat_lt, ?_⟩, ?_⟩
              · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero, hseat_tn, hseat_free, Bool.and_false]
                decide
              · intro k hk ⟨_, _, hkp⟩
                simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero] at hkp
                have hk_tn : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                have hk64 : k < 64 := by omega
                rw [hk_tn, hseat_min k (by omega)] at hkp; simp [hk64] at hkp
            · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, EvalEnv.ofMachine,
                readStateField, fieldOffset, List.getElem?_cons_zero, List.getD_cons_zero, hseat_tn, hseat_lt, ↓reduceIte]; rfl
            · simp only [evalExpr, EvalEnv.ofMachine, List.getD_cons_zero]
              simp [hc10_reg, hc9_reg, hc8_reg, hc7_reg, hc6_reg, hc5_reg, hc4_reg, hc3_x11]
        · -- All 64 seats full (`cpop(taken) = 64`): reject cleanly!
          rw [hult_pop, decide_eq_false hpop_lt] at hp4_raw; simp only [Bool.not_false, ↓reduceIte] at hp4_raw
          obtain ⟨p5, hp4, hp5_pc', hp5_code', _, hp5_cost, hp5_reg⟩ := mk_step_pc hp4_raw
          obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
            hrej p5 (by rw [hp5_code', hp4_code]) (by rw [hp5_pc', hp4_pc]; rfl)
              (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x1])
              (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x5])
              (by simp [hp5_reg, hp4_reg, hp3_reg, hp2_reg, hp1_x16])
          have hpop64 : extCpopNat taken = 64 := by have := extCpopNat_le_64 taken; omega
          have hall_taken : ∀ k < 64, taken.getLsbD k = true := (extCpopNat_eq_64_iff taken).mp hpop64
          refine ⟨5 + 5, s_fin,
            stepN_trans (show stepN 5 s0 = some p5 by rw [stepN_cons 4 s0 p1 hp0, stepN_cons 3 p1 p2 hp1_cmd, stepN_cons 2 p2 p3 hp2, stepN_cons 1 p3 p4 hp3, stepN_cons 0 p4 p5 hp4, stepN_zero]) hrun_rej,
            hfin_pc, ?_, by rw [hfin_x12]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
          · rw [hfin_cost, hp5_cost, hp4_cost, hp3_cost, hp2_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, denoteHandlerStep, standardFrame, machineStateLen,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
            right; refine ⟨?_, rfl⟩
            rintro ⟨_, _, v, ⟨⟨_, hvlt, hpred⟩, _⟩, _⟩
            simp only [evalExpr] at hvlt
            have hv64 : v.toNat < 64 := hvlt
            have hbt := hall_taken v.toNat hv64
            simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, EvalEnv.pushBVar, readStateField, fieldOffset, List.getElem?_cons_zero, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero] at hpred
            have hvt : (BitVec.ofNat 64 v.toNat).toNat = v.toNat := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            rw [hvt] at hpred; simp [hv64, hbt] at hpred
      · -- === release (cmd == 1) or unknown cmd ===
        have hcmd0_n : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd0 (BitVec.eq_of_toNat_eq h.symm))
        have hne0 : (p1.getReg .x12 != p1.getReg .x0) = true := by rw [hp1_x12]; simp [bne_iff_ne, hcmd0]
        rw [hne0] at hp1_cmd_raw; simp only [↓reduceIte] at hp1_cmd_raw
        obtain ⟨r0, hp1_cmd, hr0_pc', hr0_code', _, hr0_cost, hr0_reg⟩ := mk_step_pc hp1_cmd_raw
        have hr0_pc : r0.pc = CODE_BASE + 56#64 := by rw [hr0_pc', hp1_pc]; rfl
        have hr0_code : r0.code = loadWords CODE_BASE candidateWords := by rw [hr0_code', hp1_code]
        obtain ⟨r1, hr14, hr1_pc', hr1_code', _, hr1_cost, hr1_reg⟩ :=
          mk_step_reg (by decide) (step_ADDI r0 .x7 .x0 1#12 (by rw [hr0_code, hr0_pc]; exact hcode14))
        have hr1_pc : r1.pc = CODE_BASE + 60#64 := by rw [hr1_pc', hr0_pc]; rfl
        have hr1_code : r1.code = loadWords CODE_BASE candidateWords := by rw [hr1_code', hr0_code]
        have hr1_x7 : r1.getReg .x7 = 1#64 := by rw [hr1_reg]; rfl
        have hr1_x12 : r1.getReg .x12 = cmd := by simp [hr1_reg, hr0_reg, hp1_x12]
        have hr15_raw := step_BNE r1 .x12 .x7 60#13 (by rw [hr1_code, hr1_pc]; exact hcode15) (by decide) (fun _ => by rw [hr1_pc]; rfl)
        by_cases hcmd1 : cmd = 1#64
        · have hcmd1_n : cmd.toNat = 1 := by rw [hcmd1]; rfl
          have hne1 : (r1.getReg .x12 != r1.getReg .x7) = false := by rw [hr1_x12, hr1_x7, hcmd1]; rfl
          rw [hne1] at hr15_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hr15_raw
          obtain ⟨r2, hr15, hr2_pc', hr2_code', _, hr2_cost, hr2_reg⟩ := mk_step_pc hr15_raw
          have hr2_pc : r2.pc = CODE_BASE + 64#64 := by rw [hr2_pc', hr1_pc]; rfl
          have hr2_code : r2.code = loadWords CODE_BASE candidateWords := by rw [hr2_code', hr1_code]
          obtain ⟨r3, hr16, hr3_pc', hr3_code', _, hr3_cost, hr3_reg⟩ :=
            mk_step_reg (by decide) (step_ADDI r2 .x7 .x0 64#12 (by rw [hr2_code, hr2_pc]; exact hcode16))
          have hr3_pc : r3.pc = CODE_BASE + 68#64 := by rw [hr3_pc', hr2_pc]; rfl
          have hr3_code : r3.code = loadWords CODE_BASE candidateWords := by rw [hr3_code', hr2_code]
          have hr3_x7 : r3.getReg .x7 = 64#64 := by rw [hr3_reg]; rfl
          have hr3_x13 : r3.getReg .x13 = a0 := by simp [hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x13]
          have hult_a0 : BitVec.ult (r3.getReg .x13) (r3.getReg .x7) = decide (a0.toNat < 64) := by
            rw [hr3_x13, hr3_x7]; unfold BitVec.ult; rfl
          have hr17_raw := step_BGEU r3 .x13 .x7 52#13 (by rw [hr3_code, hr3_pc]; exact hcode17) (by decide) (fun _ => by rw [hr3_pc]; rfl)
          by_cases ha0_lt : a0.toNat < 64
          · rw [hult_a0, decide_eq_true ha0_lt] at hr17_raw; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr17_raw
            obtain ⟨r4, hr17, hr4_pc', hr4_code', _, hr4_cost, hr4_reg⟩ := mk_step_pc hr17_raw
            have hr4_pc : r4.pc = CODE_BASE + 72#64 := by rw [hr4_pc', hr3_pc]; rfl
            have hr4_code : r4.code = loadWords CODE_BASE candidateWords := by rw [hr4_code', hr3_code]
            obtain ⟨r5, hr18, hr5_pc', hr5_code', _, hr5_cost, hr5_reg⟩ :=
              mk_step_reg (by decide) (step_SRL r4 .x28 .x5 .x13 (by rw [hr4_code, hr4_pc]; exact hcode18))
            have hr5_pc : r5.pc = CODE_BASE + 76#64 := by rw [hr5_pc', hr4_pc]; rfl
            have hr5_code : r5.code = loadWords CODE_BASE candidateWords := by rw [hr5_code', hr4_code]
            obtain ⟨r6, hr19, hr6_pc', hr6_code', _, hr6_cost, hr6_reg⟩ :=
              mk_step_reg (by decide) (step_ANDI r5 .x28 .x28 1#12 (by rw [hr5_code, hr5_pc]; exact hcode19))
            have hr6_pc : r6.pc = CODE_BASE + 80#64 := by rw [hr6_pc', hr5_pc]; rfl
            have hr6_code : r6.code = loadWords CODE_BASE candidateWords := by rw [hr6_code', hr5_code]
            have ha0_mod : a0.toNat % 64 = a0.toNat := Nat.mod_eq_of_lt ha0_lt
            have hr6_x28 : r6.getReg .x28 = (taken >>> a0.toNat) &&& BitVec.signExtend 64 1#12 := by
              have hr4_x5 : r4.getReg .x5 = taken := by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5]
              have hr4_x13 : r4.getReg .x13 = a0 := by rw [hr4_reg]; exact hr3_x13
              rw [hr6_reg]; simp only [↓reduceIte]; rw [hr5_reg]; simp only [↓reduceIte, hr4_x5, hr4_x13, ha0_mod]; rfl
            have hr20_raw := step_BEQ r6 .x28 .x0 40#13 (by rw [hr6_code, hr6_pc]; exact hcode20) (by decide) (fun _ => by rw [hr6_pc]; rfl)
            cases hbit : taken.getLsbD a0.toNat with
            | false =>
              have hbit_z : (r6.getReg .x28 == r6.getReg .x0) = true := by
                rw [hr6_x28, MachineState.getReg_x0, getLsbD_iff_shr_and_one, hbit]; rfl
              rw [hbit_z] at hr20_raw; simp only [↓reduceIte] at hr20_raw
              obtain ⟨r7, hr20, hr7_pc', hr7_code', _, hr7_cost, hr7_reg⟩ := mk_step_pc hr20_raw
              obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
                hrej r7 (by rw [hr7_code', hr6_code]) (by rw [hr7_pc', hr6_pc]; rfl)
                  (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1])
                  (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5])
                  (by simp [hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16])
              refine ⟨9 + 5, s_fin,
                stepN_trans (show stepN 9 s0 = some r7 by rw [stepN_cons 8 s0 p1 hp0, stepN_cons 7 p1 r0 hp1_cmd, stepN_cons 6 r0 r1 hr14, stepN_cons 5 r1 r2 hr15, stepN_cons 4 r2 r3 hr16, stepN_cons 3 r3 r4 hr17, stepN_cons 2 r4 r5 hr18, stepN_cons 1 r5 r6 hr19, stepN_cons 0 r6 r7 hr20, stepN_zero]) hrun_rej,
                hfin_pc, ?_, by rw [hfin_x12]; decide,
                by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
              · rw [hfin_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, beq_self_eq_true, denoteHandlerStep, standardFrame,
                  machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
                right; refine ⟨?_, rfl⟩
                rintro ⟨hreq, _, _⟩
                have h2 := hreq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero, hbit, Bool.and_false] at h2
                exact absurd h2 (by decide)
            | true =>
              have hbit_nz : (r6.getReg .x28 == r6.getReg .x0) = false := by
                rw [hr6_x28, MachineState.getReg_x0, getLsbD_iff_shr_and_one, hbit]; rfl
              rw [hbit_nz] at hr20_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hr20_raw
              obtain ⟨r7, hr20, hr7_pc', hr7_code', _, hr7_cost, hr7_reg⟩ := mk_step_pc hr20_raw
              have hr7_pc : r7.pc = CODE_BASE + 84#64 := by rw [hr7_pc', hr6_pc]; rfl
              have hr7_code : r7.code = loadWords CODE_BASE candidateWords := by rw [hr7_code', hr6_code]
              obtain ⟨r8, hr21, hr8_pc', hr8_code', _, hr8_cost, hr8_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r7 .x28 .x0 1#12 (by rw [hr7_code, hr7_pc]; exact hcode21))
              have hr8_pc : r8.pc = CODE_BASE + 88#64 := by rw [hr8_pc', hr7_pc]; rfl
              have hr8_code : r8.code = loadWords CODE_BASE candidateWords := by rw [hr8_code', hr7_code]
              obtain ⟨r9, hr22, hr9_pc', hr9_code', _, hr9_cost, hr9_reg⟩ :=
                mk_step_reg (by decide) (step_SLL r8 .x28 .x28 .x13 (by rw [hr8_code, hr8_pc]; exact hcode22))
              have hr9_pc : r9.pc = CODE_BASE + 92#64 := by rw [hr9_pc', hr8_pc]; rfl
              have hr9_code : r9.code = loadWords CODE_BASE candidateWords := by rw [hr9_code', hr8_code]
              obtain ⟨r10, hr23, hr10_pc', hr10_code', _, hr10_cost, hr10_reg⟩ :=
                mk_step_reg (by decide) (step_XORI r9 .x28 .x28 0xfff#12 (by rw [hr9_code, hr9_pc]; exact hcode23))
              have hr10_pc : r10.pc = CODE_BASE + 96#64 := by rw [hr10_pc', hr9_pc]; rfl
              have hr10_code : r10.code = loadWords CODE_BASE candidateWords := by rw [hr10_code', hr9_code]
              obtain ⟨r11, hr24, hr11_pc', hr11_code', _, hr11_cost, hr11_reg⟩ :=
                mk_step_reg (by decide) (step_AND r10 .x5 .x5 .x28 (by rw [hr10_code, hr10_pc]; exact hcode24))
              have hr11_pc : r11.pc = CODE_BASE + 100#64 := by rw [hr11_pc', hr10_pc]; rfl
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
              obtain ⟨r12, hr25, hr12_pc', hr12_code', hr12_mem', hr12_cost, hr12_reg⟩ :=
                mk_step_mem (step_SD r11 .x16 .x5 0#12 (by rw [hr11_code, hr11_pc]; exact hcode25) (by rw [hr11_x16]; rfl))
              have hr12_pc : r12.pc = CODE_BASE + 104#64 := by rw [hr12_pc', hr11_pc]; rfl
              have hr12_code : r12.code = loadWords CODE_BASE candidateWords := by rw [hr12_code', hr11_code]
              obtain ⟨r13, hr26, hr13_pc', hr13_code', hr13_mem', hr13_cost, hr13_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r12 .x10 .x0 0#12 (by rw [hr12_code, hr12_pc]; exact hcode26))
              have hr13_pc : r13.pc = CODE_BASE + 108#64 := by rw [hr13_pc', hr12_pc]; rfl
              have hr13_code : r13.code = loadWords CODE_BASE candidateWords := by rw [hr13_code', hr12_code]
              obtain ⟨r14, hr27, hr14_pc', hr14_code', hr14_mem', hr14_cost, hr14_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r13 .x11 .x0 0#12 (by rw [hr13_code, hr13_pc]; exact hcode27))
              have hr14_pc : r14.pc = CODE_BASE + 112#64 := by rw [hr14_pc', hr13_pc]; rfl
              have hr14_code : r14.code = loadWords CODE_BASE candidateWords := by rw [hr14_code', hr13_code]
              obtain ⟨r15, hr28, hr15_pc', hr15_code', hr15_mem', hr15_cost, hr15_reg⟩ :=
                mk_step_reg (by decide) (step_ADDI r14 .x12 .x0 0#12 (by rw [hr14_code, hr14_pc]; exact hcode28))
              have hr15_pc : r15.pc = CODE_BASE + 116#64 := by rw [hr15_pc', hr14_pc]; rfl
              have hr15_x1 : r15.getReg .x1 = HALT_ADDR := by
                simp [hr15_reg, hr14_reg, hr13_reg, hr12_reg, hr11_reg, hr10_reg, hr9_reg, hr8_reg, hr7_reg, hr6_reg, hr5_reg, hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1]
              have hr29_raw := step_JALR r15 .x0 .x1 0#12 (by rw [hr15_code', hr14_code, hr15_pc]; exact hcode29) (by rw [hr15_x1]; rfl)
              simp only [MachineState.setReg_x0] at hr29_raw
              obtain ⟨r16, hr29, hr16_pc', _, hr16_mem', hr16_cost, hr16_reg⟩ := mk_step_pc hr29_raw
              have hout_r16 : readOutWordsAt OUT_BASE r16.mem 1 = [taken &&& ~~~(1#64 <<< a0.toNat)] := by
                change readOutWords r16.mem 1 = _
                rw [readOutWords_one, hr16_mem', hr15_mem', hr14_mem', hr13_mem', hr12_mem', hr11_x16, hr11_x5]
                have h0 : OUT_BASE + BitVec.signExtend 64 0#12 = OUT_BASE := rfl
                rw [h0, readDword_writeDword_same]
              have hx12_r16 : r16.getReg .x12 = 0#64 := by simp only [hr16_reg, hr15_reg, ↓reduceIte]; rfl
              refine ⟨9 + 9, r16,
                stepN_trans
                  (show stepN 9 s0 = some r7 by rw [stepN_cons 8 s0 p1 hp0, stepN_cons 7 p1 r0 hp1_cmd, stepN_cons 6 r0 r1 hr14, stepN_cons 5 r1 r2 hr15, stepN_cons 4 r2 r3 hr16, stepN_cons 3 r3 r4 hr17, stepN_cons 2 r4 r5 hr18, stepN_cons 1 r5 r6 hr19, stepN_cons 0 r6 r7 hr20, stepN_zero])
                  (by rw [stepN_cons 8 r7 r8 hr21, stepN_cons 7 r8 r9 hr22, stepN_cons 6 r9 r10 hr23, stepN_cons 5 r10 r11 hr24, stepN_cons 4 r11 r12 hr25, stepN_cons 3 r12 r13 hr26, stepN_cons 2 r13 r14 hr27, stepN_cons 1 r14 r15 hr28, stepN_cons 0 r15 r16 hr29, stepN_zero]),
                by rw [hr16_pc', hr15_x1]; rfl, ?_, by rw [hx12_r16]; decide,
                by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hout_r16]; exact seats_domain_one _, ?_⟩
              · rw [hr16_cost, hr15_cost, hr14_cost, hr13_cost, hr12_cost, hr11_cost, hr10_cost, hr9_cost, hr8_cost, hr7_cost, hr6_cost, hr5_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
                refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
              · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, beq_self_eq_true, denoteHandlerStep, standardFrame,
                  machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hout_r16, hx12_r16]
                left
                refine ⟨⟨?_, fun _ h => (by cases h), Nat.le_refl _⟩,
                  by simp only [hr16_reg, hr15_reg, hr14_reg, hr13_reg, reduceCtorEq, ↓reduceIte]; rfl,
                  ?_, rfl, by simp only [hr16_reg, hr15_reg, hr14_reg, reduceCtorEq, ↓reduceIte]; rfl⟩
                · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero]
                    unfold BitVec.ult; exact decide_eq_true ha0_lt
                  · simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, readStateField, fieldOffset, List.getElem?_cons_zero, bv0_toNat, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte, List.getD_cons_zero, ha0_lt, hbit]; rfl
                · simp only [applyUpdates, List.foldl_cons, List.foldl_nil, applySingleUpdate, evalExpr, EvalEnv.ofMachine, readStateField, fieldOffset,
                    List.getElem?_cons_zero, List.getD_cons_zero, ha0_lt, ↓reduceIte]; rfl
          · rw [hult_a0, decide_eq_false ha0_lt] at hr17_raw; simp only [Bool.not_false, ↓reduceIte] at hr17_raw
            obtain ⟨r4, hr17, hr4_pc', hr4_code', _, hr4_cost, hr4_reg⟩ := mk_step_pc hr17_raw
            obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
              hrej r4 (by rw [hr4_code', hr3_code]) (by rw [hr4_pc', hr3_pc]; rfl)
                (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x1])
                (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x5])
                (by simp [hr4_reg, hr3_reg, hr2_reg, hr1_reg, hr0_reg, hp1_x16])
            refine ⟨6 + 5, s_fin,
              stepN_trans (show stepN 6 s0 = some r4 by rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 r0 hp1_cmd, stepN_cons 3 r0 r1 hr14, stepN_cons 2 r1 r2 hr15, stepN_cons 1 r2 r3 hr16, stepN_cons 0 r3 r4 hr17, stepN_zero]) hrun_rej,
              hfin_pc, ?_, by rw [hfin_x12]; decide,
              by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
            · rw [hfin_cost, hr4_cost, hr3_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
            · simp only [specD, denoteMachineValid, lookupHandler, hcmd1_n, List.find?_cons, beq_self_eq_true, denoteHandlerStep, standardFrame,
                machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]
              right; refine ⟨?_, rfl⟩
              rintro ⟨hreq, _, _⟩
              have h1 := hreq _ (List.mem_cons_self ..)
              simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofMachine, List.getD_cons_zero] at h1
              unfold BitVec.ult at h1; exact ha0_lt (of_decide_eq_true h1)
        · have hcmd1_n : (1 == cmd.toNat) = false := beq_false_of_ne (fun h => hcmd1 (BitVec.eq_of_toNat_eq h.symm))
          have hne1 : (r1.getReg .x12 != r1.getReg .x7) = true := by rw [hr1_x12, hr1_x7]; simp [bne_iff_ne, hcmd1]
          rw [hne1] at hr15_raw; simp only [↓reduceIte] at hr15_raw
          obtain ⟨r2, hr15, hr2_pc', hr2_code', _, hr2_cost, hr2_reg⟩ := mk_step_pc hr15_raw
          obtain ⟨s_fin, hrun_rej, hfin_pc, hfin_x10, hfin_x11, hfin_x12, hfin_out, hfin_cost⟩ :=
            hrej r2 (by rw [hr2_code', hr1_code]) (by rw [hr2_pc', hr1_pc]; rfl)
              (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x1])
              (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x5])
              (by simp [hr2_reg, hr1_reg, hr0_reg, hp1_x16])
          refine ⟨4 + 5, s_fin,
            stepN_trans (show stepN 4 s0 = some r2 by rw [stepN_cons 3 s0 p1 hp0, stepN_cons 2 p1 r0 hp1_cmd, stepN_cons 1 r0 r1 hr14, stepN_cons 0 r1 r2 hr15, stepN_zero]) hrun_rej,
            hfin_pc, ?_, by rw [hfin_x12]; decide,
            by change machineDomain specD (readOutWordsAt OUT_BASE _ 1); rw [hfin_out]; exact seats_domain_one taken, ?_⟩
          · rw [hfin_cost, hr2_cost, hr1_cost, hr0_cost, hp1_cost]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [specD, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv, machineStateLen, s0, initMachineState, initMachineStateAtFrame]
          · simp only [specD, denoteMachineValid, lookupHandler, hcmd0_n, hcmd1_n, List.find?_cons, List.find?_nil, standardFrame,
              machineStateLen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hfin_x10, hfin_x11, hfin_x12, hfin_out]; rfl

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget {lowered_lean} candidateCostBound := by
  change WithinBudget (.machine specD) candidateCostBound
  refine ⟨by decide, by decide, ?_⟩
  simp only [specD, CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, machineStateLen, candidateCostBound, ceilDiv]
  decide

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

private theorem seats_reserve_step (k : Nat) (hk : k < 64) :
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

private theorem seats_reach_lowMask (k : Nat) (hk : k ≤ 64) :
    ReachableFromInit specD [seatsLowMask k] := by
  induction k with
  | zero => exact ReachableFromInit.init (seats_domain_one 0#64)
  | succ k ih => exact ReachableFromInit.step (ih (by omega)) (seats_reserve_step k (by omega))

theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous {lowered_lean} := by
  change NonVacuous (.machine specD)
  have hreach0 : ReachableFromInit specD [0#64] := seats_reach_lowMask 0 (by omega)
  have hreach1 : ReachableFromInit specD [1#64] := by
    simpa [seatsLowMask] using seats_reach_lowMask 1 (by omega)
  have hreachFull : ReachableFromInit specD [seatsLowMask 64] := seats_reach_lowMask 64 (Nat.le_refl _)
  let out0 := denoteMachineDetStep specD [0#64] 0#64 0#64 0#64 0#64
  let outR0 := denoteMachineDetStep specD [seatsLowMask 64] 0#64 0#64 0#64 0#64
  let out1 := denoteMachineDetStep specD [1#64] 1#64 0#64 0#64 0#64
  let outR1 := denoteMachineDetStep specD [0#64] 1#64 0#64 0#64 0#64
  have hstep0 := denoteMachineDetStep_valid specD [0#64] 0#64 0#64 0#64 0#64
  have hstepR0 := denoteMachineDetStep_valid specD [seatsLowMask 64] 0#64 0#64 0#64 0#64
  have hstep1 := denoteMachineDetStep_valid specD [1#64] 1#64 0#64 0#64 0#64
  have hstepR1 := denoteMachineDetStep_valid specD [0#64] 1#64 0#64 0#64 0#64
  refine ⟨?_, seats_domain_one 0#64, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, fun h hh => ?_⟩
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨[0#64], 0#64, 0#64, 0#64, out0, seats_domain_one 0#64, hstep0, rfl⟩,
        fun _ => ⟨[seatsLowMask 64], 0#64, 0#64, 0#64, outR0, seats_domain_one _, hstepR0, rfl⟩,
        machineHandler_forbidden_of_accept specD _ [0#64] 0#64 0#64 0#64 out0 (seats_domain_one 0#64) hstep0 rfl⟩
    · exact ⟨⟨[1#64], 0#64, 0#64, 0#64, out1, seats_domain_one 1#64, hstep1, rfl⟩,
        fun _ => ⟨[0#64], 0#64, 0#64, 0#64, outR1, seats_domain_one 0#64, hstepR1, rfl⟩,
        machineHandler_forbidden_of_accept specD _ [1#64] 0#64 0#64 0#64 out1 (seats_domain_one 1#64) hstep1 rfl⟩
  · intro h hh
    simp only [specD, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨⟨[0#64], 0#64, 0#64, 0#64, out0, hreach0, hstep0, rfl, seats_domain_one _, by decide⟩,
        fun _ => ⟨[seatsLowMask 64], 0#64, 0#64, 0#64, outR0, hreachFull, hstepR0, rfl, seats_domain_one _, by decide⟩⟩
    · exact ⟨⟨[1#64], 0#64, 0#64, 0#64, out1, hreach1, hstep1, rfl, seats_domain_one _, by decide⟩,
        fun _ => ⟨[0#64], 0#64, 0#64, 0#64, outR1, hreach0, hstepR1, rfl, seats_domain_one _, by decide⟩⟩
"""
    return words, cost_csv, sol


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate verified RV64 Zbb (cpop+ctz) seats binary + Lean proof")
    ap.add_argument("--out", required=True, type=Path, help="Output directory for prog.bin, cost.txt, Solution.lean")
    ap.add_argument("--spec", type=Path, default=None, help="Optional path to seats.wrela spec")
    args = ap.parse_args()

    root = find_repo_root()
    spec_path = args.spec if args.spec is not None else (root / "specs" / "machines" / "seats.wrela")
    lowered = load_lowered_spec(spec_path if spec_path.is_file() else None, root)
    words, cost_csv, sol = build_zbb_seats(lowered)

    args.out.mkdir(parents=True, exist_ok=True)
    bin_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
    (args.out / "prog.bin").write_bytes(bin_bytes)
    (args.out / "cost.txt").write_text(cost_csv + "\n", encoding="utf-8")
    (args.out / "Solution.lean").write_text(sol, encoding="utf-8")

    print(
        f"Generated Zbb seats realization in {args.out}: "
        f"{len(words)} words ({len(bin_bytes)}B), cost={cost_csv}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
