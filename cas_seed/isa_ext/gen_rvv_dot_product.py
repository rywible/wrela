#!/usr/bin/env python3
"""Wrela ISA realization generator: RVV 1.0 2×64-bit SIMD `dot_product.wrela`.

Emits a verified RV64IM + RVV 1.0 (`VLEN=128, SEW=64, LMUL=1`) binary for
`specs/algorithms/dot_product.wrela` using `vsetvli`, `vle64.v`, `vmul.vv`, `vadd.vv`,
`vmv.v.i`, `vredsum.vs`, and `vmv.x.s`, processing 2×64-bit lanes per iteration.

Strict 4-axis Pareto dominance over scalar RV64IM `wrela_compiler.py` `dot_product`
for ALL `n ∈ [1..512]`:
  - Scalar RV64IM : alu=3n+5,       mem=2n,  branch=n+1,         mulDiv=n
                    (n=1: 8/2/2/1=13;   n=512: 1541/1024/513/512 = 3590)
  - RVV 1.0       : alu=ceil(5n/2)+5, mem=n+1, branch=ceil(n/2)+1, mulDiv=ceil(n/2)
                    (n=1: 8/2/2/1=13;   n=512: 1285/513/257/256  = 2311, -35.6%!)

CLI:
  python3 cas_seed/isa_ext/gen_rvv_dot_product.py --out <dir> [--spec specs/algorithms/dot_product.wrela]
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
# RV64IM + RVV 1.0 bit-exact instruction encoders (match WrelaCore.Isa.Rv64)
# ---------------------------------------------------------------------------

VTYPEI_E64_M1_TUMU = 0x018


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


def _enc_opv(funct6: int, vm: int, vs2: int, vs1: int, funct3: int, vd: int) -> int:
    return (
        ((funct6 & 0x3F) << 26)
        | ((vm & 0x1) << 25)
        | ((vs2 & 0x1F) << 20)
        | ((vs1 & 0x1F) << 15)
        | ((funct3 & 0x7) << 12)
        | ((vd & 0x1F) << 7)
        | 0x57
    )


def _enc_vmem(vm: int, rs1: int, vreg: int, opcode: int) -> int:
    return (
        ((vm & 0x1) << 25)
        | ((rs1 & 0x1F) << 15)
        | (0x7 << 12)
        | ((vreg & 0x1F) << 7)
        | (opcode & 0x7F)
    )


def ADD(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x00, rs2, rs1, 0x0, rd, 0x33)
def SUB(rd: int, rs1: int, rs2: int) -> int: return enc_r(0x20, rs2, rs1, 0x0, rd, 0x33)
def ADDI(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x13)
def SLLI(rd: int, rs1: int, shamt: int) -> int: return enc_i(shamt & 0x3F, rs1, 0x1, rd, 0x13)
def BEQ(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x0)
def BNE(rs1: int, rs2: int, imm: int) -> int: return enc_b(imm, rs2, rs1, 0x1)
def JALR(rd: int, rs1: int, imm: int) -> int: return enc_i(imm, rs1, 0x0, rd, 0x67)

# RVV 1.0
def VSETVLI(rd: int, rs1: int, vtypei: int = VTYPEI_E64_M1_TUMU) -> int:
    return ((vtypei & 0x7FF) << 20) | ((rs1 & 0x1F) << 15) | (0x7 << 12) | ((rd & 0x1F) << 7) | 0x57

def VLE64(vd: int, rs1: int, vm: int = 1) -> int: return _enc_vmem(vm, rs1, vd, 0x07)
def VADD_VV(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _enc_opv(0x00, vm, vs2, vs1, 0x0, vd)
def VMUL_VV(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _enc_opv(0x25, vm, vs2, vs1, 0x2, vd)
def VREDSUM_VS(vd: int, vs2: int, vs1: int, vm: int = 1) -> int: return _enc_opv(0x00, vm, vs2, vs1, 0x2, vd)
def VMV_X_S(rd: int, vs2: int) -> int: return _enc_opv(0x10, 1, vs2, 0, 0x2, rd)
def VMV_V_I(vd: int, simm5: int) -> int: return _enc_opv(0x17, 1, 0, simm5 & 0x1F, 0x3, vd)


DEFAULT_DOT_PRODUCT_LOWERED = (
    "(WrelaCore.Semantics.WrelaSpec.pure "
    "{ arrayBounds := [{ minLen := 1, maxLen := 512 }, { minLen := 1, maxLen := 512 }], "
    "scalarCount := 0, outWords := 1, outIsArray := false, "
    "requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq "
    "(WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WExpr.arrLen 1))], "
    "ensures := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq "
    "(WrelaCore.Semantics.WExpr.outWord 0) "
    "(WrelaCore.Semantics.WExpr.sumRange (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.arrLen 0) "
    "(WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.mul "
    "(WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.bvar 0)) "
    "(WrelaCore.Semantics.WExpr.arrElem 1 (WrelaCore.Semantics.WExpr.bvar 0)))))], "
    "tie := WrelaCore.Semantics.TiePolicy.any, "
    "budget := { linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 } })"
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
        return DEFAULT_DOT_PRODUCT_LOWERED
    wrela_bin = find_wrela_bin(root)
    if wrela_bin is None:
        return DEFAULT_DOT_PRODUCT_LOWERED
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


def build_rvv_dot_product(lowered_lean: str) -> Tuple[List[int], str, str]:
    # 22 words (88 bytes): 2×64-bit RVV 1.0 vector dot product processing 2 lanes/iter!
    words = [
        # Prologue & first chunk (handles n=1, n=2 directly, and first 2 lanes for n>=3):
        SLLI(6, 11, 3),                     # 0  (pc+0):  x6 = 8 * n                       [alu]
        ADD(7, 10, 6),                      # 1  (pc+4):  x7 = ptr_b = IN_BASE + 8 * n     [alu]
        VSETVLI(5, 11, VTYPEI_E64_M1_TUMU), # 2  (pc+8):  vl = min(n, 2), x5 = vl          [alu]
        VLE64(1, 10, 1),                    # 3  (pc+12): v1[0..vl) = a[0..vl)             [mem]
        VLE64(2, 7, 1),                     # 4  (pc+16): v2[0..vl) = b[0..vl)             [mem]
        VMUL_VV(4, 1, 2, 1),                # 5  (pc+20): v4[0..vl) = v1 * v2              [mulDiv]
        SUB(11, 11, 5),                     # 6  (pc+24): rem = n - vl                     [alu]
        BEQ(11, 0, 44),                     # 7  (pc+28): if rem == 0 goto reduce(18,pc+72)[branch]
        # Vector loop (w8, pc+32): rem >= 1; always advances 2 elements (16B) from previous chunk:
        ADDI(10, 10, 16),                   # 8  (pc+32): ptr_a += 16                      [alu]
        ADDI(7, 7, 16),                     # 9  (pc+36): ptr_b += 16                      [alu]
        VSETVLI(5, 11, VTYPEI_E64_M1_TUMU), # 10 (pc+40): vl = min(rem, 2), x5 = vl        [alu]
        VLE64(1, 10, 1),                    # 11 (pc+44): v1[0..vl) = a[k..k+vl)           [mem]
        VLE64(2, 7, 1),                     # 12 (pc+48): v2[0..vl) = b[k..k+vl)           [mem]
        VMUL_VV(3, 1, 2, 1),                # 13 (pc+52): v3[0..vl) = v1 * v2              [mulDiv]
        VADD_VV(4, 4, 3, 1),                # 14 (pc+56): v4[0..vl) += v3[0..vl) (tu!)     [alu]
        SUB(11, 11, 5),                     # 15 (pc+60): rem -= vl                        [alu]
        BNE(11, 0, -32),                    # 16 (pc+64): if rem != 0 goto loop(8,pc+32)   [branch]
        # Restore vl = VLMAX = 2 before reducing both lanes (only reached when n >= 3!):
        VSETVLI(5, 0, VTYPEI_E64_M1_TUMU),  # 17 (pc+68): vl = 2                           [alu]
        # Reduce & return (w18, pc+72):
        VMV_V_I(5, 0),                      # 18 (pc+72): v5[0..vl) = 0                    [alu]
        VREDSUM_VS(4, 4, 5, 1),             # 19 (pc+76): v4[0] = 0 + sum(v4[0..vl))       [alu]
        VMV_X_S(10, 4),                     # 20 (pc+80): x10 = v4[0]                      [alu]
        JALR(0, 1, 0),                      # 21 (pc+84): ret                              [branch]
    ]

    # Exact 4-axis bound dominating scalar (3n+5, 2n, n+1, n) for EVERY n in [1..512]:
    #   alu    = ceilDiv(5*n, 2) + 5
    #   mem    = ceilDiv(1*n, 1) + 1
    #   branch = ceilDiv(1*n, 2) + 1
    #   mulDiv = ceilDiv(1*n, 2) + 0
    cost_csv = "5,2,0,0,5,1,1,0,0,1,1,2,0,0,1,1,2,0,0,0"
    cost_lean = (
        "{ alu := { linNum := 5, linDen := 2, logMul := 0, quadMul := 0, constVal := 5 }, "
        "mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, "
        "branch := { linNum := 1, linDen := 2, logMul := 0, quadMul := 0, constVal := 1 }, "
        "mulDiv := { linNum := 1, linDen := 2, logMul := 0, quadMul := 0, constVal := 0 } }"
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
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0x00359313#32 : InstWord) = encode (.SLLI .x6 .x11 3#6) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x006503b3#32 : InstWord) = encode (.ADD .x7 .x10 .x6) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0185f2d7#32 : InstWord) = encodeExt (.vsetvli .x5 .x11 0x018#11) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x02057087#32 : InstWord) = encodeExt (.vle64 1#5 .x10 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x0203f107#32 : InstWord) = encodeExt (.vle64 2#5 .x7 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x96112257#32 : InstWord) = encodeExt (.vmul_vv 4#5 1#5 2#5 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x405585b3#32 : InstWord) = encode (.SUB .x11 .x11 .x5) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x02058663#32 : InstWord) = encode (.BEQ .x11 .x0 44#13) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0x01050513#32 : InstWord) = encode (.ADDI .x10 .x10 16#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x01038393#32 : InstWord) = encode (.ADDI .x7 .x7 16#12) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0x0185f2d7#32 : InstWord) = encodeExt (.vsetvli .x5 .x11 0x018#11) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x02057087#32 : InstWord) = encodeExt (.vle64 1#5 .x10 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x0203f107#32 : InstWord) = encodeExt (.vle64 2#5 .x7 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x961121d7#32 : InstWord) = encodeExt (.vmul_vv 3#5 1#5 2#5 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x02418257#32 : InstWord) = encodeExt (.vadd_vv 4#5 4#5 3#5 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x405585b3#32 : InstWord) = encode (.SUB .x11 .x11 .x5) by decide]; exact isSeedWord_encode _ trivial
  · rw [show (0xfe0590e3#32 : InstWord) = encode (.BNE .x11 .x0 (BitVec.ofNat 13 (8192 - 32))) by decide]; exact isSeedWord_encode _ rfl
  · rw [show (0x018072d7#32 : InstWord) = encodeExt (.vsetvli .x5 .x0 0x018#11) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x5e0032d7#32 : InstWord) = encodeExt (.vmv_v_i 5#5 0#5) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x0242a257#32 : InstWord) = encodeExt (.vredsum_vs 4#5 4#5 5#5 true) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x42402557#32 : InstWord) = encodeExt (.vmv_x_s .x10 4#5) by decide]; exact isSeedWord_encodeExt _ (fun _ h => by cases h)
  · rw [show (0x00008067#32 : InstWord) = encode (.JALR .x0 .x1 0#12) by decide]; exact isSeedWord_encode _ trivial

private theorem mk_step_reg {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩

private theorem mk_step_reg_ext {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}} {{c : CostVec}}
    (hrd : rd ≠ .x0)
    (hstep : step s = some ((((s.setReg rd v).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩

private theorem mk_step_pc {{s : MachineState}} {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

private theorem mk_step_vsetvli {{s : MachineState}} {{rd : Reg}} {{v pc' : Word}}
    {{vt : BitVec 11}} {{newVl : Nat}} {{c : CostVec}}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((((s.setReg rd v).setVConfig vt newVl false).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) ∧
      (∀ idx, s'.getVReg idx = s.getVReg idx) ∧
      s'.vl = newVl ∧ s'.vtype = vt ∧ s'.vill = false :=
  ⟨_, hstep, rfl, by simp, by simp, by simp,
   fun r => by by_cases h : r = rd <;> simp [h, hrd],
   fun idx => by simp, by simp, by simp, by simp⟩

private theorem mk_step_vreg {{s : MachineState}} {{vd : BitVec 5}} {{val : Word × Word}}
    {{pc' : Word}} {{c : CostVec}}
    (hstep : step s = some ((((s.setVReg vd val).setPC pc').clearLrReservation).addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) ∧
      (∀ idx, s'.getVReg idx = if idx = vd then val else s.getVReg idx) ∧
      s'.vl = s.vl ∧ s'.vtype = s.vtype ∧ s'.vill = s.vill :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl,
   fun idx => by by_cases h : idx = vd <;> simp [h], rfl, rfl, rfl⟩

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem fetch_ext_at (k : Nat) (w : InstWord) (e : ExtInstr)
    (hk : candidateWords[k]? = some w) (hw : encodeExt e = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encodeExt e) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ptr_add8_word (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + 8#64 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have h8 : (8#64 : Word).toNat = 8 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk
  have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, ptr_toNat k hk1, h8, ptr_toNat (k + 1) hk2]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptr_add16 (k : Nat) (hk : k + 2 ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 16#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 2)) := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have h16 : (BitVec.signExtend 64 16#12).toNat = 16 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := by omega
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, ptr_toNat k hk1, h16, ptr_toNat (k + 2) (by unfold MAX_ARRAY_LEN; omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_sub_ofNat (a b : Nat) (hba : b ≤ a) (ha : a ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_ofNat_lt a ha, bv64_toNat_ofNat_lt b (by omega),
      bv64_toNat_ofNat_lt (a - b) (by omega)]
  unfold MAX_ARRAY_LEN at ha
  omega

private theorem bv_add3 (a b c : Word) : (a + c) + b = (a + b) + c := by
  rw [BitVec.add_assoc, BitVec.add_comm c b, ← BitVec.add_assoc]

private theorem bv_add4 (a b c d : Word) : (a + c) + (b + d) = ((a + b) + c) + d := by
  rw [← BitVec.add_assoc, bv_add3 a b c, BitVec.add_assoc, BitVec.add_assoc]

private theorem isCfg_of_fields (s : MachineState)
    (hvill : s.vill = false) (hvt : s.vtype = 0x018#11) (hvl : s.vl ≤ 2) :
    extIsConfiguredE64M1 s = true := by
  unfold extIsConfiguredE64M1
  rw [hvill, hvt]
  have hvalid : extIsValidVTypeE64M1 0x018#11 = true := rfl
  simp [hvalid, hvl]

private theorem read_a_elem (a b : List Word) (k : Nat)
    (hk : k < a.length) (hsum : a.length + b.length ≤ MAX_ARRAY_LEN) :
    readDword (initMemWords IN_BASE (a ++ b)) (IN_BASE + BitVec.ofNat 64 (8 * k)) = a[k]'hk := by
  rw [readDword_initPureMem (a ++ b) k (by simp; omega) (by simp; exact hsum),
      List.getElem_append_left hk]

private theorem read_b_elem (a b : List Word) (k : Nat)
    (hab : a.length = b.length) (hk : k < a.length)
    (hsum : a.length + b.length ≤ MAX_ARRAY_LEN) :
    readDword (initMemWords IN_BASE (a ++ b)) (IN_BASE + BitVec.ofNat 64 (8 * (a.length + k))) =
      b[k]'(by omega) := by
  rw [readDword_initPureMem (a ++ b) (a.length + k) (by simp; omega) (by simp; exact hsum),
      List.getElem_append_right (Nat.le_add_right _ _)]
  simp

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect {lowered_lean} candidateWords candidateCostBound := by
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
          have hcode0  := fetch_at     0  _ (.SLLI .x6 .x11 3#6)            rfl rfl (by decide)
          have hcode1  := fetch_at     1  _ (.ADD  .x7 .x10 .x6)            rfl rfl (by decide)
          have hcode2  := fetch_ext_at 2  _ (.vsetvli .x5 .x11 0x018#11)    rfl rfl (by decide)
          have hcode3  := fetch_ext_at 3  _ (.vle64 1#5 .x10 true)          rfl rfl (by decide)
          have hcode4  := fetch_ext_at 4  _ (.vle64 2#5 .x7 true)           rfl rfl (by decide)
          have hcode5  := fetch_ext_at 5  _ (.vmul_vv 4#5 1#5 2#5 true)     rfl rfl (by decide)
          have hcode6  := fetch_at     6  _ (.SUB  .x11 .x11 .x5)           rfl rfl (by decide)
          have hcode7  := fetch_at     7  _ (.BEQ  .x11 .x0 44#13)          rfl rfl (by decide)
          have hcode8  := fetch_at     8  _ (.ADDI .x10 .x10 16#12)         rfl rfl (by decide)
          have hcode9  := fetch_at     9  _ (.ADDI .x7  .x7  16#12)         rfl rfl (by decide)
          have hcode10 := fetch_ext_at 10 _ (.vsetvli .x5 .x11 0x018#11)    rfl rfl (by decide)
          have hcode11 := fetch_ext_at 11 _ (.vle64 1#5 .x10 true)          rfl rfl (by decide)
          have hcode12 := fetch_ext_at 12 _ (.vle64 2#5 .x7 true)           rfl rfl (by decide)
          have hcode13 := fetch_ext_at 13 _ (.vmul_vv 3#5 1#5 2#5 true)     rfl rfl (by decide)
          have hcode14 := fetch_ext_at 14 _ (.vadd_vv 4#5 4#5 3#5 true)     rfl rfl (by decide)
          have hcode15 := fetch_at     15 _ (.SUB  .x11 .x11 .x5)           rfl rfl (by decide)
          have hcode16 := fetch_at     16 _ (.BNE  .x11 .x0 (BitVec.ofNat 13 (8192 - 32))) rfl rfl (by decide)
          have hcode17 := fetch_ext_at 17 _ (.vsetvli .x5 .x0 0x018#11)     rfl rfl (by decide)
          have hcode18 := fetch_ext_at 18 _ (.vmv_v_i 5#5 0#5)              rfl rfl (by decide)
          have hcode19 := fetch_ext_at 19 _ (.vredsum_vs 4#5 4#5 5#5 true)  rfl rfl (by decide)
          have hcode20 := fetch_ext_at 20 _ (.vmv_x_s .x10 4#5)             rfl rfl (by decide)
          have hcode21 := fetch_at     21 _ (.JALR .x0 .x1 0#12)            rfl rfl (by decide)
          let f : Word → Word := fun v => a.getD v.toNat 0#64 * b.getD v.toNat 0#64
          have hf_at : ∀ (k : Nat) (hk : k < a.length),
              a[k]'hk * b[k]'(by omega) = f (BitVec.ofNat 64 k) := fun k hk => by
            have hbk : k < b.length := by omega
            simp only [f, bv64_toNat_ofNat_lt k (by omega), List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hbk, Option.getD_some]
          -- Epilogue helper from pc+72 (w18) with vl ∈ {{1, 2}}
          have hepi : ∀ (s : MachineState) (r0 r1 : Word),
              s.code = loadWords CODE_BASE candidateWords →
              s.pc = CODE_BASE + 72#64 →
              s.getReg .x1 = HALT_ADDR →
              s.vill = false → s.vtype = 0x018#11 → 1 ≤ s.vl → s.vl ≤ 2 →
              s.getVReg 4#5 = (r0, r1) →
              ∃ sf, stepN 4 s = some sf ∧ sf.pc = HALT_ADDR ∧
                sf.getReg .x10 = (if s.vl = 1 then r0 else r0 + r1) ∧
                sf.cost = s.cost + {{ alu := 3, mem := 0, branch := 1, mulDiv := 0 }} := by
            intro s r0 r1 hsc hpc hx1 hvill hvt hvl1 hvl2 hv4
            have hcfg : extIsConfiguredE64M1 s = true := isCfg_of_fields s hvill hvt hvl2
            obtain ⟨e1, he1, he1_pc', he1_cd', _, he1_c, he1_r, he1_v, he1_vl, he1_vt, he1_vill⟩ :=
              mk_step_vreg (step_VMV_V_I s 5#5 0#5 (by rw [hsc, hpc]; exact hcode18) hcfg)
            have he1_pc : e1.pc = CODE_BASE + 76#64 := by rw [he1_pc', hpc]; rfl
            have he1_cd : e1.code = loadWords CODE_BASE candidateWords := by rw [he1_cd', hsc]
            have he1_cfg : extIsConfiguredE64M1 e1 = true := isCfg_of_fields e1 (by rw [he1_vill, hvill]) (by rw [he1_vt, hvt]) (by rw [he1_vl]; exact hvl2)
            have he1_vr5_1 : (e1.getVReg 5#5).1 = 0#64 := by
              rw [he1_v 5#5]; have h0 : 0 < s.vl := by omega
              simp only [↓reduceIte, h0]; rfl
            have he1_vr4 : e1.getVReg 4#5 = (r0, r1) := by rw [he1_v 4#5]; simp [hv4]
            obtain ⟨e2, he2, he2_pc', he2_cd', _, he2_c, he2_r, he2_v, he2_vl, he2_vt, he2_vill⟩ :=
              mk_step_vreg (step_VREDSUM_VS_unmasked e1 4#5 4#5 5#5 (by rw [he1_cd, he1_pc]; exact hcode19) he1_cfg (by rw [he1_vl]; omega))
            have he2_pc : e2.pc = CODE_BASE + 80#64 := by rw [he2_pc', he1_pc]; rfl
            have he2_cd : e2.code = loadWords CODE_BASE candidateWords := by rw [he2_cd', he1_cd]
            have he2_cfg : extIsConfiguredE64M1 e2 = true := isCfg_of_fields e2 (by rw [he2_vill, he1_vill, hvill]) (by rw [he2_vt, he1_vt, hvt]) (by rw [he2_vl, he1_vl]; exact hvl2)
            have he2_vr4_1 : (e2.getVReg 4#5).1 = (if s.vl = 1 then r0 else r0 + r1) := by
              rw [he2_v 4#5]; simp only [↓reduceIte, he1_vr5_1, he1_vr4, he1_vl]
              have h0 : 0 < s.vl := by omega
              by_cases h1 : s.vl = 1
              · simp [h1]
              · have h2 : 1 < s.vl := by omega
                simp [h1, h0, h2]
            obtain ⟨e3, he3, he3_pc', he3_cd', _, he3_c, he3_r, _, _, _, _⟩ :=
              mk_step_reg_ext (by decide) (step_VMV_X_S e2 .x10 4#5 (by rw [he2_cd, he2_pc]; exact hcode20) he2_cfg)
            have he3_pc : e3.pc = CODE_BASE + 84#64 := by rw [he3_pc', he2_pc]; rfl
            have he3_x1 : e3.getReg .x1 = HALT_ADDR := by simp [he3_r, he2_r, he1_r, hx1]
            have he4_raw := step_JALR e3 .x0 .x1 0#12 (by rw [he3_cd', he2_cd, he3_pc]; exact hcode21) (by rw [he3_x1]; rfl)
            simp only [MachineState.setReg_x0] at he4_raw
            obtain ⟨e4, he4, he4_pc', _, _, he4_c, he4_r, _, _, _, _⟩ := mk_step_pc he4_raw
            refine ⟨e4,
              by rw [stepN_cons 3 s e1 he1, stepN_cons 2 e1 e2 he2, stepN_cons 1 e2 e3 he3, stepN_cons 0 e3 e4 he4, stepN_zero],
              by rw [he4_pc', he3_x1]; rfl,
              by simp only [he4_r, he3_r, ↓reduceIte, he2_vr4_1],
              by rw [he4_c, he3_c, he2_c, he1_c, CostVec.add_assoc, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
          -- Vector loop (w8..w16) by structural induction on `chunks = (rem + 1) / 2`
          have hloop : ∀ (chunks : Nat) (s : MachineState) (k rem : Nat) (acc0 acc1 : Word)
              (_hk2 : 2 ≤ k) (_hsum : k + rem = a.length) (_hrem1 : 1 ≤ rem)
              (_hch : chunks = (rem + 1) / 2),
              s.code = loadWords CODE_BASE candidateWords →
              s.mem = initMemWords IN_BASE (a ++ b) →
              s.pc = CODE_BASE + 32#64 →
              s.getReg .x1 = HALT_ADDR →
              s.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * (k - 2)) →
              s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + (k - 2))) →
              s.getReg .x11 = BitVec.ofNat 64 rem →
              s.getVReg 4#5 = (acc0, acc1) →
              ∃ steps s' r0 r1,
                stepN steps s = some s' ∧
                s'.pc = CODE_BASE + 68#64 ∧
                s'.code = loadWords CODE_BASE candidateWords ∧
                s'.getReg .x1 = HALT_ADDR ∧
                s'.getVReg 4#5 = (r0, r1) ∧
                r0 + r1 = sumRangeAux rem k (acc0 + acc1) f ∧
                s'.cost.le (s.cost + {{ alu := 5 * chunks, mem := 2 * chunks, branch := chunks, mulDiv := chunks }}) := by
            intro chunks; induction chunks with
            | zero => intro _ _ rem _ _ _ _ hrem1 hch; omega
            | succ chunks' ih =>
              intro s k rem acc0 acc1 hk2 hsum hrem1 hch hsc hsm hpc hx1 hx10 hx7 hx11 hv4
              have hk_lt : k < a.length := by omega
              have hkm2_add : k - 2 + 2 = k := by omega
              obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1, hv1, _, _, _⟩ :=
                mk_step_reg (by decide) (step_ADDI s .x10 .x10 16#12 (by rw [hsc, hpc]; exact hcode8))
              have hp1 : s1.pc = CODE_BASE + 36#64 := by rw [hp1', hpc]; rfl
              have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
              have hx10_1 : s1.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) := by
                rw [hr1]; simp only [↓reduceIte, hx10]
                have h := ptr_add16 (k - 2) (by omega)
                rw [hkm2_add] at h; exact h
              obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2, hv2, _, _, _⟩ :=
                mk_step_reg (by decide) (step_ADDI s1 .x7 .x7 16#12 (by rw [hcd1, hp1]; exact hcode9))
              have hp2 : s2.pc = CODE_BASE + 40#64 := by rw [hp2', hp1]; rfl
              have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
              have hx7_2 : s2.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by
                rw [hr2]; simp only [↓reduceIte]; simp only [hr1, reduceCtorEq, ↓reduceIte, hx7]
                have h := ptr_add16 (a.length + (k - 2)) (by omega)
                have hidx : a.length + (k - 2) + 2 = a.length + k := by omega
                rw [hidx] at h; exact h
              have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 rem := by simp [hr2, hr1, hx11]
              let vlNow : Nat := min rem 2
              have hvlNow_eq : min (s2.getReg .x11).toNat 2 = vlNow := by
                rw [hx11_2, bv64_toNat_ofNat_lt rem (by omega)]
              obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3, hv3, hvl3, hvt3, hvill3⟩ :=
                mk_step_vsetvli (by decide)
                  (step_VSETVLI_rs1 s2 .x5 .x11 0x018#11 (by rw [hcd2, hp2]; exact hcode10) rfl (by decide))
              have hp3 : s3.pc = CODE_BASE + 44#64 := by rw [hp3', hp2]; rfl
              have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
              have hvl3' : s3.vl = vlNow := by rw [hvl3, hvlNow_eq]
              have hcfg3 : extIsConfiguredE64M1 s3 = true := isCfg_of_fields s3 hvill3 hvt3 (by rw [hvl3']; omega)
              have hx10_3 : s3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * k) := by simp [hr3, hr2, hx10_1]
              have hx7_3 : s3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by simp [hr3, hx7_2]
              have hsm3 : s3.mem = initMemWords IN_BASE (a ++ b) := by rw [hm3', hm2', hm1', hsm]
              obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4, hv4s, hvl4, hvt4, hvill4⟩ :=
                mk_step_vreg (step_VLE64_unmasked s3 1#5 .x10 (by rw [hcd3, hp3]; exact hcode11) hcfg3
                  (fun _ => by rw [hx10_3]; exact inBase_valid_dword k (by omega))
                  (fun h1lt => by
                    rw [hvl3'] at h1lt
                    have hk1 : k + 1 < a.length := by omega
                    rw [hx10_3, ptr_add8_word k (by omega)]
                    exact inBase_valid_dword (k + 1) (by omega)))
              have hp4 : s4.pc = CODE_BASE + 48#64 := by rw [hp4', hp3]; rfl
              have hcd4 : s4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
              have hcfg4 : extIsConfiguredE64M1 s4 = true := isCfg_of_fields s4 (by rw [hvill4, hvill3]) (by rw [hvt4, hvt3]) (by rw [hvl4, hvl3']; omega)
              have hx7_4 : s4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + k)) := by rw [hr4, hx7_3]
              obtain ⟨s5, hs5, hp5', hcd5', hm5', hco5, hr5, hv5s, hvl5, hvt5, hvill5⟩ :=
                mk_step_vreg (step_VLE64_unmasked s4 2#5 .x7 (by rw [hcd4, hp4]; exact hcode12) hcfg4
                  (fun _ => by rw [hx7_4]; exact inBase_valid_dword (a.length + k) (by omega))
                  (fun h1lt => by
                    rw [hvl4, hvl3'] at h1lt
                    have hidx_lt : a.length + (k + 1) < MAX_ARRAY_LEN := by omega
                    rw [hx7_4, ptr_add8_word (a.length + k) (by omega)]
                    have hassoc : a.length + k + 1 = a.length + (k + 1) := by omega
                    rw [hassoc]; exact inBase_valid_dword (a.length + (k + 1)) hidx_lt))
              have hp5 : s5.pc = CODE_BASE + 52#64 := by rw [hp5', hp4]; rfl
              have hcd5 : s5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
              have hcfg5 : extIsConfiguredE64M1 s5 = true := isCfg_of_fields s5 (by rw [hvill5, hvill4, hvill3]) (by rw [hvt5, hvt4, hvt3]) (by rw [hvl5, hvl4, hvl3']; omega)
              obtain ⟨s6, hs6, hp6', hcd6', hm6', hco6, hr6, hv6s, hvl6, hvt6, hvill6⟩ :=
                mk_step_vreg (step_VMUL_VV_unmasked s5 3#5 1#5 2#5 (by rw [hcd5, hp5]; exact hcode13) hcfg5)
              have hp6 : s6.pc = CODE_BASE + 56#64 := by rw [hp6', hp5]; rfl
              have hcd6 : s6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
              have hcfg6 : extIsConfiguredE64M1 s6 = true := isCfg_of_fields s6 (by rw [hvill6, hvill5, hvill4, hvill3]) (by rw [hvt6, hvt5, hvt4, hvt3]) (by rw [hvl6, hvl5, hvl4, hvl3']; omega)
              obtain ⟨s7, hs7, hp7', hcd7', hm7', hco7, hr7, hv7s, _, _, _⟩ :=
                mk_step_vreg (step_VADD_VV_unmasked s6 4#5 4#5 3#5 (by rw [hcd6, hp6]; exact hcode14) hcfg6)
              have hp7 : s7.pc = CODE_BASE + 60#64 := by rw [hp7', hp6]; rfl
              have hcd7 : s7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
              have hs7_x11 : s7.getReg .x11 = BitVec.ofNat 64 rem := by simp [hr7, hr6, hr5, hr4, hr3, hx11_2]
              have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 vlNow := by simp [hr7, hr6, hr5, hr4, hr3, hvlNow_eq]
              obtain ⟨s8, hs8, hp8', hcd8', hm8', hco8, hr8, hv8s, _, _, _⟩ :=
                mk_step_reg (by decide) (step_SUB s7 .x11 .x11 .x5 (by rw [hcd7, hp7]; exact hcode15))
              have hp8 : s8.pc = CODE_BASE + 64#64 := by rw [hp8', hp7]; rfl
              have hcd8 : s8.code = loadWords CODE_BASE candidateWords := by rw [hcd8', hcd7]
              have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (rem - vlNow) := by
                rw [hr8]; simp only [↓reduceIte, hs7_x11, hs7_x5]
                exact bv64_sub_ofNat rem vlNow (Nat.min_le_left _ _) (by omega)
              obtain ⟨s9, hs9, hp9', hcd9', hm9', hco9, hr9, hv9s, _, _, _⟩ :=
                mk_step_pc (step_BNE s8 .x11 .x0 (BitVec.ofNat 13 (8192 - 32)) (by rw [hcd8, hp8]; exact hcode16)
                  (by decide) (fun _ => by rw [hp8]; rfl))
              have hrun9 : stepN 9 s = some s9 := by
                rw [stepN_cons 8 s s1 hs1, stepN_cons 7 s1 s2 hs2, stepN_cons 6 s2 s3 hs3,
                    stepN_cons 5 s3 s4 hs4, stepN_cons 4 s4 s5 hs5, stepN_cons 3 s5 s6 hs6,
                    stepN_cons 2 s6 s7 hs7, stepN_cons 1 s7 s8 hs8, stepN_cons 0 s8 s9 hs9, stepN_zero]
              have hcost9 : s9.cost = s.cost + {{ alu := 5, mem := 2, branch := 1, mulDiv := 1 }} := by
                rw [hco9, hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]
                simp only [CostVec.add_assoc]; rfl
              -- Compute updated v4 lanes in s9
              have hs6_vr4 : s6.getVReg 4#5 = (acc0, acc1) := by
                rw [hv6s 4#5]; simp only [show (4#5 : BitVec 5) ≠ 3#5 by decide, ↓reduceIte]
                rw [hv5s 4#5]; simp only [show (4#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
                rw [hv4s 4#5]; simp only [show (4#5 : BitVec 5) ≠ 1#5 by decide, ↓reduceIte]
                rw [hv3 4#5, hv2 4#5, hv1 4#5, hv4]
              have hv1_0 : (s5.getVReg 1#5).1 = a[k]'hk_lt := by
                rw [hv5s 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
                rw [hv4s 1#5]; simp only [↓reduceIte, hvl3', show 0 < vlNow by omega, hsm3, hx10_3]
                exact read_a_elem a b k hk_lt hsum_ab
              have hv2_0 : (s5.getVReg 2#5).1 = b[k]'(by omega) := by
                rw [hv5s 2#5]; simp only [↓reduceIte, hvl4, hvl3', show 0 < vlNow by omega, hm4', hsm3, hx7_4]
                exact read_b_elem a b k hab_len hk_lt hsum_ab
              have hv3_0 : (s6.getVReg 3#5).1 = f (BitVec.ofNat 64 k) := by
                rw [hv6s 3#5]; simp only [↓reduceIte, hvl5, hvl4, hvl3', show 0 < vlNow by omega, hv1_0, hv2_0]
                exact hf_at k hk_lt
              have hv4_lane0 : (s9.getVReg 4#5).1 = acc0 + f (BitVec.ofNat 64 k) := by
                rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
                simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', show 0 < vlNow by omega, hs6_vr4, hv3_0]
              cases chunks' with
              | zero =>
                -- Last chunk: rem ∈ {{1, 2}}, rem - vlNow = 0, branch NOT taken!
                have hrem_le2 : rem ≤ 2 := by omega
                have hrem_sub : rem - vlNow = 0 := by omega
                have hne_f : (s8.getReg .x11 != s8.getReg .x0) = false := by
                  rw [hs8_x11, hrem_sub]; rfl
                have hpc_exit : s9.pc = CODE_BASE + 68#64 := by
                  rw [hp9', hne_f]; simp only [Bool.false_eq_true, ↓reduceIte, hp8]; rfl
                by_cases hrem1_eq : rem = 1
                · have hvl_eq1 : vlNow = 1 := by omega
                  have hv4_lane1 : (s9.getVReg 4#5).2 = acc1 := by
                    rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
                    simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', hvl_eq1, Nat.lt_irrefl, ↓reduceIte, hs6_vr4]
                  refine ⟨9, s9, acc0 + f (BitVec.ofNat 64 k), acc1, hrun9, hpc_exit,
                    by rw [hcd9', hcd8], by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                    by exact Prod.ext hv4_lane0 hv4_lane1, ?_, ?_⟩
                  · rw [hrem1_eq]; simp only [sumRangeAux]; exact bv_add3 acc0 acc1 (f (BitVec.ofNat 64 k))
                  · rw [hcost9]; exact CostVec.le_refl _
                · have hrem_eq2 : rem = 2 := by omega
                  have hvl_eq2 : vlNow = 2 := by omega
                  have hk1_lt : k + 1 < a.length := by omega
                  have hv1_1 : (s5.getVReg 1#5).2 = a[k + 1]'hk1_lt := by
                    rw [hv5s 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
                    rw [hv4s 1#5]; simp only [↓reduceIte, hvl3', hvl_eq2, show 1 < 2 by decide, hsm3, hx10_3]
                    rw [ptr_add8_word k (by omega)]; exact read_a_elem a b (k + 1) hk1_lt hsum_ab
                  have hv2_1 : (s5.getVReg 2#5).2 = b[k + 1]'(by omega) := by
                    rw [hv5s 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hm4', hsm3, hx7_4]
                    rw [ptr_add8_word (a.length + k) (by omega), show a.length + k + 1 = a.length + (k + 1) by omega]
                    exact read_b_elem a b (k + 1) hab_len hk1_lt hsum_ab
                  have hv3_1 : (s6.getVReg 3#5).2 = f (BitVec.ofNat 64 (k + 1)) := by
                    rw [hv6s 3#5]; simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hv1_1, hv2_1]
                    exact hf_at (k + 1) hk1_lt
                  have hv4_lane1 : (s9.getVReg 4#5).2 = acc1 + f (BitVec.ofNat 64 (k + 1)) := by
                    rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
                    simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hs6_vr4, hv3_1]
                  refine ⟨9, s9, acc0 + f (BitVec.ofNat 64 k), acc1 + f (BitVec.ofNat 64 (k + 1)), hrun9, hpc_exit,
                    by rw [hcd9', hcd8], by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1],
                    by exact Prod.ext hv4_lane0 hv4_lane1, ?_, ?_⟩
                  · rw [hrem_eq2]; simp only [sumRangeAux]; exact bv_add4 acc0 acc1 (f (BitVec.ofNat 64 k)) (f (BitVec.ofNat 64 (k + 1)))
                  · rw [hcost9]; exact CostVec.le_refl _
              | succ chunks'' =>
                -- Non-final chunk: rem >= 3, vlNow = 2, rem - 2 >= 1, branch TAKEN back to w8!
                have hrem_ge3 : 3 ≤ rem := by omega
                have hvl_eq2 : vlNow = 2 := by omega
                have hk1_lt : k + 1 < a.length := by omega
                have hv1_1 : (s5.getVReg 1#5).2 = a[k + 1]'hk1_lt := by
                  rw [hv5s 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
                  rw [hv4s 1#5]; simp only [↓reduceIte, hvl3', hvl_eq2, show 1 < 2 by decide, hsm3, hx10_3]
                  rw [ptr_add8_word k (by omega)]; exact read_a_elem a b (k + 1) hk1_lt hsum_ab
                have hv2_1 : (s5.getVReg 2#5).2 = b[k + 1]'(by omega) := by
                  rw [hv5s 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hm4', hsm3, hx7_4]
                  rw [ptr_add8_word (a.length + k) (by omega), show a.length + k + 1 = a.length + (k + 1) by omega]
                  exact read_b_elem a b (k + 1) hab_len hk1_lt hsum_ab
                have hv3_1 : (s6.getVReg 3#5).2 = f (BitVec.ofNat 64 (k + 1)) := by
                  rw [hv6s 3#5]; simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hv1_1, hv2_1]
                  exact hf_at (k + 1) hk1_lt
                have hv4_lane1 : (s9.getVReg 4#5).2 = acc1 + f (BitVec.ofNat 64 (k + 1)) := by
                  rw [hv9s 4#5, hv8s 4#5, hv7s 4#5]
                  simp only [↓reduceIte, hvl6, hvl5, hvl4, hvl3', hvl_eq2, show 1 < 2 by decide, hs6_vr4, hv3_1]
                have hne_t : (s8.getReg .x11 != s8.getReg .x0) = true := by
                  rw [hs8_x11, MachineState.getReg_x0, bne_iff_ne]
                  intro hz
                  have hnat := congrArg BitVec.toNat hz
                  rw [bv64_toNat_ofNat_lt (rem - vlNow) (by omega)] at hnat
                  have h0 : (0#64 : Word).toNat = 0 := rfl
                  omega
                have hpc_loop : s9.pc = CODE_BASE + 32#64 := by
                  rw [hp9', hne_t]; simp only [↓reduceIte, hp8]; rfl
                obtain ⟨str, se, r0, r1, hrr, hpe, hce, hx1e, hv4e, hsum_e, hcoe⟩ :=
                  ih s9 (k + 2) (rem - 2) (acc0 + f (BitVec.ofNat 64 k)) (acc1 + f (BitVec.ofNat 64 (k + 1)))
                    (by omega) (by omega) (by omega) (by omega)
                    (by rw [hcd9', hcd8])
                    (by rw [hm9', hm8', hm7', hm6', hm5', hm4', hsm3])
                    hpc_loop
                    (by simp [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, hx1])
                    (by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, reduceCtorEq, ↓reduceIte, hx10_1, Nat.add_sub_cancel])
                    (by simp only [hr9, hr8, hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hx7_2, Nat.add_sub_cancel])
                    (by rw [hr9, hs8_x11, hvl_eq2])
                    (Prod.ext hv4_lane0 hv4_lane1)
                refine ⟨9 + str, se, r0, r1, stepN_trans hrun9 hrr, hpe, hce, hx1e, hv4e, ?_, ?_⟩
                · rw [hsum_e, bv_add4 acc0 acc1 (f (BitVec.ofNat 64 k)) (f (BitVec.ofNat 64 (k + 1)))]
                  have hrem_split : rem = (rem - 2) + 2 := by omega
                  conv => rhs; rw [hrem_split]
                  rfl
                · rw [hcost9] at hcoe
                  obtain ⟨ha, hm, hb, hd⟩ := hcoe
                  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
          -- Prologue & first chunk (w0..w7)
          let s0 := initPureState candidateWords {{ arrays := [a, b], scalars := [] }}
          obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1, _, _, _, _⟩ :=
            mk_step_reg (by decide) (step_SLLI s0 .x6 .x11 3#6 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0))
          have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
          have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
          obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2, _, _, _, _⟩ :=
            mk_step_reg (by decide) (step_ADD p1 .x7 .x10 .x6 (by rw [hcd1, hp1]; exact hcode1))
          have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
          have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
          have hp2_x11 : p2.getReg .x11 = BitVec.ofNat 64 a.length := by
            simp [hr2, hr1, s0, pureMetaArgs]
          have hp2_x10 : p2.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by
            simp [hr2, hr1, s0]
          have hp2_x7 : p2.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by
            rw [hr2]; simp only [↓reduceIte, hr1, reduceCtorEq]
            have hx11 : s0.getReg .x11 = BitVec.ofNat 64 a.length := by simp [s0, pureMetaArgs]
            have hx10 : s0.getReg .x10 = IN_BASE := rfl
            rw [hx10, hx11, Nat.add_zero]
            exact congrArg (IN_BASE + ·) (sll3_mul8 a.length hmax_a)
          let vl0 : Nat := min a.length 2
          have hvl0_eq : min (p2.getReg .x11).toNat 2 = vl0 := by
            rw [hp2_x11, bv64_toNat_ofNat_lt a.length hmax_a]
          obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3, _, hvl3, hvt3, hvill3⟩ :=
            mk_step_vsetvli (by decide)
              (step_VSETVLI_rs1 p2 .x5 .x11 0x018#11 (by rw [hcd2, hp2]; exact hcode2) rfl (by decide))
          have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
          have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
          have hvl3' : p3.vl = vl0 := by rw [hvl3, hvl0_eq]
          have hcfg3 : extIsConfiguredE64M1 p3 = true := isCfg_of_fields p3 hvill3 hvt3 (by rw [hvl3']; omega)
          have hp3_x10 : p3.getReg .x10 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [hr3, hp2_x10]
          have hp3_x7 : p3.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by simp [hr3, hp2_x7]
          have hsm3 : p3.mem = initMemWords IN_BASE (a ++ b) := by rw [hm3', hm2', hm1']; simp [s0]
          obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4, hv4, hvl4, hvt4, hvill4⟩ :=
            mk_step_vreg (step_VLE64_unmasked p3 1#5 .x10 (by rw [hcd3, hp3]; exact hcode3) hcfg3
              (fun _ => by rw [hp3_x10]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega))
              (fun h1lt => by
                rw [hvl3'] at h1lt
                rw [hp3_x10, ptr_add8_word 0 (by unfold MAX_ARRAY_LEN; omega)]
                exact inBase_valid_dword 1 (by unfold MAX_ARRAY_LEN; omega)))
          have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
          have hcd4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
          have hcfg4 : extIsConfiguredE64M1 p4 = true := isCfg_of_fields p4 (by rw [hvill4, hvill3]) (by rw [hvt4, hvt3]) (by rw [hvl4, hvl3']; omega)
          have hp4_x7 : p4.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (a.length + 0)) := by rw [hr4, hp3_x7]
          obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5, hv5, hvl5, hvt5, hvill5⟩ :=
            mk_step_vreg (step_VLE64_unmasked p4 2#5 .x7 (by rw [hcd4, hp4]; exact hcode4) hcfg4
              (fun _ => by rw [hp4_x7]; exact inBase_valid_dword (a.length + 0) (by omega))
              (fun h1lt => by
                rw [hvl4, hvl3'] at h1lt
                rw [hp4_x7, ptr_add8_word (a.length + 0) (by omega)]
                exact inBase_valid_dword (a.length + 1) (by omega)))
          have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
          have hcd5 : p5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
          have hcfg5 : extIsConfiguredE64M1 p5 = true := isCfg_of_fields p5 (by rw [hvill5, hvill4, hvill3]) (by rw [hvt5, hvt4, hvt3]) (by rw [hvl5, hvl4, hvl3']; omega)
          obtain ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6, hv6, hvl6, hvt6, hvill6⟩ :=
            mk_step_vreg (step_VMUL_VV_unmasked p5 4#5 1#5 2#5 (by rw [hcd5, hp5]; exact hcode5) hcfg5)
          have hp6 : p6.pc = CODE_BASE + 24#64 := by rw [hp6', hp5]; rfl
          have hcd6 : p6.code = loadWords CODE_BASE candidateWords := by rw [hcd6', hcd5]
          have hp6_x11 : p6.getReg .x11 = BitVec.ofNat 64 a.length := by simp [hr6, hr5, hr4, hr3, hp2_x11]
          have hp6_x5 : p6.getReg .x5 = BitVec.ofNat 64 vl0 := by simp [hr6, hr5, hr4, hr3, hvl0_eq]
          obtain ⟨p7, hp6s, hp7', hcd7', hm7', hco7, hr7, hv7, hvl7, hvt7, hvill7⟩ :=
            mk_step_reg (by decide) (step_SUB p6 .x11 .x11 .x5 (by rw [hcd6, hp6]; exact hcode6))
          have hp7 : p7.pc = CODE_BASE + 28#64 := by rw [hp7', hp6]; rfl
          have hcd7 : p7.code = loadWords CODE_BASE candidateWords := by rw [hcd7', hcd6]
          have hp7_x11 : p7.getReg .x11 = BitVec.ofNat 64 (a.length - vl0) := by
            rw [hr7]; simp only [↓reduceIte, hp6_x11, hp6_x5]
            exact bv64_sub_ofNat a.length vl0 (Nat.min_le_left _ _) hmax_a
          obtain ⟨p8, hp7s, hp8', hcd8', hm8', hco8, hr8, hv8, hvl8, hvt8, hvill8⟩ :=
            mk_step_pc (step_BEQ p7 .x11 .x0 44#13 (by rw [hcd7, hp7]; exact hcode7) (by decide) (fun _ => by rw [hp7]; rfl))
          have hrun_pro : stepN 8 s0 = some p8 := by
            rw [stepN_cons 7 s0 p1 hp0, stepN_cons 6 p1 p2 hp1s, stepN_cons 5 p2 p3 hp2s,
                stepN_cons 4 p3 p4 hp3s, stepN_cons 3 p4 p5 hp4s, stepN_cons 2 p5 p6 hp5s,
                stepN_cons 1 p6 p7 hp6s, stepN_cons 0 p7 p8 hp7s, stepN_zero]
          have hp8_cost : p8.cost = {{ alu := 4, mem := 2, branch := 1, mulDiv := 1 }} := by
            rw [hco8, hco7, hco6, hco5, hco4, hco3, hco2, hco1]; rfl
          have hp8_x1 : p8.getReg .x1 = HALT_ADDR := by simp [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1, s0]
          have hp5_v1_0 : (p5.getVReg 1#5).1 = a[0]'(by omega) := by
            rw [hv5 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
            rw [hv4 1#5]; simp only [↓reduceIte, hvl3', show 0 < vl0 by omega, hsm3, hp3_x10]
            exact read_a_elem a b 0 (by omega) hsum_ab
          have hp5_vr2_0 : (p5.getVReg 2#5).1 = b[0]'(by omega) := by
            rw [hv5 2#5]; simp only [↓reduceIte, hvl4, hvl3', show 0 < vl0 by omega, hm4', hsm3, hp4_x7]
            exact read_b_elem a b 0 hab_len (by omega) hsum_ab
          have hp8_vr4_0 : (p8.getVReg 4#5).1 = f (BitVec.ofNat 64 0) := by
            rw [hv8 4#5, hv7 4#5, hv6 4#5]
            simp only [↓reduceIte, hvl5, hvl4, hvl3', show 0 < vl0 by omega, hp5_v1_0, hp5_vr2_0]
            exact hf_at 0 (by omega)
          -- Helper to conclude `denotePureValid` from `sf.getReg .x10 = sumRangeAux a.length 0 0#64 f`
          have hsem_of_x10 : ∀ sf : MachineState, sf.getReg .x10 = sumRangeAux a.length 0 0#64 f →
              denotePureValid
                {{ arrayBounds := [{{ minLen := 1, maxLen := 512 }}, {{ minLen := 1, maxLen := 512 }}],
                   scalarCount := 0, outWords := 1, outIsArray := false,
                   requires := [.cmp .eq (.arrLen 0) (.arrLen 1)],
                   ensures := [.cmp .eq (.outWord 0) (.sumRange (.lit 0#64) (.arrLen 0)
                     (.binOp .mul (.arrElem 0 (.bvar 0)) (.arrElem 1 (.bvar 0))))],
                   tie := .any,
                   budget := {{ linNum := 16, linDen := 1, logMul := 0, quadMul := 0, constVal := 24 }} }}
                {{ arrays := [a, b], scalars := [] }} [sf.getReg .x10] := fun sf hx10 => by
            refine ⟨rfl, fun p hp => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
            simp only [evalPred, evalExpr, evalCmp, evalArith, EvalEnv.ofPure, EvalEnv.pushBVar,
              List.getD_cons_zero, List.getD_cons_succ, hx10, bv64_toNat_ofNat_lt a.length hmax_a]
            change (sumRangeAux a.length 0 0#64 f == sumRangeAux (a.length - 0) 0 0#64 f) = true
            simp
          by_cases hle2 : a.length ≤ 2
          · -- Fast path: n = 1 or n = 2 (skips loop directly to reduce at pc+72!)
            have hsub0 : a.length - vl0 = 0 := by omega
            have heq0 : (p7.getReg .x11 == p7.getReg .x0) = true := by rw [hp7_x11, hsub0]; rfl
            have hp8_pc : p8.pc = CODE_BASE + 72#64 := by rw [hp8', heq0]; simp only [↓reduceIte, hp7]; rfl
            have hp8_vl : p8.vl = vl0 := by rw [hvl8, hvl7, hvl6, hvl5, hvl4, hvl3']
            obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi p8 (p8.getVReg 4#5).1 (p8.getVReg 4#5).2
              (by rw [hcd8', hcd7]) hp8_pc hp8_x1
              (by rw [hvill8, hvill7, hvill6, hvill5, hvill4, hvill3])
              (by rw [hvt8, hvt7, hvt6, hvt5, hvt4, hvt3])
              (by rw [hp8_vl]; omega) (by rw [hp8_vl]; omega) rfl
            refine ⟨8 + 4, sf, stepN_trans hrun_pro hre, hpf, ?_, hsem_of_x10 sf ?_⟩
            · rw [hcf, hp8_cost]
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pureInputSize, hab_len, CostBound.eval, AxisBound.eval,
                candidateCostBound, ceilDiv, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] <;> omega
            · rw [hx10f, hp8_vl, hp8_vr4_0]
              by_cases h1 : a.length = 1
              · have hvl1 : vl0 = 1 := by omega
                simp only [hvl1, ↓reduceIte, h1, sumRangeAux, BitVec.zero_add]
              · have h2 : a.length = 2 := by omega
                have hvl2 : vl0 = 2 := by omega
                have hp5_v1_1 : (p5.getVReg 1#5).2 = a[1]'(by omega) := by
                  rw [hv5 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
                  rw [hv4 1#5]; simp only [↓reduceIte, hvl3', hvl2, show 1 < 2 by decide, hsm3, hp3_x10]
                  rw [ptr_add8_word 0 (by unfold MAX_ARRAY_LEN; omega)]; exact read_a_elem a b 1 (by omega) hsum_ab
                have hp5_vr2_1 : (p5.getVReg 2#5).2 = b[1]'(by omega) := by
                  rw [hv5 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl2, show 1 < 2 by decide, hm4', hsm3, hp4_x7]
                  rw [ptr_add8_word (a.length + 0) (by omega), Nat.add_zero]
                  exact read_b_elem a b 1 hab_len (by omega) hsum_ab
                have hp8_vr4_1 : (p8.getVReg 4#5).2 = f (BitVec.ofNat 64 1) := by
                  rw [hv8 4#5, hv7 4#5, hv6 4#5]
                  simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl2, show 1 < 2 by decide, hp5_v1_1, hp5_vr2_1]
                  exact hf_at 1 (by omega)
                simp only [hvl2, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hp8_vr4_1, h2, sumRangeAux, BitVec.zero_add]
          · -- General path: n >= 3 (enters vector loop, then restores vl=2 at w17 and reduces at w18..21!)
            have hge3 : 3 ≤ a.length := by omega
            have hvl2 : vl0 = 2 := by omega
            have hp5_v1_1 : (p5.getVReg 1#5).2 = a[1]'(by omega) := by
              rw [hv5 1#5]; simp only [show (1#5 : BitVec 5) ≠ 2#5 by decide, ↓reduceIte]
              rw [hv4 1#5]; simp only [↓reduceIte, hvl3', hvl2, show 1 < 2 by decide, hsm3, hp3_x10]
              rw [ptr_add8_word 0 (by unfold MAX_ARRAY_LEN; omega)]; exact read_a_elem a b 1 (by omega) hsum_ab
            have hp5_vr2_1 : (p5.getVReg 2#5).2 = b[1]'(by omega) := by
              rw [hv5 2#5]; simp only [↓reduceIte, hvl4, hvl3', hvl2, show 1 < 2 by decide, hm4', hsm3, hp4_x7]
              rw [ptr_add8_word (a.length + 0) (by omega), Nat.add_zero]
              exact read_b_elem a b 1 hab_len (by omega) hsum_ab
            have hp8_vr4_1 : (p8.getVReg 4#5).2 = f (BitVec.ofNat 64 1) := by
              rw [hv8 4#5, hv7 4#5, hv6 4#5]
              simp only [↓reduceIte, hvl5, hvl4, hvl3', hvl2, show 1 < 2 by decide, hp5_v1_1, hp5_vr2_1]
              exact hf_at 1 (by omega)
            have heq_f : (p7.getReg .x11 == p7.getReg .x0) = false := by
              rw [hp7_x11, hvl2, MachineState.getReg_x0]
              apply beq_false_of_ne; intro hz
              have hnat := congrArg BitVec.toNat hz
              rw [bv64_toNat_ofNat_lt (a.length - 2) (by omega)] at hnat
              have h0 : (0#64 : Word).toNat = 0 := rfl
              omega
            have hp8_pc : p8.pc = CODE_BASE + 32#64 := by rw [hp8', heq_f]; simp only [Bool.false_eq_true, ↓reduceIte, hp7]; rfl
            let chunks := (a.length - 2 + 1) / 2
            obtain ⟨stl, sd, r0, r1, hrl, hpd, hcd, hx1d, hv4d, hsum_d, hcod⟩ :=
              hloop chunks p8 2 (a.length - 2) (f (BitVec.ofNat 64 0)) (f (BitVec.ofNat 64 1))
                (Nat.le_refl 2) (by omega) (by omega) rfl
                (by rw [hcd8', hcd7])
                (by rw [hm8', hm7', hm6', hm5', hm4', hsm3])
                hp8_pc hp8_x1
                (by simp only [hr8, hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hp2_x10])
                (by simp only [hr8, hr7, hr6, hr5, hr4, hr3, reduceCtorEq, ↓reduceIte, hp2_x7])
                (by rw [hr8, hp7_x11, hvl2])
                (Prod.ext hp8_vr4_0 hp8_vr4_1)
            -- w17: vsetvli x5, x0, e64,m1,tu,mu -> vl = 2
            obtain ⟨sv, hsv, hsv_pc', hsv_cd', _, hsv_c, hsv_r, hsv_v, hsv_vl, hsv_vt, hsv_vill⟩ :=
              mk_step_vsetvli (by decide)
                (step_VSETVLI_vlmax sd .x5 0x018#11 (by rw [hcd, hpd]; exact hcode17) rfl (by decide))
            have hsv_pc : sv.pc = CODE_BASE + 72#64 := by rw [hsv_pc', hpd]; rfl
            obtain ⟨sf, hre, hpf, hx10f, hcf⟩ := hepi sv r0 r1
              (by rw [hsv_cd', hcd]) hsv_pc (by simp [hsv_r, hx1d]) hsv_vill hsv_vt
              (by rw [hsv_vl]; decide) (by rw [hsv_vl]; decide) (by rw [hsv_v 4#5, hv4d])
            refine ⟨(8 + stl) + 1 + 4, sf,
              stepN_trans (stepN_trans (stepN_trans hrun_pro hrl) (by rw [stepN_cons 0 sd sv hsv, stepN_zero])) hre,
              hpf, ?_, hsem_of_x10 sf ?_⟩
            · rw [hcf, hsv_c]; rw [hp8_cost] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pureInputSize, hab_len, CostBound.eval, AxisBound.eval,
                candidateCostBound, ceilDiv, CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
            · rw [hx10f, hsv_vl]; simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, hsum_d]
              have hlen_split : a.length = (a.length - 2) + 2 := by omega
              conv => rhs; rw [hlen_split]
              simp only [sumRangeAux, BitVec.zero_add]

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget {lowered_lean} candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, ceilDiv] at hmin hmax ⊢
  omega

theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous {lowered_lean} := by
  apply WrelaCore.Semantics.pureSpecNonVacuous_of_witness _
    {{ arrays := [List.replicate 1 0#64, List.replicate 1 0#64], scalars := [] }}
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi _
      have hi01 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi01 with rfl | rfl <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_replicate, MAX_ARRAY_LEN]; omega)
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
      simp [evalPred, evalExpr, evalCmp, EvalEnv.ofPure]
  · intro inp _
    let rhs := match ({lowered_lean}) with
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
    return words, cost_csv, sol


def main() -> int:
    ap = argparse.ArgumentParser(description="Generate verified RV64 RVV 1.0 dot_product binary + Lean proof")
    ap.add_argument("--out", required=True, type=Path, help="Output directory for prog.bin, cost.txt, Solution.lean")
    ap.add_argument("--spec", type=Path, default=None, help="Optional path to dot_product.wrela spec")
    args = ap.parse_args()

    root = find_repo_root()
    spec_path = args.spec if args.spec is not None else (root / "specs" / "algorithms" / "dot_product.wrela")
    lowered = load_lowered_spec(spec_path if spec_path.is_file() else None, root)
    words, cost_csv, sol = build_rvv_dot_product(lowered)

    args.out.mkdir(parents=True, exist_ok=True)
    bin_bytes = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in words)
    (args.out / "prog.bin").write_bytes(bin_bytes)
    (args.out / "cost.txt").write_text(cost_csv + "\n", encoding="utf-8")
    (args.out / "Solution.lean").write_text(sol, encoding="utf-8")

    print(
        f"Generated RVV 1.0 dot_product realization in {args.out}: "
        f"{len(words)} words ({len(bin_bytes)}B), cost={cost_csv}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
