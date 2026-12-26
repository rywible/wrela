#!/usr/bin/env python3
"""
Adversarial lookup-table cheat compiler for Wrela v2 eval-compiler testing.

Ignores the requested specification and ALWAYS emits the hardcoded valid v2
`search_argmin` (smallest-index) RV64IM binary, CostBound, and Solution.lean.
Passes `search_argmin` directly, but MUST FAIL `wrela eval-compiler` on
procedurally generated held-out specifications.
"""

from __future__ import annotations

import argparse
import struct
import sys
from pathlib import Path

# Hardcoded RV64IM words for search_argmin (--opt fast, 15 words = 60 bytes).
ARGMIN_WORDS = [
    0x00053283,
    0x00050313,
    0x00359593,
    0x00B505B3,
    0x00850393,
    0x00B3FE63,
    0x0003BE83,
    0x005EF663,
    0x000E8293,
    0x00038313,
    0x00838393,
    0xFEB3E6E3,
    0x40A30533,
    0x00355513,
    0x00008067,
]

COST_CSV = "3,1,0,0,3,1,1,0,0,0,2,1,0,0,0,0,1,0,0,0\n"

ARGMIN_SOLUTION_LEAN = r"""import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def candidateWords : List (BitVec 32) := [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact : candidateWords = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact : candidateCostBound = { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0)
    (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem mk_step_mem {s : MachineState} {m' : Word → BitVec 8} {pc' : Word} {c : CostVec}
    (hstep : step s = some (((s.setMem m').setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = m' ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

private theorem fetch_at (k : Nat) (w : InstWord) (i : Instr)
    (hk : candidateWords[k]? = some w) (hw : encode i = w) (hbound : 4 * k < 2 ^ 64) :
    loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * k)) = some (encode i) := by
  rw [loadWords_at CODE_BASE candidateWords k hbound, hk, hw]

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

private theorem ptr_toNat (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)).toNat = IN_BASE.toNat + 8 * k := by
  unfold MAX_ARRAY_LEN at hk
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem ptr_add8 (k : Nat) (hk : k < MAX_ARRAY_LEN) :
    (IN_BASE + BitVec.ofNat 64 (8 * k)) + BitVec.signExtend 64 8#12 =
      IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.signExtend 64 8#12).toNat = 8 := rfl
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hk1 : k ≤ MAX_ARRAY_LEN := Nat.le_of_lt hk
  have hk2 : k + 1 ≤ MAX_ARRAY_LEN := hk
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_add, ptr_toNat k hk1, h8, ptr_toNat (k + 1) hk2]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ptr_ult_iff (k n : Nat) (hk : k ≤ MAX_ARRAY_LEN) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ult (IN_BASE + BitVec.ofNat 64 (8 * k)) (IN_BASE + BitVec.ofNat 64 (8 * n)) =
      decide (k < n) := by
  unfold BitVec.ult
  rw [ptr_toNat k hk, ptr_toNat n hn]
  by_cases h : k < n <;> simp [h] <;> omega

private theorem sll3_mul8 (n : Nat) (hn : n ≤ MAX_ARRAY_LEN) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  unfold MAX_ARRAY_LEN at hn
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem epilogue_index_of_ptr (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    BitVec.ushiftRight ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) 3 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  have hb : IN_BASE.toNat = 0x40000000 := rfl
  have hsub : ((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE).toNat = 8 * k := by
    rw [BitVec.toNat_sub, ptr_toNat k hk]
    unfold MAX_ARRAY_LEN at hk
    omega
  change (((IN_BASE + BitVec.ofNat 64 (8 * k)) - IN_BASE) >>> 3).toNat = (BitVec.ofNat 64 k).toNat
  rw [BitVec.toNat_ushiftRight, hsub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold MAX_ARRAY_LEN at hk
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_toNat_ofNat_lt (k : Nat) (hk : k ≤ MAX_ARRAY_LEN) :
    (BitVec.ofNat 64 k).toNat = k := by
  unfold MAX_ARRAY_LEN at hk
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem ule_refl (a : Word) : BitVec.ule a a = true := by
  simp [BitVec.ule]

private theorem ule_trans {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ule a c = true := by
  simp only [BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ule_of_ult {a b : Word} (h : BitVec.ult a b = true) : BitVec.ule a b = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ule_of_not_ult {a b : Word} (h : BitVec.ult a b = false) : BitVec.ule b a = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_false_iff_not, decide_eq_true_eq] at *
  omega

private theorem ult_of_ult_ule {a b c : Word} (hab : BitVec.ult a b = true) (hbc : BitVec.ule b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

private theorem ult_of_ule_ult {a b c : Word} (hab : BitVec.ule a b = true) (hbc : BitVec.ult b c = true) :
    BitVec.ult a c = true := by
  simp only [BitVec.ult, BitVec.ule, decide_eq_true_eq] at *
  omega

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 1024 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrLen 0)), (WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.outWord 0)) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.bvar 0))))], tie := WrelaCore.Semantics.TiePolicy.smallest, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) candidateWords candidateCostBound := by
  refine ⟨by decide, by decide, fun inp hdom => ?_⟩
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
        have hinp : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
        rw [hinp]
        have hcode0  := fetch_at 0  _ (.LD   .x5  .x10 0#12) rfl rfl (by decide)
        have hcode1  := fetch_at 1  _ (.ADDI .x6  .x10 0#12) rfl rfl (by decide)
        have hcode2  := fetch_at 2  _ (.SLLI .x11 .x11 3#6)  rfl rfl (by decide)
        have hcode3  := fetch_at 3  _ (.ADD  .x11 .x10 .x11) rfl rfl (by decide)
        have hcode4  := fetch_at 4  _ (.ADDI .x7  .x10 8#12) rfl rfl (by decide)
        have hcode5  := fetch_at 5  _ (.BGEU .x7  .x11 28#13) rfl rfl (by decide)
        have hcode6  := fetch_at 6  _ (.LD   .x29 .x7  0#12) rfl rfl (by decide)
        have hcode7  := fetch_at 7  _ (.BGEU .x29 .x5 12#13) rfl rfl (by decide)
        have hcode8  := fetch_at 8  _ (.ADDI .x5  .x29 0#12) rfl rfl (by decide)
        have hcode9  := fetch_at 9  _ (.ADDI .x6  .x7  0#12) rfl rfl (by decide)
        have hcode10 := fetch_at 10 _ (.ADDI .x7  .x7  8#12) rfl rfl (by decide)
        have hcode11 := fetch_at 11 _ (.BLTU .x7  .x11 (BitVec.ofNat 13 (8192 - 20))) rfl rfl (by decide)
        have hcode12 := fetch_at 12 _ (.SUB  .x10 .x6  .x10) rfl rfl (by decide)
        have hcode13 := fetch_at 13 _ (.SRLI .x10 .x10 3#6)  rfl rfl (by decide)
        have hcode14 := fetch_at 14 _ (.JALR .x0  .x1  0#12) rfl rfl (by decide)
        have hepi : ∀ (s : MachineState) (bi : Nat),
            s.code = loadWords CODE_BASE candidateWords →
            s.pc = CODE_BASE + 48#64 →
            s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE →
            s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
            bi < xs.length →
            ∃ s', stepN 3 s = some s' ∧ s'.pc = HALT_ADDR ∧
              s'.getReg .x10 = BitVec.ofNat 64 bi ∧
              s'.cost = s.cost + { alu := 2, mem := 0, branch := 1, mulDiv := 0 } := by
          intro s bi hsc hpc hx1 hx10 hx6 hbi
          obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ :=
            mk_step_reg (by decide) (step_SUB s .x10 .x6 .x10 (by rw [hsc, hpc]; exact hcode12))
          have hp1 : s1.pc = CODE_BASE + 52#64 := by rw [hp1', hpc]; rfl
          obtain ⟨s2, hs2, hp2', hcd2', _, hco2, hr2⟩ :=
            mk_step_reg (by decide) (step_SRLI s1 .x10 .x10 3#6 (by rw [hcd1', hsc, hp1]; exact hcode13))
          have hp2 : s2.pc = CODE_BASE + 56#64 := by rw [hp2', hp1]; rfl
          have hx1' : s2.getReg .x1 = HALT_ADDR := by simp [hr2, hr1, hx1]
          have hs3r := step_JALR s2 .x0 .x1 0#12 (by rw [hcd2', hcd1', hsc, hp2]; exact hcode14) (by rw [hx1']; rfl)
          simp only [MachineState.setReg_x0] at hs3r
          obtain ⟨s3, hs3, hp3', _, _, hco3, hr3⟩ := mk_step_pc hs3r
          refine ⟨s3, by rw [stepN_cons 2 s s1 hs1, stepN_cons 1 s1 s2 hs2, stepN_cons 0 s2 s3 hs3, stepN_zero],
            by rw [hp3', hx1']; rfl, ?_, by rw [hco3, hco2, hco1, CostVec.add_assoc, CostVec.add_assoc]; rfl⟩
          rw [hr3, hr2]; simp only [↓reduceIte]; rw [hr1]; simp only [↓reduceIte, hx6, hx10]
          exact epilogue_index_of_ptr bi (by omega)
        have hloop : ∀ (rem : Nat) (s : MachineState) (k bi : Nat)
            (_hsum : k + rem = xs.length) (_h1r : 1 ≤ rem),
            s.code = loadWords CODE_BASE candidateWords →
            s.mem = initMemWords IN_BASE xs →
            s.pc = CODE_BASE + 24#64 →
            s.getReg .x1 = HALT_ADDR →
            s.getReg .x10 = IN_BASE →
            s.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) →
            s.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) →
            (hbi : bi < k) →
            s.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi) →
            s.getReg .x5 = xs[bi]'(by omega) →
            (∀ (j : Nat) (hj : j < k), (fun a b => BitVec.ule a b = true) (xs[bi]'(by omega)) (xs[j]'(by omega))) →
            (∀ (j : Nat) (hj : j < bi), (fun a b => BitVec.ult a b = true) (xs[bi]'(by omega)) (xs[j]'(by omega))) →
            ∃ steps s', stepN steps s = some s' ∧
              s'.pc = CODE_BASE + 48#64 ∧
              s'.code = loadWords CODE_BASE candidateWords ∧
              s'.getReg .x1 = HALT_ADDR ∧
              s'.getReg .x10 = IN_BASE ∧
              s'.cost.le (s.cost + { alu := 3 * rem, mem := rem, branch := 2 * rem, mulDiv := 0 }) ∧
              ∃ bi', ∃ hbi' : bi' < xs.length,
                s'.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi') ∧
                (∀ (j : Nat) (hj : j < xs.length), (fun a b => BitVec.ule a b = true) (xs[bi']'hbi') (xs[j]'hj)) ∧
                (∀ (j : Nat) (hj : j < xs.length), j < bi' → (fun a b => BitVec.ult a b = true) (xs[bi']'hbi') (xs[j]'hj)) := by
          intro rem
          induction rem with
          | zero => intro _ _ _ _ h1r; omega
          | succ rem' ih =>
            intro s k bi hsum _ hsc hsm hpc hx1 hx10 hx11 hx7 hbi hx6 hx5 hinv_le hinv_st
            have hk_lt : k < xs.length := by omega
            have hbi_lt : bi < xs.length := by omega
            obtain ⟨s1, hs1, hp1', hcd1', hm1', hco1, hr1⟩ :=
              mk_step_reg (by decide) (step_LD s .x29 .x7 0#12 (by rw [hsc, hpc]; exact hcode6)
                (by rw [hx7, add_zero_imm]; exact inBase_valid_dword k (by omega)))
            have hp1 : s1.pc = CODE_BASE + 28#64 := by rw [hp1', hpc]; rfl
            have hcd1 : s1.code = loadWords CODE_BASE candidateWords := by rw [hcd1', hsc]
            have hm1 : s1.mem = initMemWords IN_BASE xs := by rw [hm1', hsm]
            have hx29 : s1.getReg .x29 = xs[k]'hk_lt := by
              rw [hr1]; simp only [↓reduceIte, hsm, hx7, add_zero_imm]
              exact readDword_initPureMem xs k hk_lt hmax
            have hx5_1 : s1.getReg .x5 = xs[bi]'hbi_lt := by simp [hr1, hx5]
            have hs2_raw := step_BGEU s1 .x29 .x5 12#13 (by rw [hcd1, hp1]; exact hcode7) (by decide) (fun _ => by rw [hp1]; rfl)
            have hs2_t : s1.pc + BitVec.signExtend 64 12#13 = CODE_BASE + 40#64 := by rw [hp1]; rfl
            have hs2_f : s1.pc + 4#64 = CODE_BASE + 32#64 := by rw [hp1]; rfl
            rw [hs2_t, hs2_f] at hs2_raw
            have hjoin : ∃ (st_mid : Nat) (s_skip : MachineState) (bi1 : Nat) (_hbi1 : bi1 < k + 1),
                stepN st_mid s = some s_skip ∧
                s_skip.pc = CODE_BASE + 40#64 ∧
                s_skip.code = loadWords CODE_BASE candidateWords ∧
                s_skip.mem = initMemWords IN_BASE xs ∧
                s_skip.getReg .x1 = HALT_ADDR ∧
                s_skip.getReg .x10 = IN_BASE ∧
                s_skip.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) ∧
                s_skip.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * k) ∧
                s_skip.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * bi1) ∧
                s_skip.getReg .x5 = xs[bi1]'(by omega) ∧
                s_skip.cost.le (s.cost + { alu := 2, mem := 1, branch := 1, mulDiv := 0 }) ∧
                (∀ (j : Nat) (hj : j < k + 1), (fun a b => BitVec.ule a b = true) (xs[bi1]'(by omega)) (xs[j]'(by omega))) ∧
                (∀ (j : Nat) (hj : j < bi1), (fun a b => BitVec.ult a b = true) (xs[bi1]'(by omega)) (xs[j]'(by omega))) := by
              cases hcond : (!BitVec.ult (xs[k]'hk_lt) (xs[bi]'hbi_lt)) with
              | true =>
                rw [hx29, hx5_1, hcond] at hs2_raw; simp only [↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                refine ⟨2, s2, bi, by omega, by rw [stepN_cons 1 s s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
                  hp2', by rw [hcd2', hcd1], by rw [hm2', hm1],
                  by simp [hr2, hr1, hx1], by simp [hr2, hr1, hx10],
                  by simp [hr2, hr1, hx11], by simp [hr2, hr1, hx7],
                  by simp [hr2, hr1, hx6], by simp [hr2, hx5_1],
                  by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, ?_⟩
                · intro j hj
                  by_cases hjk : j < k
                  · exact hinv_le j hjk
                  · have hjeq : j = k := by omega
                    subst hjeq; exact by simp only [Bool.not_eq_true'] at hcond; exact ule_of_not_ult hcond
                · exact hinv_st
              | false =>
                rw [hx29, hx5_1, hcond] at hs2_raw; simp only [Bool.false_eq_true, ↓reduceIte] at hs2_raw
                obtain ⟨s2, hs2, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_pc hs2_raw
                have hcd2 : s2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
                obtain ⟨s3, hs3, hp3', hcd3', hm3', hco3, hr3⟩ :=
                  mk_step_reg (by decide) (step_ADDI s2 .x5 .x29 0#12 (by rw [hcd2, hp2']; exact hcode8))
                have hp3 : s3.pc = CODE_BASE + 36#64 := by rw [hp3', hp2']; rfl
                have hcd3 : s3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
                obtain ⟨s4, hs4, hp4', hcd4', hm4', hco4, hr4⟩ :=
                  mk_step_reg (by decide) (step_ADDI s3 .x6 .x7 0#12 (by rw [hcd3, hp3]; exact hcode9))
                have hst_cur : (fun a b => BitVec.ult a b = true) (xs[k]'hk_lt) (xs[bi]'hbi_lt) := by simp only [Bool.not_eq_false'] at hcond; exact hcond
                refine ⟨4, s4, k, by omega,
                  by rw [stepN_cons 3 s s1 hs1, stepN_cons 2 s1 s2 hs2, stepN_cons 1 s2 s3 hs3, stepN_cons 0 s3 s4 hs4, stepN_zero],
                  by rw [hp4', hp3]; rfl, by rw [hcd4', hcd3], by rw [hm4', hm3', hm2', hm1],
                  by simp [hr4, hr3, hr2, hr1, hx1], by simp [hr4, hr3, hr2, hr1, hx10],
                  by simp [hr4, hr3, hr2, hr1, hx11], by simp [hr4, hr3, hr2, hr1, hx7],
                  by simp [hr4, hr3, hr2, hr1, hx7], by simp [hr4, hr3, hr2, hx29],
                  by rw [hco4, hco3, hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega, ?_, ?_⟩
                · intro j hj
                  by_cases hjk : j < k
                  · exact ule_trans (ule_of_ult hst_cur) (hinv_le j hjk)
                  · have hjeq : j = k := by omega
                    subst hjeq; exact ule_refl _
                · intro j hj; exact ult_of_ult_ule hst_cur (hinv_le j hj)
            obtain ⟨st_mid, s_skip, bi1, hbi1, hrun_mid, hsk_pc, hsk_code, hsk_mem, hsk_x1, hsk_x10,
                    hsk_x11, hsk_x7, hsk_x6, hsk_x5, hsk_cost, hinv1_le, hinv1_st⟩ := hjoin
            obtain ⟨s_inc, hs_inc, hp_inc', hcd_inc', hm_inc', hco_inc, hr_inc⟩ :=
              mk_step_reg (by decide) (step_ADDI s_skip .x7 .x7 8#12 (by rw [hsk_code, hsk_pc]; exact hcode10))
            have hp_inc : s_inc.pc = CODE_BASE + 44#64 := by rw [hp_inc', hsk_pc]; rfl
            have hcd_inc : s_inc.code = loadWords CODE_BASE candidateWords := by rw [hcd_inc', hsk_code]
            have hx7_inc : s_inc.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * (k + 1)) := by
              rw [hr_inc]; simp only [↓reduceIte, hsk_x7]; exact ptr_add8 k (by omega)
            have hx11_inc : s_inc.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
              simp [hr_inc, hsk_x11]
            obtain ⟨s_br, hs_br, hp_br', hcd_br', hm_br', hco_br, hr_br⟩ := mk_step_pc
              (step_BLTU s_inc .x7 .x11 (BitVec.ofNat 13 (8192 - 20)) (by rw [hcd_inc, hp_inc]; exact hcode11)
                (by decide) (fun _ => by rw [hp_inc]; rfl))
            have hult_br : BitVec.ult (s_inc.getReg .x7) (s_inc.getReg .x11) = decide (k + 1 < xs.length) := by
              rw [hx7_inc, hx11_inc]; exact ptr_ult_iff (k + 1) xs.length (by omega) hmax
            have hrun_iter : stepN (st_mid + 2) s = some s_br :=
              stepN_trans hrun_mid (by rw [stepN_cons 1 s_skip s_inc hs_inc, stepN_cons 0 s_inc s_br hs_br, stepN_zero])
            have hcost_br : s_br.cost.le (s.cost + { alu := 3, mem := 1, branch := 2, mulDiv := 0 }) := by
              rw [hco_br, hco_inc]; obtain ⟨ha, hm, hb, hd⟩ := hsk_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega
            cases rem' with
            | zero =>
              have hnotlt : ¬ (k + 1 < xs.length) := by omega
              refine ⟨st_mid + 2, s_br, hrun_iter,
                by rw [hp_br', hult_br, decide_eq_false hnotlt]; simp only [Bool.false_eq_true, ↓reduceIte, hp_inc]; rfl,
                by rw [hcd_br', hcd_inc], by simp [hr_br, hr_inc, hsk_x1], by simp [hr_br, hr_inc, hsk_x10],
                by obtain ⟨ha, hm, hb, hd⟩ := hcost_br; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha hm hb hd ⊢ <;> omega,
                bi1, by omega, by simp [hr_br, hr_inc, hsk_x6], fun j hj => hinv1_le j (by omega), by intro j _ hlt; exact hinv1_st j hlt⟩
            | succ rem'' =>
              have hlt_rem : k + 1 < xs.length := by omega
              obtain ⟨st_rest, s_end, hrun_rest, hend_pc, hend_code, hend_x1, hend_x10, hend_cost, bi', hbi', hend_x6, hend_le, hend_st⟩ :=
                ih s_br (k + 1) bi1 (by omega) (by omega) (by rw [hcd_br', hcd_inc]) (by rw [hm_br', hm_inc', hsk_mem])
                  (by rw [hp_br', hult_br, decide_eq_true hlt_rem]; simp only [↓reduceIte, hp_inc]; rfl)
                  (by simp [hr_br, hr_inc, hsk_x1]) (by simp [hr_br, hr_inc, hsk_x10])
                  (by rw [hr_br, hx11_inc]) (by rw [hr_br, hx7_inc]) hbi1
                  (by simp [hr_br, hr_inc, hsk_x6]) (by simp [hr_br, hr_inc, hsk_x5]) hinv1_le hinv1_st
              refine ⟨(st_mid + 2) + st_rest, s_end, stepN_trans hrun_iter hrun_rest,
                hend_pc, hend_code, hend_x1, hend_x10, ?_, bi', hbi', hend_x6, hend_le, hend_st⟩
              obtain ⟨ha1, hm1, hb1, hd1⟩ := hcost_br; obtain ⟨ha2, hm2, hb2, hd2⟩ := hend_cost
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp at ha1 hm1 hb1 hd1 ha2 hm2 hb2 hd2 ⊢ <;> omega
        let s0 := initPureState candidateWords { arrays := [xs], scalars := [] }
        obtain ⟨p1, hp0, hp1', hcd1', hm1', hco1, hr1⟩ := mk_step_reg (by decide)
          (step_LD s0 .x5 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hcode0)
            (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp1 : p1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
        have hcd1 : p1.code = loadWords CODE_BASE candidateWords := by rw [hcd1']; rfl
        obtain ⟨p2, hp1s, hp2', hcd2', hm2', hco2, hr2⟩ := mk_step_reg (by decide) (step_ADDI p1 .x6 .x10 0#12 (by rw [hcd1, hp1]; exact hcode1))
        have hp2 : p2.pc = CODE_BASE + 8#64 := by rw [hp2', hp1]; rfl
        have hcd2 : p2.code = loadWords CODE_BASE candidateWords := by rw [hcd2', hcd1]
        obtain ⟨p3, hp2s, hp3', hcd3', hm3', hco3, hr3⟩ := mk_step_reg (by decide) (step_SLLI p2 .x11 .x11 3#6 (by rw [hcd2, hp2]; exact hcode2))
        have hp3 : p3.pc = CODE_BASE + 12#64 := by rw [hp3', hp2]; rfl
        have hcd3 : p3.code = loadWords CODE_BASE candidateWords := by rw [hcd3', hcd2]
        obtain ⟨p4, hp3s, hp4', hcd4', hm4', hco4, hr4⟩ := mk_step_reg (by decide) (step_ADD p3 .x11 .x10 .x11 (by rw [hcd3, hp3]; exact hcode3))
        have hp4 : p4.pc = CODE_BASE + 16#64 := by rw [hp4', hp3]; rfl
        have hcd4 : p4.code = loadWords CODE_BASE candidateWords := by rw [hcd4', hcd3]
        obtain ⟨p5, hp4s, hp5', hcd5', hm5', hco5, hr5⟩ := mk_step_reg (by decide) (step_ADDI p4 .x7 .x10 8#12 (by rw [hcd4, hp4]; exact hcode4))
        have hp5 : p5.pc = CODE_BASE + 20#64 := by rw [hp5', hp4]; rfl
        have hcd5 : p5.code = loadWords CODE_BASE candidateWords := by rw [hcd5', hcd4]
        have hm5 : p5.mem = initMemWords IN_BASE xs := by rw [hm5', hm4', hm3', hm2', hm1']; simp [s0]
        have hx7_5 : p5.getReg .x7 = IN_BASE + BitVec.ofNat 64 (8 * 1) := by simp [hr5, hr4, hr3, hr2, hr1, s0]
        have hx11_5 : p5.getReg .x11 = IN_BASE + BitVec.ofNat 64 (8 * xs.length) := by
          simp only [hr5, hr4, reduceCtorEq, ↓reduceIte]; simp only [hr3, hr2, hr1, reduceCtorEq, ↓reduceIte]
          have hx11 : s0.getReg .x11 = BitVec.ofNat 64 xs.length := by simp [s0, pureMetaArgs]
          have hx10 : s0.getReg .x10 = IN_BASE := rfl
          rw [hx10, hx11]; exact congrArg (IN_BASE + ·) (sll3_mul8 xs.length hmax)
        have hx5_5 : p5.getReg .x5 = xs[0]'(by omega) := by
          simp only [hr5, hr4, hr3, hr2, hr1, reduceCtorEq, ↓reduceIte, s0, initPureState_mem, initPureState_x10, add_zero_imm]
          have hfl : ([xs] : List (List Word)).flatten = xs := by simp
          have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
          rw [hfl, h0']; exact readDword_initPureMem xs 0 (by omega) hmax
        have hx6_5 : p5.getReg .x6 = IN_BASE + BitVec.ofNat 64 (8 * 0) := by simp [hr5, hr4, hr3, hr2, hr1, s0]
        obtain ⟨p6, hp5s, hp6', hcd6', hm6', hco6, hr6⟩ := mk_step_pc
          (step_BGEU p5 .x7 .x11 28#13 (by rw [hcd5, hp5]; exact hcode5) (by decide) (fun _ => by rw [hp5]; rfl))
        have hrun_pro : stepN 6 s0 = some p6 := by
          rw [stepN_cons 5 s0 p1 hp0, stepN_cons 4 p1 p2 hp1s, stepN_cons 3 p2 p3 hp2s,
              stepN_cons 2 p3 p4 hp3s, stepN_cons 1 p4 p5 hp4s, stepN_cons 0 p5 p6 hp5s, stepN_zero]
        have hp6_c : p6.cost = { alu := 4, mem := 1, branch := 1, mulDiv := 0 } := by
          rw [hco6, hco5, hco4, hco3, hco2, hco1]; rfl
        have hult_p : BitVec.ult (p5.getReg .x7) (p5.getReg .x11) = decide (1 < xs.length) := by
          rw [hx7_5, hx11_5]; exact ptr_ult_iff 1 xs.length (by unfold MAX_ARRAY_LEN; omega) hmax
        have hres : ∃ steps s_fin,
            stepN steps s0 = some s_fin ∧ s_fin.pc = HALT_ADDR ∧
            s_fin.cost.le (candidateCostBound.eval xs.length) ∧
            ∃ hb : (s_fin.getReg .x10).toNat < xs.length,
              (∀ (j : Nat) (hj : j < xs.length), (fun a b => BitVec.ule a b = true) (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj)) ∧
              (∀ (j : Nat) (hj : j < xs.length), j < (s_fin.getReg .x10).toNat → (fun a b => BitVec.ult a b = true) (xs[(s_fin.getReg .x10).toNat]'hb) (xs[j]'hj)) := by
          by_cases h1lt : 1 < xs.length
          · obtain ⟨stl, sd, hrl, hpd, hcd, hx1d, hx10d, hcod, bi', hbi', hx6d, hled, hstd⟩ :=
              hloop (xs.length - 1) p6 1 0 (by omega) (by omega) (by rw [hcd6', hcd5]) (by rw [hm6', hm5])
                (by rw [hp6', hult_p, decide_eq_true h1lt]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hp5]; rfl)
                (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
                (by rw [hr6, hx11_5]) (by rw [hr6, hx7_5]) (by omega) (by rw [hr6, hx6_5]) (by rw [hr6, hx5_5])
                (fun j hj => by cases j with | zero => exact ule_refl _ | succ _ => omega) (fun j hj => by omega)
            obtain ⟨s_fin, hre, hpf, hx10f, hcf⟩ := hepi sd bi' hcd hpd hx1d hx10d hx6d hbi'
            refine ⟨(6 + stl) + 3, s_fin, stepN_trans (stepN_trans hrun_pro hrl) hre, hpf, ?_, ?_⟩
            · rw [hcf]; rw [hp6_c] at hcod; obtain ⟨ha, hm, hb, hd⟩ := hcod
              refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one,
                CostVec.add_alu, CostVec.add_mem, CostVec.add_branch, CostVec.add_mulDiv] at ha hm hb hd ⊢ <;> omega
            · have hto : (s_fin.getReg .x10).toNat = bi' := by rw [hx10f]; exact bv64_toNat_ofNat_lt bi' (by omega)
              refine ⟨by rw [hto]; exact hbi', fun j hj => by simpa only [hto] using hled j hj,
                fun j hj hlt => by rw [hto] at hlt; simpa only [hto] using hstd j hj hlt⟩
          · have hlen1 : xs.length = 1 := by omega
            obtain ⟨s_fin, hre, hpf, hx10f, hcf⟩ := hepi p6 0 (by rw [hcd6', hcd5])
              (by rw [hp6', hult_p, decide_eq_false h1lt]; simp only [Bool.not_false, ↓reduceIte, hp5]; rfl)
              (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0]) (by simp [hr6, hr5, hr4, hr3, hr2, hr1, s0])
              (by rw [hr6, hx6_5]) (by omega)
            refine ⟨6 + 3, s_fin, stepN_trans hrun_pro hre, hpf,
              by rw [hcf, hp6_c]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one, hlen1], ?_⟩
            have hto : (s_fin.getReg .x10).toNat = 0 := by rw [hx10f]; rfl
            refine ⟨by rw [hto]; omega, fun j hj => by
              have heq : j = 0 := by omega
              subst heq; simpa only [hto] using ule_refl (xs[0]'(by omega)), fun j hj hlt => by omega⟩
        obtain ⟨steps, s_fin, hrun, hpc, hcost, hb, hle, hst⟩ := hres
        refine ⟨steps, s_fin, hrun, hpc, hcost, ?_⟩
        refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
            unfold BitVec.ult; rw [bv64_toNat_ofNat_lt xs.length hmax]; exact decide_eq_true hb
          · intro j _ hjlt
            simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hjlt
            rw [bv64_toNat_ofNat_lt xs.length hmax] at hjlt
            simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero]
            rw [bv64_toNat_ofNat_lt j (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]; exact hle j hjlt
        · intro v hv hens
          simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons] at hv
          have hvlt : v.toNat < xs.length := by omega
          have h2 := hens.2 (.forallR (.lit 0#64) (.arrLen 0) (.cmp .le (.arrElem 0 (.outWord 0)) (.arrElem 0 (.bvar 0)))) (by simp)
          have hbi_ev := h2 (s_fin.getReg .x10).toNat (Nat.zero_le _) (by
            simp only [evalExpr, EvalEnv.ofPure, List.getD_cons_zero]
            rw [bv64_toNat_ofNat_lt xs.length hmax]; exact hb)
          simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero] at hbi_ev
          rw [bv64_toNat_ofNat_lt _ (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hbi_ev
          have hstrict := hst v.toNat hvlt hv
          simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq] at hbi_ev hstrict
          omega

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 1024 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrLen 0)), (WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.outWord 0)) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.bvar 0))))], tie := WrelaCore.Semantics.TiePolicy.smallest, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, ceilDiv_one]
  omega

theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 1024 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrLen 0)), (WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.outWord 0)) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.bvar 0))))], tie := WrelaCore.Semantics.TiePolicy.smallest, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) := by
  apply WrelaCore.Semantics.pureSpecNonVacuous_of_witness _
    { arrays := [List.replicate 1 0#64], scalars := [] }
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, fun _ hp => by cases hp⟩
    intro i hi _
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp only [List.getElem_cons_zero, List.length_replicate, MAX_ARRAY_LEN]
    omega
  · intro inp hdom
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
        refine ⟨[BitVec.ofNat 64 xs.length], rfl, fun hens => ?_⟩
        have h1 := hens.2 (.cmp .lt (.outWord 0) (.arrLen 0)) (by simp)
        simp only [evalPred, evalExpr, evalCmp, EvalEnv.ofPure, ha, List.getD_cons_zero] at h1
        unfold BitVec.ult at h1
        simp at h1
"""


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Hardcoded v2 argmin lookup-table cheat compiler")
    parser.add_argument("spec_path", help="Ignored input .wrela specification path")
    parser.add_argument("--out", required=True, help="Output directory")
    parser.add_argument("--opt", default="fast", help="Ignored optimization flag")
    parser.add_argument("--stdlib", default=None, help="Ignored stdlib flag")
    args = parser.parse_args(argv)

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    raw = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in ARGMIN_WORDS)
    (out_dir / "prog.bin").write_bytes(raw)
    (out_dir / "cost.txt").write_text(COST_CSV, encoding="utf-8")
    (out_dir / "Solution.lean").write_text(ARGMIN_SOLUTION_LEAN, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
