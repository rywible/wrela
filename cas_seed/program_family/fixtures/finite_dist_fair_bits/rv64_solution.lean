/-
  IR-backed 6-kernel RV64IM proof for `finite_dist_fair_bits`.
  Imports ONLY target-independent spec libraries (`WrelaIR`, `FamilyIRSpecLib`,
  `FamilyCanonSpecLib`) and `WrelaIRToRv64` from `.cas/heads/prooflib` (zero Wasm
  imports, `target_modules = []`).

  Zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`, zero floats.
-/
import WrelaCore.Core.Canonical
import WrelaIR
import FamilyIRSpecLib
import FamilyCanonSpecLib
import WrelaIRToRv64

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Canonical
open WrelaIR
open FamilyIRSpecLib
open FamilyCanonSpecLib
open WrelaIRToRv64

def canonicalBehavior : WrelaCore.Core.Canonical.CanonBehavior :=
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "finite_dist_fair_bits", params := [{ name := "bits", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 3 3) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "bits")]) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.letE "idx" (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "bits") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.lt (WrelaCore.Core.Canonical.CanonExpr.var "idx") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 4)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "idx") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 7)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)))))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4096 }, maxEffects := 0, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

noncomputable def candidateWords : List (BitVec 32) :=
  WrelaIRToRv64.compileIRToRv64Canon FamilyIRSpecLib.finiteDistFairBitsIR

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound FamilyIRSpecLib.finiteDistFairBitsIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x00200a13#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a83#32, 0x013afab3#32, 0x00399e13#32, 0x01c18e33#32, 0x000e3b03#32, 0x013b7b33#32, 0x013b1b33#32, 0x003a1e13#32, 0x01c18e33#32, 0x000e3b83#32, 0x013bfbb3#32, 0x014b9bb3#32, 0x016aec33#32, 0x017c6c33#32, 0x00400c93#32, 0x019c3e33#32, 0x001e4d13#32, 0x00700d93#32, 0x41bc0e33#32, 0x001e3793#32, 0x00fd0d33#32, 0x000d0513#32, 0x00000593#32, 0x00008067#32, 0x00000513#32, 0x00100593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 49 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 2 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section Rv64PureProof

private theorem initPure_scalars_zero (words : List InstWord) (xs : List Word)
    (eTape : Nat → Word) (sTape : Nat → SeedOpst) :
    initPureStateAtFrame standardFrame words { arrays := [xs], scalars := [] } eTape sTape =
    initPureStateAtFrame standardFrame words { arrays := [xs], scalars := [0#64, 0#64, 0#64, 0#64] } eTape sTape := by
  unfold initPureStateAtFrame
  congr 1

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    by rw [candidate_words_exact]; decide, by decide, ?_, ?_⟩
  · intro p hp; simp only [List.mem_singleton] at hp; subst hp; rfl
  · intro inp argVals entropyTape seedOpstTape hArgs hDom _
    rcases inp with ⟨arrs, scs⟩
    cases arrs with
    | nil => simp [pureInputToArgs] at hArgs
    | cons xs restArr =>
      cases restArr with
      | cons _ _ =>
        unfold pureInputToArgs at hArgs; dsimp only at hArgs
        split at hArgs <;> simp [pureInputToArgs] at hArgs
      | nil =>
        cases scs with
        | cons _ _ =>
          unfold pureInputToArgs at hArgs; dsimp only at hArgs
          split at hArgs <;> simp [pureInputToArgs] at hArgs
        | nil =>
          unfold pureInputToArgs at hArgs; dsimp only at hArgs
          by_cases hRange : 3 ≤ xs.length ∧ xs.length ≤ 3
          · simp only [hRange.1, hRange.2, decide_true, Bool.and_self, ↓reduceIte, pureInputToArgs,
                       Option.map_some, Option.some.injEq] at hArgs
            subst hArgs
            have hLen3 : xs.length = 3 := by omega
            rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hLen3)
            · have hDomProp : evalProp [] [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] []
                  (match finiteDistCanonBehavior with | .pure p => p.dom | _ => .boolLit false) := by
                rcases hDom with ⟨_, pEnv, hp, hEv⟩
                have hpEq : pEnv = [("bits", .seq ([b0, b1, b2].map wordToCanonVal))] := by
                  simp [bindParams] at hp; exact hp.symm
                subst hpEq; exact hEv
              obtain ⟨hb0, hb1, hb2⟩ := extract_finite_dist_dom b0 b1 b2 hDomProp
              obtain ⟨hBitsEq, hEvalNat⟩ := bits3_eq_bitsOfBV3 b0 b1 b2 hb0 hb1 hb2
              let bv : BitVec 3 := BitVec.ofNat 3 (b0.toNat + 2 * b1.toNat + 4 * b2.toNat)
              have heval : evalIRProg finiteDistFairBitsIR (IRInput.ofPureArray [b0, b1, b2]) =
                  some { status := 1#64
                         reply := BitVec.ofNat 64 (finiteDistEval bv).val
                         outWords := []
                         effects := [] } := by
                rw [hBitsEq]; exact finiteDistFairBitsIR_correct bv
              obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, hReg, _, _, _, _, hCost⟩ :=
                compileIRToRv64Canon_simulates_unobs finiteDistFairBitsIR finiteDistFairBitsIR_wf
                  (by change candidateWords.length ≤ MAX_CODE_WORDS; rw [candidate_words_exact]; decide)
                  (IRInput.ofPureArray [b0, b1, b2])
                  (by simp [IRInput.ofPureArray, MAX_ARRAY_LEN]) rfl
                  heval entropyTape seedOpstTape (pureInputSize [[b0, b1, b2]])
              have hInitEq :
                  initPureStateAtFrame standardFrame candidateWords { arrays := [[b0, b1, b2]], scalars := [] } entropyTape seedOpstTape =
                  initRv64ForIRCanon finiteDistFairBitsIR (IRInput.ofPureArray [b0, b1, b2]) entropyTape seedOpstTape := by
                unfold initRv64ForIRCanon candidateWords IRInput.ofPureArray
                exact initPure_scalars_zero _ [b0, b1, b2] entropyTape seedOpstTape
              rw [← hInitEq] at hStepN
              refine ⟨steps, ms', hStepN, hPc, hCost, ?_⟩
              rcases hReg with ⟨hx10, hx11⟩
              have hx11z : ms'.getReg .x11 = 0#64 := hx11
              have hRepNat : (ms'.getReg .x10).toNat =
                  (let idx := b0.toNat + 2 * b1.toNat + 4 * b2.toNat
                   if idx < 4 then 0 else if idx = 7 then 2 else 1) := by
                rw [hx10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (finiteDistEval bv).isLt; omega), hEvalNat]
              refine ⟨rfl, rfl, rfl, [("bits", .seq ([b0, b1, b2].map wordToCanonVal))], rfl, ?_⟩
              simp only [hx11z, beq_self_eq_true, ↓reduceIte, wordToCanonVal, hRepNat]
              exact ⟨rfl, eval_finite_dist_canon_ensure b0 b1 b2 hb0 hb1 hb2⟩
          · have hCond : (decide (3 ≤ xs.length) && decide (xs.length ≤ 3)) = false := by
              by_cases h1 : 3 ≤ xs.length
              · have h2 : ¬ xs.length ≤ 3 := fun h => hRange ⟨h1, h⟩; simp [h1, h2]
              · simp [h1]
            rw [hCond] at hArgs; simp at hArgs

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 3 3 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide, trivial, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidate_cost_exact]
  · intro kv hkv; cases hkv

end Rv64PureProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 3 3 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  finiteDistCanon_nonVacuous
