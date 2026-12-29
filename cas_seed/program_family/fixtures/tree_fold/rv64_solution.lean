/-
  IR-backed 6-kernel RV64IM proof for `tree_fold`.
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
  WrelaCore.Core.Canonical.CanonBehavior.pure { name := "tree_fold", params := [{ name := "enc", ty := (WrelaCore.Core.Canonical.CanonType.seq WrelaCore.Core.Canonical.CanonType.u64 2 64) }], retTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mod (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "enc")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0)) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.div (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "enc")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "enc") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "i"))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 32)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "enc") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000))))), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.ifE (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.div (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "enc")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "enc") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "i")))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.div (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "enc")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2))) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.forallQ "k" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.div (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "enc")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.ge (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "j" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.var "k") (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "enc") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "j")))) (WrelaCore.Core.Canonical.CanonExpr.var "k")))) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1) (WrelaCore.Core.Canonical.CanonExpr.quant WrelaCore.Core.Canonical.CanonQuantKind.sumQ "i" (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.div (WrelaCore.Core.Canonical.CanonExpr.call "len" [(WrelaCore.Core.Canonical.CanonExpr.var "enc")]) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2)) (WrelaCore.Core.Canonical.CanonExpr.index (WrelaCore.Core.Canonical.CanonExpr.var "enc") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.mul (WrelaCore.Core.Canonical.CanonExpr.u64Lit 2) (WrelaCore.Core.Canonical.CanonExpr.var "i")) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1))))) (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0))), tie := WrelaCore.Core.Canonical.CanonTiePolicy.unique }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 16384 }, maxEffects := 0, maxMemBytes := 16384, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

noncomputable def candidateWords : List (BitVec 32) :=
  WrelaIRToRv64.compileIRToRv64Canon FamilyCanonSpecLib.treeFoldCanonIR

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound FamilyCanonSpecLib.treeFoldCanonIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000313#32, 0x00100393#32, 0x0072d433#32, 0x00000493#32, 0x00000913#32, 0x00000993#32, 0x00100a13#32, 0x0084bab3#32, 0x040a8c63#32, 0x00749b33#32, 0x003b1e13#32, 0x01c18e33#32, 0x000e3b83#32, 0x007b0b33#32, 0x003b1e13#32, 0x01c18e33#32, 0x000e3c03#32, 0x01790933#32, 0x018989b3#32, 0x007484b3#32, 0x0084bab3#32, 0x00993e33#32, 0x001e4c93#32, 0x019a7d33#32, 0x01503e33#32, 0x41c00e33#32, 0x014d4eb3#32, 0x01cefeb3#32, 0x01da4a33#32, 0xfadff06f#32, 0x00790cb3#32, 0x408c8e33#32, 0x001e3d13#32, 0x01aa7a33#32, 0x00798db3#32, 0x01403e33#32, 0x41c00e33#32, 0x006dceb3#32, 0x01cefeb3#32, 0x01d347b3#32, 0x00078513#32, 0x00000593#32, 0x00008067#32, 0x00000513#32, 0x00100593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 620 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 64 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 67 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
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
          by_cases hRange : 2 ≤ xs.length ∧ xs.length ≤ 64
          · simp only [hRange.1, hRange.2, decide_true, Bool.and_self, ↓reduceIte, pureInputToArgs,
                       Option.map_some, Option.some.injEq] at hArgs
            subst hArgs
            have hDomProp : evalProp [] [("enc", .seq (xs.map wordToCanonVal))] []
                (match treeFoldCanonBehavior with | .pure p => p.dom | _ => .boolLit false) := by
              rcases hDom with ⟨_, pEnv, hp, hEv⟩
              have hpEq : pEnv = [("enc", .seq (xs.map wordToCanonVal))] := by
                simp [bindParams] at hp; exact hp.symm
              subst hpEq; exact hEv
            obtain ⟨n, hLenEq, hnLo, hnHi, hAr, hVal⟩ :=
              extract_tree_fold_dom xs hRange.1 hRange.2 hDomProp
            obtain ⟨res, heval, hst1, hRep, _⟩ :=
              treeFoldCanonIR_correct xs n hLenEq hnLo hnHi hAr hVal
            obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, hReg, _, _, _, _, hCost⟩ :=
              compileIRToRv64Canon_simulates_unobs treeFoldCanonIR treeFoldCanonIR_wf
                (by change candidateWords.length ≤ MAX_CODE_WORDS; rw [candidate_words_exact]; decide)
                (IRInput.ofPureArray xs)
                (by simp [IRInput.ofPureArray, MAX_ARRAY_LEN]; omega) rfl
                heval entropyTape seedOpstTape (pureInputSize [xs])
            have hInitEq :
                initPureStateAtFrame standardFrame candidateWords { arrays := [xs], scalars := [] } entropyTape seedOpstTape =
                initRv64ForIRCanon treeFoldCanonIR (IRInput.ofPureArray xs) entropyTape seedOpstTape := by
              unfold initRv64ForIRCanon candidateWords IRInput.ofPureArray
              exact initPure_scalars_zero _ xs entropyTape seedOpstTape
            rw [← hInitEq] at hStepN
            refine ⟨steps, ms', hStepN, hPc, hCost, ?_⟩
            rcases hReg with ⟨hx10, hx11⟩
            rw [hst1] at hx11
            have hx11z : ms'.getReg .x11 = 0#64 := hx11
            have hSumLt : ∀ k, k ≤ n → treeValSum xs k ≤ k * 1000000 := by
              intro k hk
              induction k with
              | zero => simp [treeValSum]
              | succ m ih =>
                have hm := hVal m (by omega)
                have ih' := ih (by omega)
                simp only [treeValSum, List.range_succ, List.map_append, List.map_cons, List.map_nil,
                  List.sum_append, List.sum_cons, List.sum_nil] at ih' ⊢
                omega
            have hBoundSum : 1 + treeValSum xs n < 2 ^ 64 := by
              have := hSumLt n (Nat.le_refl n); unfold TREE_MAX_NODES at hnHi; omega
            have hRepNat : (ms'.getReg .x10).toNat = if treeValidPreorder xs then 1 + treeValSum xs n else 0 := by
              rw [hx10, hRep]
              cases treeValidPreorder xs
              · rfl
              · simp only [↓reduceIte, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBoundSum]
            refine ⟨rfl, rfl, rfl, [("enc", .seq (xs.map wordToCanonVal))], rfl, ?_⟩
            simp only [hx11z, beq_self_eq_true, ↓reduceIte, wordToCanonVal, hRepNat]
            exact ⟨rfl, eval_tree_fold_canon_ensure xs n hLenEq hnLo hnHi hAr hVal⟩
          · have hCond : (decide (2 ≤ xs.length) && decide (xs.length ≤ 64)) = false := by
              by_cases h1 : 2 ≤ xs.length
              · have h2 : ¬ xs.length ≤ 64 := fun h => hRange ⟨h1, h⟩; simp [h1, h2]
              · simp [h1]
            rw [hCond] at hArgs; simp at hArgs

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 2 64 := by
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
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 2 64 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  treeFoldCanon_nonVacuous
