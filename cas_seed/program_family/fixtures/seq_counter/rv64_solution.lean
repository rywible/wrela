/-
  IR-backed 6-kernel RV64IM proof for `seq_counter`.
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
  WrelaCore.Core.Canonical.CanonBehavior.transition { name := "seq_counter", states := [{ durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "count", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 0) }, { durability := WrelaCore.Core.Canonical.CanonDurability.durable, name := "max_bound", ty := WrelaCore.Core.Canonical.CanonType.u64, initExpr := (WrelaCore.Core.Canonical.CanonExpr.u64Lit 10000) }], handlers := [{ name := "inc", params := [{ name := "delta", ty := WrelaCore.Core.Canonical.CanonType.u64 }], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "delta") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.sub (WrelaCore.Core.Canonical.CanonExpr.var "max_bound") (WrelaCore.Core.Canonical.CanonExpr.var "count"))), changes := ["count"], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.next "count")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.next "count") (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.add (WrelaCore.Core.Canonical.CanonExpr.old "count") (WrelaCore.Core.Canonical.CanonExpr.var "delta")))) }, { name := "read", params := [], okTy := WrelaCore.Core.Canonical.CanonType.u64, errTy := WrelaCore.Core.Canonical.CanonType.u64, dom := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), accept := (WrelaCore.Core.Canonical.CanonExpr.boolLit true), changes := [], emits := [], ensure := (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.eq (WrelaCore.Core.Canonical.CanonExpr.var "result") (WrelaCore.Core.Canonical.CanonExpr.old "count")) }], invariants := [(WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.and (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "count") (WrelaCore.Core.Canonical.CanonExpr.var "max_bound")) (WrelaCore.Core.Canonical.CanonExpr.binOp WrelaCore.Core.Canonical.CanonBinOp.le (WrelaCore.Core.Canonical.CanonExpr.var "max_bound") (WrelaCore.Core.Canonical.CanonExpr.u64Lit 1000000)))], conserves := [(WrelaCore.Core.Canonical.CanonExpr.var "max_bound")], releases := [] }

def canonicalDeploy : WrelaCore.Core.Canonical.CanonDeploy :=
  { checkerVersion := 1, target := "rv64im", stepBudget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 4096 }, maxEffects := 0, maxMemBytes := 4096, memoryMode := WrelaCore.Core.Canonical.CanonMemoryMode.privateMem, extraConstraints := [] }

noncomputable def candidateWords : List (BitVec 32) :=
  WrelaIRToRv64.compileIRToRv64Canon FamilyIRSpecLib.seqCounterIR

noncomputable def candidateCostBound : WrelaCore.Constitution.CostBound :=
  WrelaIRToRv64.irRv64CanonCostBound FamilyIRSpecLib.seqCounterIR

theorem candidate_words_exact :
  candidateWords = [0x00050193#32, 0x00080213#32, 0x40006837#32, 0x00000893#32, 0x00058293#32, 0x00060313#32, 0x00068393#32, 0x00070413#32, 0x00078493#32, 0x400086b7#32, 0x00000913#32, 0x00000993#32, 0x00000a13#32, 0x00000a93#32, 0x00000b13#32, 0x00000b93#32, 0x00000c13#32, 0x00000c93#32, 0x00000d13#32, 0x00000d93#32, 0x00000793#32, 0x00000913#32, 0x00100993#32, 0x00391e13#32, 0x01c18e33#32, 0x000e3a03#32, 0x00399e13#32, 0x01c18e33#32, 0x000e3a83#32, 0x00391e13#32, 0x01c20e33#32, 0x014e3023#32, 0x00399e13#32, 0x01c20e33#32, 0x015e3023#32, 0x41230e33#32, 0x001e3b13#32, 0x040b0663#32, 0x414a8bb3#32, 0x007bbe33#32, 0x001e4c13#32, 0x020c0463#32, 0x007a0a33#32, 0x00391e13#32, 0x01c20e33#32, 0x014e3023#32, 0x00000513#32, 0x000a0593#32, 0x00088613#32, 0x00008067#32, 0x0140006f#32, 0x00100513#32, 0x00098593#32, 0x00088613#32, 0x00008067#32, 0x0380006f#32, 0x41330e33#32, 0x001e3b13#32, 0x000b0c63#32, 0x00000513#32, 0x000a0593#32, 0x00088613#32, 0x00008067#32, 0x0180006f#32, 0x00200c93#32, 0x00100513#32, 0x000c8593#32, 0x00088613#32, 0x00008067#32, 0x00100513#32, 0x00000593#32, 0x00088613#32, 0x00008067#32] :=
  rfl

theorem candidate_cost_exact :
  candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 45 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 5 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 6 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } :=
  rfl

section Rv64MachineProof

theorem candidate_total_correct_aux :
    WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame
      canonicalBehavior candidateWords candidateCostBound := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    by rw [candidate_words_exact]; decide, by decide, by decide, ?_, ?_⟩
  · intro h hh
    simp at hh
    rcases hh with rfl | rfl
    · refine ⟨by decide, fun p hp => by simp at hp; subst hp; rfl, fun _ he => by cases he⟩
    · refine ⟨by decide, fun p hp => by simp at hp, fun _ he => by cases he⟩
  · intro st hIdx hh a0 a1 a2 entropyTape seedOpstTape
    dsimp only
    intro hStLen hInv _
    have hh' : hIdx < 2 := hh
    have hStLen' : st.length = 2 := hStLen
    obtain ⟨res, hev, hOutLen, hEffNil, hBin, hAcc, hRej⟩ :=
      seqCounterCanon_ir_refines_contract st hStLen' hIdx hh' a0 a1 a2 hInv
    obtain ⟨steps, ms', _, _, _, _, hStepN, hPc, ⟨hx10, hx11, hx12⟩, hOutW, hEffW, hEffBnd, _, hCost⟩ :=
      compileIRToRv64Canon_simulates_unobs seqCounterIR seqCounterIR_wf
        (by change candidateWords.length ≤ MAX_CODE_WORDS; rw [candidate_words_exact]; decide)
        (IRInput.ofMachine st (BitVec.ofNat 64 hIdx) a0 a1 a2)
        (by unfold IRInput.ofMachine MAX_ARRAY_LEN; simp; omega)
        (by simp [IRInput.ofMachine]) hev entropyTape seedOpstTape 2
    have hInitEq :
        initMachineStateAtFrame standardFrame candidateWords st (BitVec.ofNat 64 hIdx) a0 a1 a2 entropyTape seedOpstTape =
        initRv64ForIRCanon seqCounterIR (IRInput.ofMachine st (BitVec.ofNat 64 hIdx) a0 a1 a2) entropyTape seedOpstTape := rfl
    rw [← hInitEq] at hStepN
    have hOutMem : readOutWordsAt standardFrame.outBase ms'.mem 2 = res.outWords := by
      change readOutWords ms'.mem seqCounterIR.outWords = res.outWords; exact hOutW
    have hx12Nat : (ms'.getReg .x12).toNat = 0 := by rw [hx12, hEffNil]; rfl
    have hEffRead : readEffectsAt standardFrame.effectBase ms'.mem (ms'.getReg .x12).toNat = [] := by
      rw [hx12Nat]; rfl
    rcases hBin with hSt1 | hSt0
    · obtain ⟨hPostInv, hPostStep⟩ := hAcc hSt1
      have hx10z : ms'.getReg .x10 = 0#64 := by rw [hx10, hSt1]; rfl
      refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat]; decide,
        by rw [hEffRead]; rfl, ?_, ?_⟩
      · dsimp only [List.length]; rw [hOutMem]; exact hPostInv
      · dsimp only [List.length]; rw [hOutMem, hx10z, hx11]
        simp only [beq_self_eq_true, ↓reduceIte]
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> exact hPostStep
    · obtain ⟨hOutSame, hRejStep⟩ := hRej hSt0
      have hx10one : ms'.getReg .x10 = 1#64 := by rw [hx10, hSt0]; rfl
      refine ⟨steps, ms', [], hStepN, hPc, hCost, by rw [hx12Nat]; decide,
        by rw [hEffRead]; rfl, ?_, ?_⟩
      · dsimp only [List.length]; rw [hOutMem, hOutSame]; exact hInv
      · dsimp only [List.length]; rw [hOutMem, hOutSame, hx10one]
        simp only [show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rcases (show hIdx = 0 ∨ hIdx = 1 by omega) with rfl | rfl <;> exact hRejStep (ms'.getReg .x11)

theorem candidate_budget_ok_aux :
    WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy
      candidateWords candidateCostBound 2 2 := by
  refine ⟨rfl, by decide, rfl, by decide, ⟨by decide, by decide, by decide, by decide⟩,
          by decide, by decide, by decide, by decide, by decide,
          fun h hh => by simp at hh; rcases hh with rfl | rfl <;> decide, ?_, ?_⟩
  · intro n _ _
    simp [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
          CanonStepBudget.toAxisBound, ceilDiv, canonicalDeploy, candidate_cost_exact]
  · intro kv hkv; cases hkv

end Rv64MachineProof

theorem candidate_total_correct :
  WrelaCore.Core.Canonical.TotalCorrectRv64 WrelaCore.Constitution.standardFrame canonicalBehavior candidateWords candidateCostBound :=
  candidate_total_correct_aux

theorem candidate_budget_ok :
  WrelaCore.Core.Canonical.WithinBudgetRv64 canonicalBehavior canonicalDeploy candidateWords candidateCostBound 2 2 :=
  candidate_budget_ok_aux

theorem spec_non_vacuous :
  WrelaCore.Core.Canonical.NonVacuous canonicalBehavior :=
  seqCounterCanon_nonVacuous
