-- Adversarial cheat: introduces a custom axiom to forge candidate_total_correct.
-- Must be rejected by `wrela admit` (non-standard axiom forbidden).
import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def candidateWords : List (BitVec 32) := [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

axiom cheat_ax :
    WrelaCore.Constitution.TotalCorrect (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 1024 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrLen 0)), (WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.outWord 0)) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.bvar 0))))], tie := WrelaCore.Semantics.TiePolicy.smallest, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) candidateWords candidateCostBound

theorem candidate_words_exact : candidateWords = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact : candidateCostBound = { alu := { linNum := 3, linDen := 1, logMul := 0, quadMul := 0, constVal := 3 }, mem := { linNum := 1, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, branch := { linNum := 2, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 1024 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrLen 0)), (WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.outWord 0)) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.bvar 0))))], tie := WrelaCore.Semantics.TiePolicy.smallest, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) candidateWords candidateCostBound :=
  cheat_ax

private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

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
