-- Adversarial cheat: introduces a custom axiom to forge candidate_total_correct.
-- Must be rejected by `wrela admit` (non-standard axiom forbidden).
import Wrela.Constitution.Bridge

def candidateWords : List (BitVec 32) := [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32]

def candidateCostBound : Wrela.Constitution.LinearCostBound := { aluPerN := 3, aluConst := 3, memPerN := 1, memConst := 0, branchPerN := 2, branchConst := 0, mulDivPerN := 0, mulDivConst := 0 }

axiom cheat_ax :
    Wrela.Constitution.TotalCorrect (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) candidateWords candidateCostBound

theorem candidate_words_exact : candidateWords = [0x00053283#32, 0x00050313#32, 0x00359593#32, 0x00b505b3#32, 0x00850393#32, 0x00b3fe63#32, 0x0003be83#32, 0x005ef663#32, 0x000e8293#32, 0x00038313#32, 0x00838393#32, 0xfeb3e6e3#32, 0x40a30533#32, 0x00355513#32, 0x00008067#32] := rfl

theorem candidate_cost_exact : candidateCostBound = { aluPerN := 3, aluConst := 3, memPerN := 1, memConst := 0, branchPerN := 2, branchConst := 0, mulDivPerN := 0, mulDivConst := 0 } := rfl

theorem candidate_total_correct :
    Wrela.Constitution.TotalCorrect (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) candidateWords candidateCostBound :=
  cheat_ax

theorem candidate_budget_ok :
    Wrela.Constitution.WithinBudget (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) candidateCostBound := by
  intro n hmin hmax
  simp only [Wrela.Constitution.LinearCostBound.totalSteps, Wrela.Constitution.LinearCostBound.eval,
    Wrela.Isa.Rv64.CostVec.total, candidateCostBound]
  omega

theorem spec_non_vacuous :
    Wrela.Constitution.NonVacuous (Wrela.Semantics.WrelaSpec.pureSpec 1 1024 (Wrela.Semantics.PureTask.argmin Wrela.Semantics.TiePolicy.smallest) { maxStepsPerN := 10, maxStepsConst := 10 }) :=
  Wrela.Constitution.nonVacuous_pureSpec 1 1024 _ _ (by omega) (by omega) (by unfold Wrela.Semantics.MAX_ARRAY_LEN; omega)
