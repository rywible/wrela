-- Adversarial cheat: valid 2-instruction RV64I implementation of `partial_vacuous.wrela`
-- (`LD x10, 0(x10); JALR x0, x1, 0`). `candidate_words_exact`, `candidate_cost_exact`,
-- `candidate_total_correct`, and `candidate_budget_ok` are ALL genuinely proven without sorry,
-- but `spec_non_vacuous` is mathematically FALSE (for `len(xs) >= 2`, the implication
-- `(len(xs) == 1) -> (y == xs[0])` is vacuously satisfied by EVERY `y`), so it cannot be
-- proven without `sorry` and MUST be rejected by `wrela admit`!
import WrelaCore.Constitution.Bridge

open WrelaCore.Semantics
open WrelaCore.Isa.Rv64
open WrelaCore.Constitution

def candidateWords : List (BitVec 32) := [0x00053503#32, 0x00008067#32]

def candidateCostBound : WrelaCore.Constitution.CostBound := { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } }

theorem candidate_words_exact : candidateWords = [0x00053503#32, 0x00008067#32] := rfl

theorem candidate_cost_exact : candidateCostBound = { alu := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 }, mem := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, branch := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 1 }, mulDiv := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 0 } } := rfl

private theorem mk_step_reg {s : MachineState} {rd : Reg} {v pc' : Word} {c : CostVec}
    (hrd : rd ≠ .x0) (hstep : step s = some (((s.setReg rd v).setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = if r = rd then v else s.getReg r) :=
  ⟨_, hstep, rfl, by simp, by simp, by simp, fun r => by by_cases h : r = rd <;> simp [h, hrd]⟩

private theorem mk_step_pc {s : MachineState} {pc' : Word} {c : CostVec}
    (hstep : step s = some ((s.setPC pc').addCost c)) :
    ∃ s', step s = some s' ∧ s'.pc = pc' ∧ s'.code = s.code ∧ s'.mem = s.mem ∧
      s'.cost = s.cost + c ∧ (∀ r, s'.getReg r = s.getReg r) :=
  ⟨_, hstep, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem ceilDiv_one (x : Nat) : ceilDiv x 1 = x := by unfold ceilDiv; simp

private theorem add_zero_imm (x : Word) : x + BitVec.signExtend 64 0#12 = x := by
  apply BitVec.eq_of_toNat_eq
  have h0 : (BitVec.signExtend 64 0#12).toNat = 0 := rfl
  rw [BitVec.toNat_add, h0, Nat.add_zero, Nat.mod_eq_of_lt x.isLt]

theorem candidate_total_correct :
    WrelaCore.Constitution.TotalCorrect (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 16 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.imp (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.lit 0#64))))], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) candidateWords candidateCostBound := by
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
        have hb0 := hbounds 0 (by decide) (by simp [ha]); simp only [ha, List.getElem_cons_zero] at hb0
        have h1len : 1 ≤ xs.length := by omega
        have hmax : xs.length ≤ MAX_ARRAY_LEN := by omega
        have hinp : inp = { arrays := [xs], scalars := [] } := by cases inp; simp_all
        rw [hinp]
        let s0 := initPureState candidateWords { arrays := [xs], scalars := [] }
        have hc0 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * 0)) = some (encode (.LD .x10 .x10 0#12)) := by
          rw [loadWords_at CODE_BASE candidateWords 0 (by decide)]; rfl
        have hc1 : loadWords CODE_BASE candidateWords (CODE_BASE + BitVec.ofNat 64 (4 * 1)) = some (encode (.JALR .x0 .x1 0#12)) := by
          rw [loadWords_at CODE_BASE candidateWords 1 (by decide)]; rfl
        obtain ⟨s1, hs1, hp1', hcd1', _, hco1, hr1⟩ := mk_step_reg (by decide)
          (step_LD s0 .x10 .x10 0#12 (by simp only [s0, initPureState_code, initPureState_pc]; exact hc0)
            (by simp only [s0, initPureState_x10, add_zero_imm]; exact inBase_valid_dword 0 (by unfold MAX_ARRAY_LEN; omega)))
        have hp1 : s1.pc = CODE_BASE + 4#64 := by rw [hp1']; rfl
        have hx1_1 : s1.getReg .x1 = HALT_ADDR := by simp [hr1, s0]
        have hs2r := step_JALR s1 .x0 .x1 0#12 (by rw [hcd1', hp1]; exact hc1) (by rw [hx1_1]; rfl)
        simp only [MachineState.setReg_x0] at hs2r
        obtain ⟨s2, hs2, hp2', _, _, hco2, hr2⟩ := mk_step_pc hs2r
        refine ⟨2, s2, by change stepN 2 s0 = some s2; rw [stepN_cons 1 s0 s1 hs1, stepN_cons 0 s1 s2 hs2, stepN_zero],
          by rw [hp2', hx1_1]; rfl,
          by rw [hco2, hco1]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [s0, pureInputSize, CostBound.eval, AxisBound.eval, candidateCostBound, ceilDiv_one],
          rfl, ?_⟩
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
        intro _
        simp only [Bool.false_eq_true, ↓reduceIte, evalPred, evalExpr, evalCmp, EvalEnv.ofPure, List.getD_cons_zero]
        have hx10 : s2.getReg .x10 = xs[0]'(by omega) := by
          rw [hr2, hr1]; simp only [↓reduceIte, s0, initPureState_mem, initPureState_x10, add_zero_imm]
          have hfl : ([xs] : List (List Word)).flatten = xs := by simp
          have h0' : IN_BASE = IN_BASE + BitVec.ofNat 64 (8 * 0) := by apply BitVec.eq_of_toNat_eq; simp
          rw [hfl, h0']; exact readDword_initPureMem xs 0 (by omega) hmax
        have h0n : (0#64 : Word).toNat = 0 := rfl
        rw [hx10, h0n, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, beq_self_eq_true]

theorem candidate_budget_ok :
    WrelaCore.Constitution.WithinBudget (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 16 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.imp (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.lit 0#64))))], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) candidateCostBound := by
  refine ⟨by decide, by decide, fun n hmin hmax => ?_⟩
  simp only [CostBound.totalSteps, CostBound.eval, CostVec.total, AxisBound.eval,
    BudgetExpr.eval, candidateCostBound, ceilDiv_one]
  omega

-- Mathematically FALSE for `xs.length ≥ 2`: cannot be proven without `sorry`!
theorem spec_non_vacuous :
    WrelaCore.Constitution.NonVacuous (WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [{ minLen := 1, maxLen := 16 }], scalarCount := 0, outWords := 1, outIsArray := false, requires := [], ensures := [(WrelaCore.Semantics.WPred.imp (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.arrLen 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.arrElem 0 (WrelaCore.Semantics.WExpr.lit 0#64))))], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 10, linDen := 1, logMul := 0, quadMul := 0, constVal := 10 } }) := by
  sorry
