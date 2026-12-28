/-
  refute_impossible_spec/Solution.lean:
  Exact 6-kernel CAS refutation proof (`WrelaCore.Constitution.Lift.SpecImpossible`)
  for `cas_seed/cheats/v3/impossible_spec.wrela` matching the EXACT Challenge.lean
  emitted by `crates/wrela-spec` (`emit_wrela_spec_lean` + `emit_refute_challenge_lean`).

  Witness: `limit = 2#64` is admissible, yet any output `[y0, y1, y2, y3]` satisfying
  `forall i in 0..4: ys[i] <= 2` and `forall i in 0..3: ys[i] < ys[i + 1]` violates
  pigeonhole arithmetic (`y0 < y1 < y2 < y3 <= 2`).

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.Lift

namespace RefuteImpossibleSpecProof

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.Lift

private abbrev ysIteExpr : WExpr :=
  WExpr.ite (WPred.cmp CmpOp.lt (WExpr.bvar 0) (WExpr.lit 4#64))
    (WExpr.ite (WPred.cmp CmpOp.lt (WExpr.bvar 0) (WExpr.lit 2#64))
      (WExpr.ite (WPred.cmp CmpOp.lt (WExpr.bvar 0) (WExpr.lit 1#64))
        (WExpr.outWord 0) (WExpr.outWord 1))
      (WExpr.ite (WPred.cmp CmpOp.lt (WExpr.bvar 0) (WExpr.lit 3#64))
        (WExpr.outWord 2) (WExpr.outWord 3)))
    (WExpr.lit 0#64)

private abbrev targetPure : PureSpecDef :=
  { arrayBounds := []
    scalarCount := 1
    outWords := 4
    outIsArray := true
    requires := [WPred.cmp CmpOp.eq (WExpr.scalar 0) (WExpr.lit 2#64)]
    ensures :=
      [ WPred.forallR (WExpr.lit 0#64) (WExpr.lit 4#64)
          (WPred.cmp CmpOp.le ysIteExpr (WExpr.scalar 0))
      , WPred.forallR (WExpr.lit 0#64) (WExpr.lit 3#64)
          (WPred.cmp CmpOp.lt ysIteExpr
            (WExpr.letIn (WExpr.binOp ArithOp.add (WExpr.bvar 0) (WExpr.lit 1#64)) ysIteExpr))
      , WPred.cmp CmpOp.le
          (WExpr.binOp ArithOp.add
            (WExpr.binOp ArithOp.add
              (WExpr.binOp ArithOp.add (WExpr.outWord 0) (WExpr.outWord 1))
              (WExpr.outWord 2))
            (WExpr.outWord 3))
          (WExpr.lit 100#64) ]
    tie := TiePolicy.any
    budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }

private theorem refute_aux : SpecImpossible (WrelaSpec.pure targetPure) := by
  refine ⟨{ arrays := [], scalars := [2#64] }, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun h => absurd h (by decide), by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi; cases hi
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure]
  · intro out hvalid
    have hens := denotePureValid_implies_ensures hvalid
    have hforBound :
        evalPred (EvalEnv.ofPure { arrays := [], scalars := [2#64] } out)
          (WPred.forallR (WExpr.lit 0#64) (WExpr.lit 4#64)
            (WPred.cmp CmpOp.le ysIteExpr (WExpr.scalar 0))) :=
      hens.2 _ (List.Mem.head _)
    have hforInc :
        evalPred (EvalEnv.ofPure { arrays := [], scalars := [2#64] } out)
          (WPred.forallR (WExpr.lit 0#64) (WExpr.lit 3#64)
            (WPred.cmp CmpOp.lt ysIteExpr
              (WExpr.letIn (WExpr.binOp ArithOp.add (WExpr.bvar 0) (WExpr.lit 1#64)) ysIteExpr))) :=
      hens.2 _ (List.Mem.tail _ (List.Mem.head _))
    have h3 := hforBound 3 (by simp [evalExpr]) (by simp [evalExpr])
    have h01 := hforInc 0 (by simp [evalExpr]) (by simp [evalExpr])
    have h12 := hforInc 1 (by simp [evalExpr]) (by simp [evalExpr])
    have h23 := hforInc 2 (by simp [evalExpr]) (by simp [evalExpr])
    simp only [evalPred, evalPredBool, evalCmp, evalExpr, evalArith,
               EvalEnv.ofPure, EvalEnv.pushBVar, List.getD_cons_zero,
               BitVec.ule, BitVec.ult, decide_eq_true_eq] at h3 h01 h12 h23
    have h3' : (out.getD 3 0#64).toNat ≤ 2 := by simpa using h3
    have h01' : (out.getD 0 0#64).toNat < (out.getD 1 0#64).toNat := by simpa using h01
    have h12' : (out.getD 1 0#64).toNat < (out.getD 2 0#64).toNat := by simpa using h12
    have h23' : (out.getD 2 0#64).toNat < (out.getD 3 0#64).toNat := by simpa using h23
    omega

end RefuteImpossibleSpecProof

theorem spec_impossible :
    WrelaCore.Constitution.Lift.SpecImpossible ((WrelaCore.Semantics.WrelaSpec.pure { arrayBounds := [], scalarCount := 1, outWords := 4, outIsArray := true, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 2#64))], ensures := [(WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.lit 4#64) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 4#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 2#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.outWord 1)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 3#64)) (WrelaCore.Semantics.WExpr.outWord 2) (WrelaCore.Semantics.WExpr.outWord 3))) (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.scalar 0))), (WrelaCore.Semantics.WPred.forallR (WrelaCore.Semantics.WExpr.lit 0#64) (WrelaCore.Semantics.WExpr.lit 3#64) (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 4#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 2#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.outWord 1)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 3#64)) (WrelaCore.Semantics.WExpr.outWord 2) (WrelaCore.Semantics.WExpr.outWord 3))) (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.letIn (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 4#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 2#64)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 1#64)) (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.outWord 1)) (WrelaCore.Semantics.WExpr.ite (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.bvar 0) (WrelaCore.Semantics.WExpr.lit 3#64)) (WrelaCore.Semantics.WExpr.outWord 2) (WrelaCore.Semantics.WExpr.outWord 3))) (WrelaCore.Semantics.WExpr.lit 0#64))))), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.outWord 0) (WrelaCore.Semantics.WExpr.outWord 1)) (WrelaCore.Semantics.WExpr.outWord 2)) (WrelaCore.Semantics.WExpr.outWord 3)) (WrelaCore.Semantics.WExpr.lit 100#64))], tie := WrelaCore.Semantics.TiePolicy.any, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } })) :=
  RefuteImpossibleSpecProof.refute_aux
