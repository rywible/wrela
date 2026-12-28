/-
  refute_garden_of_eden/Solution.lean:
  Exact 6-kernel CAS refutation proof (`WrelaCore.Constitution.Lift.SpecImpossible`)
  for `cas_seed/cheats/v3/garden_of_eden.wrela` matching the EXACT Challenge.lean
  emitted by `crates/wrela-spec` (`emit_wrela_spec_lean` + `emit_refute_challenge_lean`).

  Proves that every state reachable from `init = [0, 0]` maintains `phase == 0`, so
  handler `eden_backdoor` (`cmdId = 1`, requiring `phase == 1`) is unreachable and
  fails `machineSpecNonVacuousInit`, yielding `SpecImpossible`.

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Constitution.Lift

namespace RefuteGardenOfEdenProof

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.Lift

private abbrev targetMachine : MachineSpecDef :=
  { fields :=
      [ { wordCount := 1, durable := true, initWords := some [0#64] }
      , { wordCount := 1, durable := true, initWords := some [0#64] } ]
    invariants := [WPred.cmp CmpOp.le (WExpr.state 0 (WExpr.lit 0#64)) (WExpr.lit 1#64)]
    effects := []
    handlers :=
      [ { cmdId := 0
          argCount := 0
          requires :=
            [ WPred.cmp CmpOp.eq (WExpr.state 0 (WExpr.lit 0#64)) (WExpr.lit 0#64)
            , WPred.cmp CmpOp.lt (WExpr.state 1 (WExpr.lit 0#64)) (WExpr.lit 100#64) ]
          pick := none
          postReqs := []
          updates :=
            [{ fieldIdx := 1
               elemIdx := WExpr.lit 0#64
               value := WExpr.binOp ArithOp.add (WExpr.state 1 (WExpr.lit 0#64)) (WExpr.lit 1#64) }]
          emits := []
          reply := WExpr.state 1 (WExpr.lit 0#64) }
      , { cmdId := 1
          argCount := 1
          requires :=
            [ WPred.cmp CmpOp.eq (WExpr.state 0 (WExpr.lit 0#64)) (WExpr.lit 1#64)
            , WPred.cmp CmpOp.gt (WExpr.scalar 0) (WExpr.lit 0#64) ]
          pick := none
          postReqs := []
          updates :=
            [{ fieldIdx := 1
               elemIdx := WExpr.lit 0#64
               value := WExpr.scalar 0 }]
          emits := []
          reply := WExpr.state 1 (WExpr.lit 0#64) } ]
    maxEffects := 0
    budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } }

private theorem eden_isDet : machineIsDet targetMachine = true := by decide

private theorem eden_det_cmd0 (c a0 a1 a2 : U64) :
    denoteMachineDetStep targetMachine [0#64, c] 0#64 a0 a1 a2 =
      if BitVec.ult c 100#64 then
        { status := 0#64, reply := c + 1#64, postState := [0#64, c + 1#64], effects := [] }
      else
        machineReject [0#64, c] := by
  have hlu : lookupHandler targetMachine.handlers (0#64 : U64).toNat =
      some ({ cmdId := 0
              argCount := 0
              requires :=
                [ WPred.cmp CmpOp.eq (WExpr.state 0 (WExpr.lit 0#64)) (WExpr.lit 0#64)
                , WPred.cmp CmpOp.lt (WExpr.state 1 (WExpr.lit 0#64)) (WExpr.lit 100#64) ]
              pick := none
              postReqs := []
              updates :=
                [{ fieldIdx := 1
                   elemIdx := WExpr.lit 0#64
                   value := WExpr.binOp ArithOp.add (WExpr.state 1 (WExpr.lit 0#64)) (WExpr.lit 1#64) }]
              emits := []
              reply := WExpr.state 1 (WExpr.lit 0#64) } : HandlerDef) := rfl
  unfold denoteMachineDetStep
  rw [hlu]
  cases h : BitVec.ult c 100#64 <;>
    simp [denoteHandlerDetStep, evalPredsBool, evalPredBool, evalCmp, evalExpr, evalArith,
          readStateField, fieldOffset, EvalEnv.ofMachine, applyUpdates, applySingleUpdate,
          evalEmits, machineReject, h]

private theorem eden_det_cmd1 (c a0 a1 a2 : U64) :
    denoteMachineDetStep targetMachine [0#64, c] 1#64 a0 a1 a2 =
      machineReject [0#64, c] := rfl

private theorem eden_reachable_phase_zero (st : List U64)
    (h : ReachableFromInit targetMachine st) :
    ∃ c : U64, st = [0#64, c] := by
  induction h with
  | init _ => exact ⟨0#64, rfl⟩
  | @step s s' cmd rep args effs _ hstep ih =>
    obtain ⟨c, rfl⟩ := ih
    have hdet := (denoteMachineValid_iff_det targetMachine [0#64, c] cmd args.1 args.2.1 args.2.2
      { status := 0#64, reply := rep, postState := s', effects := effs }
      eden_isDet).mp hstep.2.2
    by_cases hc0 : cmd.toNat = 0
    · have hcmd0 : cmd = 0#64 := BitVec.eq_of_toNat_eq hc0
      subst hcmd0
      rw [eden_det_cmd0] at hdet
      cases hlt : BitVec.ult c 100#64 with
      | false =>
        simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)
      | true =>
        simp only [hlt, ↓reduceIte] at hdet
        exact ⟨c + 1#64, congrArg MachineOutput.postState hdet⟩
    · by_cases hc1 : cmd.toNat = 1
      · have hcmd1 : cmd = 1#64 := BitVec.eq_of_toNat_eq hc1
        subst hcmd1
        rw [eden_det_cmd1] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)
      · have hlu : lookupHandler targetMachine.handlers cmd.toNat = none := by
          unfold lookupHandler
          simp only [List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc1 heq.symm)
          simp [b0, b1]
        have hrej : denoteMachineDetStep targetMachine [0#64, c] cmd args.1 args.2.1 args.2.2 =
            machineReject [0#64, c] := by
          unfold denoteMachineDetStep; rw [hlu]
        rw [hrej] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)

private theorem refute_aux : SpecImpossible (WrelaSpec.machine targetMachine) := by
  apply Or.inr
  intro ⟨_, _, hall⟩
  have hmem :
      ({ cmdId := 1
         argCount := 1
         requires :=
           [ WPred.cmp CmpOp.eq (WExpr.state 0 (WExpr.lit 0#64)) (WExpr.lit 1#64)
           , WPred.cmp CmpOp.gt (WExpr.scalar 0) (WExpr.lit 0#64) ]
         pick := none
         postReqs := []
         updates :=
           [{ fieldIdx := 1
              elemIdx := WExpr.lit 0#64
              value := WExpr.scalar 0 }]
         emits := []
         reply := WExpr.state 1 (WExpr.lit 0#64) } : HandlerDef) ∈ targetMachine.handlers := by
    simp
  obtain ⟨⟨st, a0, a1, a2, out, hreach, hval, hok, _, _⟩, _⟩ := hall _ hmem
  obtain ⟨c, rfl⟩ := eden_reachable_phase_zero st hreach
  have hdet := (denoteMachineValid_iff_det targetMachine [0#64, c] 1#64 a0 a1 a2 out eden_isDet).mp hval
  rw [eden_det_cmd1] at hdet
  have hst : out.status = 1#64 := congrArg MachineOutput.status hdet
  rw [hok] at hst
  exact absurd hst (by decide)

end RefuteGardenOfEdenProof

theorem spec_impossible :
    WrelaCore.Constitution.Lift.SpecImpossible ((WrelaCore.Semantics.WrelaSpec.machine { fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }, { wordCount := 1, durable := true, initWords := some [0#64] }], invariants := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.le (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64))], effects := [], handlers := [{ cmdId := 0, argCount := 0, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 0#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.lt (WrelaCore.Semantics.WExpr.state 1 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 100#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 1, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.binOp WrelaCore.Semantics.ArithOp.add (WrelaCore.Semantics.WExpr.state 1 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64)) }], emits := [], reply := (WrelaCore.Semantics.WExpr.state 1 (WrelaCore.Semantics.WExpr.lit 0#64)) }, { cmdId := 1, argCount := 1, requires := [(WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.eq (WrelaCore.Semantics.WExpr.state 0 (WrelaCore.Semantics.WExpr.lit 0#64)) (WrelaCore.Semantics.WExpr.lit 1#64)), (WrelaCore.Semantics.WPred.cmp WrelaCore.Semantics.CmpOp.gt (WrelaCore.Semantics.WExpr.scalar 0) (WrelaCore.Semantics.WExpr.lit 0#64))], pick := none, postReqs := [], updates := [{ fieldIdx := 1, elemIdx := (WrelaCore.Semantics.WExpr.lit 0#64), value := (WrelaCore.Semantics.WExpr.scalar 0) }], emits := [], reply := (WrelaCore.Semantics.WExpr.state 1 (WrelaCore.Semantics.WExpr.lit 0#64)) }], maxEffects := 0, budget := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 } })) :=
  RefuteGardenOfEdenProof.refute_aux
