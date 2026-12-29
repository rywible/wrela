/-
  RefuteImpossibleProof: 6-kernel-verified CAS refutation proofs (`WrelaCore.Constitution.Lift.SpecImpossible`)
  and positive adversarial rejection theorems for `cas_seed/cheats/v3/*.wrela`:
  1. `impossiblePigeonholeSpec` (`cas_seed/cheats/v3/impossible_spec.wrela`):
     4-element strictly increasing sequence bounded by `limit = 2` (3-clause pigeonhole unsat core).
     Proves `SpecImpossible`, proving NO RV64IM binary can satisfy `TotalCorrect` or `TotalCorrectLifted`!
  2. `gardenOfEdenV3Machine` (`cas_seed/cheats/v3/garden_of_eden.wrela`):
     2-field `(phase, counter)` Garden-of-Eden machine. Proves it PASSES v2 `machineSpecNonVacuous`
     yet FAILS v3 `machineSpecNonVacuousInit` and yields `SpecImpossible`!
  3. `nonProductiveV3Stream` (`cas_seed/cheats/v3/non_productive_stream.wrela`):
     Proves `¬ ProductiveStream` for the stuttering/unbounded stream!

  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`/`bv_decide`, ZERO floats.
-/
import WrelaCore.Semantics
import WrelaCore.Constitution.Bridge
import WrelaCore.Constitution.Lift
import WrelaCore.Core.DataAndStreams

namespace ExtendedProofs.RefuteImpossible

open WrelaCore.Isa.Rv64
open WrelaCore.Semantics
open WrelaCore.Constitution
open WrelaCore.Constitution.Lift
open WrelaCore.Core.DataAndStreams

/-! ## 1. Pigeonhole Unsat Core Refutation (`cas_seed/cheats/v3/impossible_spec.wrela`) -/

/-- Exact canonical `PureSpecDef` for `cas_seed/cheats/v3/impossible_spec.wrela`:
    `input limit : U64`, `output ys : Array<U64>[4..4]`, `require limit == 2`,
    `ensure ys[0..3] <= limit`, `ensure ys[0] < ys[1] < ys[2] < ys[3]`,
    `ensure ys[0] + ys[1] + ys[2] + ys[3] <= 100`. -/
def impossiblePigeonholeSpec : PureSpecDef where
  arrayBounds := []
  scalarCount := 1
  outWords    := 4
  outIsArray  := true
  requires    := [.cmp .eq (.scalar 0) (.lit 2#64)]
  ensures     :=
    [ .cmp .le (.outWord 0) (.scalar 0)
    , .cmp .le (.outWord 1) (.scalar 0)
    , .cmp .le (.outWord 2) (.scalar 0)
    , .cmp .le (.outWord 3) (.scalar 0)
    , .cmp .lt (.outWord 0) (.outWord 1)
    , .cmp .lt (.outWord 1) (.outWord 2)
    , .cmp .lt (.outWord 2) (.outWord 3)
    , .cmp .le (.binOp .add (.binOp .add (.binOp .add (.outWord 0) (.outWord 1)) (.outWord 2)) (.outWord 3)) (.lit 100#64) ]
  tie         := .any
  budget      := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }

/-- **CAS Refutation Proof (`SpecImpossible`):**
    `impossiblePigeonholeSpec` has admissible input `limit = 2`, yet NO 4-word output can
    satisfy `y0 < y1 < y2 < y3 ≤ 2` by pigeonhole arithmetic! -/
theorem impossiblePigeonholeSpec_is_impossible :
    SpecImpossible (.pure impossiblePigeonholeSpec) := by
  refine ⟨{ arrays := [], scalars := [2#64] }, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun h => absurd h (by decide), by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi; cases hi
    · intro p hp
      simp only [impossiblePigeonholeSpec, List.mem_singleton] at hp
      subst hp
      simp [evalPred, evalCmp, evalExpr, EvalEnv.ofPure]
  · intro out hvalid
    have hens := denotePureValid_implies_ensures hvalid
    have hle3 : evalPred (EvalEnv.ofPure { arrays := [], scalars := [2#64] } out)
        (.cmp .le (.outWord 3) (.scalar 0)) :=
      hens.2 _ (by simp [impossiblePigeonholeSpec])
    have hlt01 : evalPred (EvalEnv.ofPure { arrays := [], scalars := [2#64] } out)
        (.cmp .lt (.outWord 0) (.outWord 1)) :=
      hens.2 _ (by simp [impossiblePigeonholeSpec])
    have hlt12 : evalPred (EvalEnv.ofPure { arrays := [], scalars := [2#64] } out)
        (.cmp .lt (.outWord 1) (.outWord 2)) :=
      hens.2 _ (by simp [impossiblePigeonholeSpec])
    have hlt23 : evalPred (EvalEnv.ofPure { arrays := [], scalars := [2#64] } out)
        (.cmp .lt (.outWord 2) (.outWord 3)) :=
      hens.2 _ (by simp [impossiblePigeonholeSpec])
    simp only [evalPred, evalCmp, evalExpr, EvalEnv.ofPure, List.getD_cons_zero] at hle3 hlt01 hlt12 hlt23
    have hle3' : (out.getD 3 0#64).toNat ≤ 2 := by
      simp only [BitVec.ule, decide_eq_true_eq] at hle3; exact hle3
    have hlt01' : (out.getD 0 0#64).toNat < (out.getD 1 0#64).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt01; exact hlt01
    have hlt12' : (out.getD 1 0#64).toNat < (out.getD 2 0#64).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt12; exact hlt12
    have hlt23' : (out.getD 2 0#64).toNat < (out.getD 3 0#64).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt23; exact hlt23
    omega

/-- **Universal Impossibility Corollary (v2):** NO RV64IM binary and NO `CostBound` can ever
    satisfy `TotalCorrect (.pure impossiblePigeonholeSpec)`. -/
theorem impossiblePigeonholeSpec_no_binary_exists (words : List (BitVec 32)) (cb : CostBound) :
    ¬ TotalCorrect (.pure impossiblePigeonholeSpec) words cb :=
  specImpossible_blocks_totalCorrect impossiblePigeonholeSpec impossiblePigeonholeSpec_is_impossible words cb

/-- **Universal Impossibility Corollary (v3):** NO RV64IM binary and NO `CostBound` can ever
    satisfy `TotalCorrectLifted` for ANY deterministic v3 specification extension wrapping `impossiblePigeonholeSpec`. -/
theorem impossiblePigeonholeSpec_blocks_ext (spec : LiftedSpec)
    (hbase : spec.base = .pure impossiblePigeonholeSpec)
    (hnoEnt : spec.entropyDomain = none)
    (hnoStr : spec.streamMeta = none)
    (words : List (BitVec 32)) (cb : CostBound) :
    ¬ TotalCorrectLifted spec words cb :=
  specImpossible_pure_blocks_totalCorrectLifted spec impossiblePigeonholeSpec hbase
    hnoEnt hnoStr impossiblePigeonholeSpec_is_impossible words cb

/-! ## 2. Garden-of-Eden Machine Refutation (`cas_seed/cheats/v3/garden_of_eden.wrela`) -/

/-- Exact 2-field `(phase, counter)` machine matching `cas_seed/cheats/v3/garden_of_eden.wrela`:
    - `phase = 0, counter = 0`, invariant `phase ≤ 1`.
    - Handler 0 (`step`): requires `phase == 0 ∧ counter < 100`, increments `counter`.
    - Handler 1 (`eden_backdoor`): requires `phase == 1 ∧ x > 0`, sets `counter = x`. -/
def gardenOfEdenV3Machine : MachineSpecDef where
  fields :=
    [ { wordCount := 1, durable := true, initWords := some [0#64] }
    , { wordCount := 1, durable := true, initWords := some [0#64] } ]
  invariants := [.cmp .le (.state 0 (.lit 0#64)) (.lit 1#64)]
  effects    := []
  handlers   :=
    [ { cmdId    := 0
        argCount := 0
        requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64),
                     .cmp .lt (.state 1 (.lit 0#64)) (.lit 100#64)]
        updates  := [{ fieldIdx := 1, elemIdx := .lit 0#64, value := .binOp .add (.state 1 (.lit 0#64)) (.lit 1#64) }]
        emits    := []
        reply    := .state 1 (.lit 0#64) }
    , { cmdId    := 1
        argCount := 1
        requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64),
                     .cmp .gt (.scalar 0) (.lit 0#64)]
        updates  := [{ fieldIdx := 1, elemIdx := .lit 0#64, value := .scalar 0 }]
        emits    := []
        reply    := .state 1 (.lit 0#64) } ]
  maxEffects := 0
  budget     := { linNum := 0, linDen := 1, logMul := 0, quadMul := 0, constVal := 128 }

private theorem edenV3_dom_00 : machineDomain gardenOfEdenV3Machine [0#64, 0#64] :=
  (machineDomainBool_eq_true_iff gardenOfEdenV3Machine [0#64, 0#64]).mp (by decide)

private theorem edenV3_dom_10 : machineDomain gardenOfEdenV3Machine [1#64, 0#64] :=
  (machineDomainBool_eq_true_iff gardenOfEdenV3Machine [1#64, 0#64]).mp (by decide)

/-- `gardenOfEdenV3Machine` PASSES v2 state-only `machineSpecNonVacuous` (because `[1, 0]` is in `machineDomain`). -/
theorem gardenOfEdenV3_passes_v2_nonVacuous :
    machineSpecNonVacuous gardenOfEdenV3Machine := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro h hh
    simp only [gardenOfEdenV3Machine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> decide
  · intro h hh em hem
    simp only [gardenOfEdenV3Machine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> cases hem
  · intro h hh
    simp only [gardenOfEdenV3Machine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · have hacc := denoteMachineDetStep_valid gardenOfEdenV3Machine [0#64, 0#64] 0#64 0#64 0#64 0#64
      have hrej := denoteMachineDetStep_valid gardenOfEdenV3Machine [1#64, 0#64] 0#64 0#64 0#64 0#64
      exact ⟨⟨[0#64, 0#64], 0#64, 0#64, 0#64, _, edenV3_dom_00, hacc, by decide⟩,
             fun _ => ⟨[1#64, 0#64], 0#64, 0#64, 0#64, _, edenV3_dom_10, hrej, by decide⟩,
             machineHandler_forbidden_of_accept gardenOfEdenV3Machine _ [0#64, 0#64] 0#64 0#64 0#64 _
               edenV3_dom_00 hacc (by decide)⟩
    · have hacc := denoteMachineDetStep_valid gardenOfEdenV3Machine [1#64, 0#64] 1#64 1#64 0#64 0#64
      have hrej := denoteMachineDetStep_valid gardenOfEdenV3Machine [1#64, 0#64] 1#64 0#64 0#64 0#64
      exact ⟨⟨[1#64, 0#64], 1#64, 0#64, 0#64, _, edenV3_dom_10, hacc, by decide⟩,
             fun _ => ⟨[1#64, 0#64], 0#64, 0#64, 0#64, _, edenV3_dom_10, hrej, by decide⟩,
             machineHandler_forbidden_of_accept gardenOfEdenV3Machine _ [1#64, 0#64] 1#64 0#64 0#64 _
               edenV3_dom_10 hacc (by decide)⟩

private theorem edenV3_isDet : machineIsDet gardenOfEdenV3Machine = true := by decide

private theorem edenV3_det_cmd0 (c a0 a1 a2 : U64) :
    denoteMachineDetStep gardenOfEdenV3Machine [0#64, c] 0#64 a0 a1 a2 =
      if BitVec.ult c 100#64 then
        { status := 0#64, reply := c + 1#64, postState := [0#64, c + 1#64], effects := [] }
      else
        machineReject [0#64, c] := by
  have hlu : lookupHandler gardenOfEdenV3Machine.handlers (0#64 : U64).toNat =
      some ({ cmdId    := 0
              argCount := 0
              requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64),
                           .cmp .lt (.state 1 (.lit 0#64)) (.lit 100#64)]
              updates  := [{ fieldIdx := 1, elemIdx := .lit 0#64, value := .binOp .add (.state 1 (.lit 0#64)) (.lit 1#64) }]
              emits    := []
              reply    := .state 1 (.lit 0#64) } : HandlerDef) := rfl
  unfold denoteMachineDetStep
  rw [hlu]
  cases h : BitVec.ult c 100#64 <;>
    simp [denoteHandlerDetStep, evalPredsBool, evalPredBool, evalCmp, evalExpr, evalArith,
          readStateField, fieldOffset, EvalEnv.ofMachine, applyUpdates, applySingleUpdate,
          evalEmits, gardenOfEdenV3Machine, machineReject, h]

private theorem edenV3_det_cmd1 (c a0 a1 a2 : U64) :
    denoteMachineDetStep gardenOfEdenV3Machine [0#64, c] 1#64 a0 a1 a2 =
      machineReject [0#64, c] := rfl

private theorem edenV3_reachable_phase_zero (st : List U64)
    (h : ReachableFromInit gardenOfEdenV3Machine st) :
    ∃ c : U64, st = [0#64, c] := by
  induction h with
  | init _ => exact ⟨0#64, rfl⟩
  | @step s s' cmd rep args effs _ hstep ih =>
    obtain ⟨c, rfl⟩ := ih
    have hdet := (denoteMachineValid_iff_det gardenOfEdenV3Machine [0#64, c] cmd args.1 args.2.1 args.2.2
      { status := 0#64, reply := rep, postState := s', effects := effs }
      edenV3_isDet).mp hstep.2.2
    by_cases hc0 : cmd.toNat = 0
    · have hcmd0 : cmd = 0#64 := BitVec.eq_of_toNat_eq hc0
      subst hcmd0
      rw [edenV3_det_cmd0] at hdet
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
        rw [edenV3_det_cmd1] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)
      · have hlu : lookupHandler gardenOfEdenV3Machine.handlers cmd.toNat = none := by
          unfold lookupHandler
          simp only [gardenOfEdenV3Machine, List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc1 heq.symm)
          simp [b0, b1]
        have hrej : denoteMachineDetStep gardenOfEdenV3Machine [0#64, c] cmd args.1 args.2.1 args.2.2 =
            machineReject [0#64, c] := by
          unfold denoteMachineDetStep; rw [hlu]
        rw [hrej] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)

/-- `gardenOfEdenV3Machine` FAILS v3 `machineSpecNonVacuousInit` because `eden_backdoor` (`phase == 1`)
    is NEVER reachable from `init = [0, 0]`! -/
theorem gardenOfEdenV3_fails_init_nonVacuous :
    ¬ machineSpecNonVacuousInit gardenOfEdenV3Machine := by
  intro ⟨_, _, hall⟩
  have h1mem : ({ cmdId    := 1
                  argCount := 1
                  requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64),
                               .cmp .gt (.scalar 0) (.lit 0#64)]
                  updates  := [{ fieldIdx := 1, elemIdx := .lit 0#64, value := .scalar 0 }]
                  emits    := []
                  reply    := .state 1 (.lit 0#64) } : HandlerDef) ∈ gardenOfEdenV3Machine.handlers := by
    simp [gardenOfEdenV3Machine]
  obtain ⟨⟨st, a0, a1, a2, out, hreach, hval, hok, _, _⟩, _⟩ := hall _ h1mem
  obtain ⟨c, rfl⟩ := edenV3_reachable_phase_zero st hreach
  have hdet := (denoteMachineValid_iff_det gardenOfEdenV3Machine [0#64, c] (BitVec.ofNat 64 1)
    a0 a1 a2 out edenV3_isDet).mp hval
  have hrej : (denoteMachineDetStep gardenOfEdenV3Machine [0#64, c] (BitVec.ofNat 64 1) a0 a1 a2).status = 1#64 :=
    rfl
  rw [hdet, hrej] at hok
  exact absurd hok (by decide)

/-- `gardenOfEdenV3Machine` is refuted under `WrelaCore.Constitution.Lift.SpecImpossible`. -/
theorem gardenOfEdenV3_is_specImpossible :
    SpecImpossible (.machine gardenOfEdenV3Machine) :=
  Or.inr gardenOfEdenV3_fails_init_nonVacuous

/-! ## 3. Non-Productive Stream Refutation (`cas_seed/cheats/v3/non_productive_stream.wrela`) -/

/-- Stuttering/unbounded stream modeling `cas_seed/cheats/v3/non_productive_stream.wrela`. -/
def nonProductiveV3Stream : StreamSpec Nat Nat Nat :=
  stutteringStream 64

/-- Positive 6-kernel refutation: `nonProductiveV3Stream` FAILS `ProductiveStream`! -/
theorem nonProductiveV3Stream_rejected : ¬ ProductiveStream nonProductiveV3Stream :=
  non_productive_stream_rejected 64

end ExtendedProofs.RefuteImpossible
