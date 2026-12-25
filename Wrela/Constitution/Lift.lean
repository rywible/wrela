/-
  Wrela.Constitution.Lift: Non-breaking Core IR evolution, conservative v2→v3 receipt lifting
  (`TotalCorrect_v2 → TotalCorrect_v3`), reachability-from-`init` non-vacuity blocking
  Garden-of-Eden unreachable handlers, and CAS refutation proofs (`SpecImpossible`).

  Zero `sorry`, zero custom axioms, zero floats, zero `native_decide`/`bv_decide`.
-/
import Wrela.Semantics
import Wrela.Constitution.Bridge
import Wrela.Core.HyperProbReflect

namespace Wrela.Constitution.Lift

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Core.HyperProbReflect

/-! ============================================================================
    Section 1: Reachability-from-`init` Non-Vacuity (`ReachableFromInit`)
    ============================================================================ -/

/-- Canonical initial word vector of a single `StateFieldSpec`, honoring `initWords`
    (truncated/zero-padded to exact length `f.wordCount`) and defaulting to all-zeros
    when `initWords = none`. -/
def fieldInitWords (f : StateFieldSpec) : List U64 :=
  match f.initWords with
  | some ws => (List.range f.wordCount).map (fun k => ws.getD k 0#64)
  | none    => List.replicate f.wordCount 0#64

@[simp]
theorem fieldInitWords_length (f : StateFieldSpec) :
    (fieldInitWords f).length = f.wordCount := by
  unfold fieldInitWords
  cases f.initWords <;> simp

/-- Canonical flattened initial state of a stateful machine constructed from `StateFieldSpec.initWords`. -/
def machineInitState (d : MachineSpecDef) : List U64 :=
  (d.fields.map fieldInitWords).flatten

theorem machineInitState_length (d : MachineSpecDef) :
    (machineInitState d).length = machineStateLen d := by
  unfold machineInitState machineStateLen
  suffices ∀ (fs : List StateFieldSpec),
      (fs.map fieldInitWords).flatten.length = (fs.map (·.wordCount)).sum from
    this d.fields
  intro fs
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp [ih]

/-- Relational single-step machine transition predicate over `Wrela.Semantics.denoteMachineValid`:
    `(st, cmd, args) ↦ (st', rep, effs)` for some valid status word (`0#64` accept or `1#64` reject). -/
def machineStepRel (d : MachineSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  ∃ status : U64,
    denoteMachineValid d st cmd args.1 args.2.1 args.2.2
      { status := status, reply := rep, postState := st', effects := effs }

/-- Accepting relational single-step machine transition (`status = 0#64`). -/
def machineAcceptStepRel (d : MachineSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  denoteMachineValid d st cmd args.1 args.2.1 args.2.2
    { status := 0#64, reply := rep, postState := st', effects := effs }

theorem machineAcceptStepRel_implies_stepRel {d : MachineSpecDef} {st st' : List U64}
    {cmd rep : U64} {args : U64 × U64 × U64} {effs : List EffectRecord}
    (h : machineAcceptStepRel d st cmd args st' rep effs) :
    machineStepRel d st cmd args st' rep effs :=
  ⟨0#64, h⟩

/-- Inductive reachability from `machineInitState d` via finite sequences of valid accepting
    handler transitions whose intermediate states all satisfy `machineDomain d`. -/
inductive ReachableFromInit (d : MachineSpecDef) : List U64 → Prop where
  | init (hdom : machineDomain d (machineInitState d)) :
      ReachableFromInit d (machineInitState d)
  | step {st st' : List U64} {cmd rep : U64} {args : U64 × U64 × U64}
      {effs : List EffectRecord}
      (hreach : ReachableFromInit d st)
      (hstep : machineAcceptStepRel d st cmd args st' rep effs)
      (hdom' : machineDomain d st') :
      ReachableFromInit d st'

/-- Every state reachable from `init` satisfies `machineDomain d`. -/
theorem reachableFromInit_domain {d : MachineSpecDef} {st : List U64}
    (h : ReachableFromInit d st) : machineDomain d st := by
  cases h with
  | init hdom => exact hdom
  | step _ _ hdom' => exact hdom'

/-- Helper step constructor driven directly by computable `denoteMachineDetStep`. -/
theorem reachableFromInit_detStep {d : MachineSpecDef} {st : List U64}
    (cmd a0 a1 a2 : U64)
    (hreach : ReachableFromInit d st)
    (hok : (denoteMachineDetStep d st cmd a0 a1 a2).status = 0#64)
    (hdom' : machineDomain d (denoteMachineDetStep d st cmd a0 a1 a2).postState) :
    ReachableFromInit d (denoteMachineDetStep d st cmd a0 a1 a2).postState := by
  have hval := denoteMachineDetStep_valid d st cmd a0 a1 a2
  cases hout : denoteMachineDetStep d st cmd a0 a1 a2 with
  | mk status reply postState effects =>
    rw [hout] at hval hok hdom'
    dsimp only at hok hdom'
    subst hok
    exact ReachableFromInit.step (args := (a0, a1, a2)) hreach hval hdom'

/-- Concrete handler call entry used in constructive reachability traces. -/
structure HandlerCall where
  cmd : U64
  a0  : U64 := 0#64
  a1  : U64 := 0#64
  a2  : U64 := 0#64
  deriving DecidableEq, BEq, Repr

/-- Computable boolean decision procedure for `machineDomain d st`. -/
def machineDomainBool (d : MachineSpecDef) (st : List U64) : Bool :=
  decide (st.length = machineStateLen d) &&
  decide (machineStateLen d ≤ MAX_ARRAY_LEN) &&
  decide (d.maxEffects ≤ MAX_EFFECTS) &&
  evalPredsBool (EvalEnv.ofMachine d.fields st st [] []) d.invariants

theorem machineDomainBool_eq_true_iff (d : MachineSpecDef) (st : List U64) :
    machineDomainBool d st = true ↔ machineDomain d st := by
  unfold machineDomainBool machineDomain
  simp only [Bool.and_eq_true, decide_eq_true_eq, evalPredsBool_eq_true_iff, and_assoc]

/-- Execute a concrete list of accepting handler calls starting from `curSt`, checking
    at every step that `status = 0#64` and `machineDomainBool d postState = true`. -/
def execTraceFrom (d : MachineSpecDef) : List U64 → List HandlerCall → Option (List U64)
  | curSt, [] => some curSt
  | curSt, call :: rest =>
    let out := denoteMachineDetStep d curSt call.cmd call.a0 call.a1 call.a2
    if out.status == 0#64 && machineDomainBool d out.postState then
      execTraceFrom d out.postState rest
    else
      none

/-- Constructive trace checker: returns `true` iff `machineInitState d` is in `machineDomain d`
    and executing `trace` from `machineInitState d` succeeds at every step and reaches `targetSt`. -/
def validTraceFromInit (d : MachineSpecDef) (trace : List HandlerCall) (targetSt : List U64) : Bool :=
  if machineDomainBool d (machineInitState d) then
    execTraceFrom d (machineInitState d) trace == some targetSt
  else
    false

private theorem execTraceFrom_preserves_reachable (d : MachineSpecDef)
    (trace : List HandlerCall) (curSt targetSt : List U64)
    (hreach : ReachableFromInit d curSt)
    (hexec : execTraceFrom d curSt trace = some targetSt) :
    ReachableFromInit d targetSt := by
  induction trace generalizing curSt with
  | nil =>
    simp only [execTraceFrom, Option.some.injEq] at hexec
    subst hexec
    exact hreach
  | cons call rest ih =>
    unfold execTraceFrom at hexec
    dsimp only at hexec
    split at hexec
    · next hcond =>
      rw [Bool.and_eq_true, beq_iff_eq] at hcond
      have hdom' := (machineDomainBool_eq_true_iff d _).mp hcond.2
      have hreach' := reachableFromInit_detStep call.cmd call.a0 call.a1 call.a2 hreach hcond.1 hdom'
      exact ih _ hreach' hexec
    · cases hexec

/-- Soundness of constructive trace checker `validTraceFromInit`:
    any trace accepted by `validTraceFromInit` proves `ReachableFromInit d targetSt`. -/
theorem validTraceFromInit_implies_reachable (d : MachineSpecDef)
    (trace : List HandlerCall) (targetSt : List U64)
    (h : validTraceFromInit d trace targetSt = true) :
    ReachableFromInit d targetSt := by
  unfold validTraceFromInit at h
  split at h
  · next hinit =>
    rw [beq_iff_eq] at h
    have hdom0 := (machineDomainBool_eq_true_iff d (machineInitState d)).mp hinit
    exact execTraceFrom_preserves_reachable d trace (machineInitState d) targetSt
      (ReachableFromInit.init hdom0) h
  · exact Bool.noConfusion h

/-- Strengthened v3+ machine non-vacuity blocking unreachable "Garden-of-Eden" handlers:
    requires v2 `machineSpecNonVacuous d`, valid `machineInitState d`, and that EVERY handler
    admits an accepting transition from a state `st` that is `ReachableFromInit d st`. -/
def machineSpecNonVacuousInit (d : MachineSpecDef) : Prop :=
  machineSpecNonVacuous d ∧
  machineDomain d (machineInitState d) ∧
  ∀ h ∈ d.handlers,
    ∃ st a0 a1 a2 out,
      ReachableFromInit d st ∧
      denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
      out.status = 0#64

/-! ### Concrete Garden-of-Eden Counterexample & Positive Multi-Step Witness -/

/-- Concrete Garden-of-Eden machine:
    - State: single field `phase : U64`, `initWords := some [0#64]`, invariant `phase ≤ 1`.
    - Handler `0` (`stay`): requires `phase == 0`, keeps `phase = 0`.
    - Handler `1` (`eden`): requires `phase == 1`, keeps `phase = 1`, replies `42`.
    State `[1#64]` satisfies `machineDomain` (so v2 `machineSpecNonVacuous` PASSES!),
    yet `[1#64]` is unreachable from `init = [0#64]` (so `machineSpecNonVacuousInit` FAILS!). -/
def gardenOfEdenMachine : MachineSpecDef where
  fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }]
  invariants := [.cmp .le (.state 0 (.lit 0#64)) (.lit 1#64)]
  effects := []
  handlers :=
    [{ cmdId    := 0
       argCount := 0
       requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)]
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 0#64 }]
       emits    := []
       reply    := .lit 0#64 },
     { cmdId    := 1
       argCount := 0
       requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64)]
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
       emits    := []
       reply    := .lit 42#64 }]
  maxEffects := 0
  budget := { linNum := 0, linDen := 1, constVal := 32 }

private theorem gardenOfEden_dom_0 : machineDomain gardenOfEdenMachine [0#64] :=
  (machineDomainBool_eq_true_iff gardenOfEdenMachine [0#64]).mp (by decide)

private theorem gardenOfEden_dom_1 : machineDomain gardenOfEdenMachine [1#64] :=
  (machineDomainBool_eq_true_iff gardenOfEdenMachine [1#64]).mp (by decide)

/-- The Garden-of-Eden machine PASSES v2 `machineSpecNonVacuous` because `[1#64]` is in `machineDomain`. -/
theorem gardenOfEden_passes_v2_nonVacuous :
    machineSpecNonVacuous gardenOfEdenMachine := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro h hh
    simp only [gardenOfEdenMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> decide
  · intro h hh em hem
    simp only [gardenOfEdenMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> cases hem
  · intro h hh
    simp only [gardenOfEdenMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · -- Handler 0 (`stay`): accepts at [0], rejects at [1]
      have hacc := denoteMachineDetStep_valid gardenOfEdenMachine [0#64] 0#64 0#64 0#64 0#64
      have haccSt : (denoteMachineDetStep gardenOfEdenMachine [0#64] 0#64 0#64 0#64 0#64).status = 0#64 := by
        decide
      have hrej := denoteMachineDetStep_valid gardenOfEdenMachine [1#64] 0#64 0#64 0#64 0#64
      have hrejSt : (denoteMachineDetStep gardenOfEdenMachine [1#64] 0#64 0#64 0#64 0#64).status = 1#64 := by
        decide
      refine ⟨⟨[0#64], 0#64, 0#64, 0#64, _, gardenOfEden_dom_0, hacc, haccSt⟩,
              fun _ => ⟨[1#64], 0#64, 0#64, 0#64, _, gardenOfEden_dom_1, hrej, hrejSt⟩,
              machineHandler_forbidden_of_accept gardenOfEdenMachine _ [0#64] 0#64 0#64 0#64 _
                gardenOfEden_dom_0 hacc haccSt⟩
    · -- Handler 1 (`eden`): accepts at [1], rejects at [0]
      have hacc := denoteMachineDetStep_valid gardenOfEdenMachine [1#64] 1#64 0#64 0#64 0#64
      have haccSt : (denoteMachineDetStep gardenOfEdenMachine [1#64] 1#64 0#64 0#64 0#64).status = 0#64 := by
        decide
      have hrej := denoteMachineDetStep_valid gardenOfEdenMachine [0#64] 1#64 0#64 0#64 0#64
      have hrejSt : (denoteMachineDetStep gardenOfEdenMachine [0#64] 1#64 0#64 0#64 0#64).status = 1#64 := by
        decide
      refine ⟨⟨[1#64], 0#64, 0#64, 0#64, _, gardenOfEden_dom_1, hacc, haccSt⟩,
              fun _ => ⟨[0#64], 0#64, 0#64, 0#64, _, gardenOfEden_dom_0, hrej, hrejSt⟩,
              machineHandler_forbidden_of_accept gardenOfEdenMachine _ [1#64] 0#64 0#64 0#64 _
                gardenOfEden_dom_1 hacc haccSt⟩

private theorem gardenOfEden_isDet : machineIsDet gardenOfEdenMachine = true := by decide

private theorem gardenOfEden_reachable_eq_zero (st : List U64)
    (h : ReachableFromInit gardenOfEdenMachine st) : st = [0#64] := by
  induction h with
  | init _ => rfl
  | @step s s' cmd rep args effs _ hstep _ ih =>
    subst ih
    have hdet := (denoteMachineValid_iff_det gardenOfEdenMachine [0#64] cmd args.1 args.2.1 args.2.2
      { status := 0#64, reply := rep, postState := s', effects := effs }
      gardenOfEden_isDet).mp hstep
    by_cases hc0 : cmd.toNat = 0
    · have hstep0 : denoteMachineDetStep gardenOfEdenMachine [0#64] cmd args.1 args.2.1 args.2.2 =
          { status := 0#64, reply := 0#64, postState := [0#64], effects := [] } := by
        unfold denoteMachineDetStep lookupHandler
        simp only [gardenOfEdenMachine, hc0]
        rfl
      rw [hstep0, MachineOutput.mk.injEq] at hdet
      exact hdet.2.2.1
    · by_cases hc1 : cmd.toNat = 1
      · have hstep1 : denoteMachineDetStep gardenOfEdenMachine [0#64] cmd args.1 args.2.1 args.2.2 =
            machineReject [0#64] := by
          unfold denoteMachineDetStep lookupHandler
          simp only [gardenOfEdenMachine, hc1]
          rfl
        rw [hstep1] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)
      · have hlu : lookupHandler gardenOfEdenMachine.handlers cmd.toNat = none := by
          unfold lookupHandler
          simp only [gardenOfEdenMachine, List.find?_cons, List.find?_nil]
          have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
          have b1 : (1 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc1 heq.symm)
          simp [b0, b1]
        have hstepN : denoteMachineDetStep gardenOfEdenMachine [0#64] cmd args.1 args.2.1 args.2.2 =
            machineReject [0#64] := by
          unfold denoteMachineDetStep; rw [hlu]
        rw [hstepN] at hdet
        have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
        exact absurd hst (by decide)

/-- The Garden-of-Eden machine FAILS v3 `machineSpecNonVacuousInit` because handler `1` (`eden`)
    can never accept from any state reachable from `init = [0#64]`. -/
theorem gardenOfEden_fails_init_nonVacuous :
    ¬ machineSpecNonVacuousInit gardenOfEdenMachine := by
  intro ⟨_, _, hall⟩
  have h1mem : ({ cmdId    := 1
                  argCount := 0
                  requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64)]
                  updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
                  emits    := []
                  reply    := .lit 42#64 } : HandlerDef) ∈ gardenOfEdenMachine.handlers := by
    simp [gardenOfEdenMachine]
  obtain ⟨st, a0, a1, a2, out, hreach, hval, hok⟩ := hall _ h1mem
  have hst0 : st = [0#64] := gardenOfEden_reachable_eq_zero st hreach
  subst hst0
  have hdet := (denoteMachineValid_iff_det gardenOfEdenMachine [0#64] (BitVec.ofNat 64 1)
    a0 a1 a2 out gardenOfEden_isDet).mp hval
  have hrej : (denoteMachineDetStep gardenOfEdenMachine [0#64] (BitVec.ofNat 64 1) a0 a1 a2).status = 1#64 :=
    rfl
  rw [hdet, hrej] at hok
  exact absurd hok (by decide)

/-- Positive multi-step reachable machine: handler `0` (`unlock`) transitions `phase: 0 → 1`,
    making handler `1` (`use`, requiring `phase == 1`) constructively reachable from `init = [0#64]`. -/
def unlockUseMachine : MachineSpecDef where
  fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }]
  invariants := [.cmp .le (.state 0 (.lit 0#64)) (.lit 1#64)]
  effects := []
  handlers :=
    [{ cmdId    := 0
       argCount := 0
       requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)]
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
       emits    := []
       reply    := .lit 1#64 },
     { cmdId    := 1
       argCount := 0
       requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64)]
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
       emits    := []
       reply    := .lit 42#64 }]
  maxEffects := 0
  budget := { linNum := 0, linDen := 1, constVal := 32 }

/-- Proved positive reachability-from-`init` witness using `validTraceFromInit_implies_reachable`. -/
theorem unlockUseMachine_passes_init_nonVacuous :
    machineSpecNonVacuousInit unlockUseMachine := by
  have hdom0 : machineDomain unlockUseMachine [0#64] :=
    (machineDomainBool_eq_true_iff unlockUseMachine [0#64]).mp (by decide)
  have hdom1 : machineDomain unlockUseMachine [1#64] :=
    (machineDomainBool_eq_true_iff unlockUseMachine [1#64]).mp (by decide)
  have hreach0 : ReachableFromInit unlockUseMachine [0#64] :=
    validTraceFromInit_implies_reachable unlockUseMachine [] [0#64] (by decide)
  have hreach1 : ReachableFromInit unlockUseMachine [1#64] :=
    validTraceFromInit_implies_reachable unlockUseMachine [{ cmd := 0#64 }] [1#64] (by decide)
  refine ⟨⟨by decide, ?_, by decide, ?_, ?_⟩, hdom0, ?_⟩
  · intro h hh
    simp only [unlockUseMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> decide
  · intro h hh em hem
    simp only [unlockUseMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> cases hem
  · intro h hh
    simp only [unlockUseMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · have hacc := denoteMachineDetStep_valid unlockUseMachine [0#64] 0#64 0#64 0#64 0#64
      have haccSt : (denoteMachineDetStep unlockUseMachine [0#64] 0#64 0#64 0#64 0#64).status = 0#64 := by decide
      have hrej := denoteMachineDetStep_valid unlockUseMachine [1#64] 0#64 0#64 0#64 0#64
      have hrejSt : (denoteMachineDetStep unlockUseMachine [1#64] 0#64 0#64 0#64 0#64).status = 1#64 := by decide
      exact ⟨⟨[0#64], 0#64, 0#64, 0#64, _, hdom0, hacc, haccSt⟩,
             fun _ => ⟨[1#64], 0#64, 0#64, 0#64, _, hdom1, hrej, hrejSt⟩,
             machineHandler_forbidden_of_accept unlockUseMachine _ [0#64] 0#64 0#64 0#64 _ hdom0 hacc haccSt⟩
    · have hacc := denoteMachineDetStep_valid unlockUseMachine [1#64] 1#64 0#64 0#64 0#64
      have haccSt : (denoteMachineDetStep unlockUseMachine [1#64] 1#64 0#64 0#64 0#64).status = 0#64 := by decide
      have hrej := denoteMachineDetStep_valid unlockUseMachine [0#64] 1#64 0#64 0#64 0#64
      have hrejSt : (denoteMachineDetStep unlockUseMachine [0#64] 1#64 0#64 0#64 0#64).status = 1#64 := by decide
      exact ⟨⟨[1#64], 0#64, 0#64, 0#64, _, hdom1, hacc, haccSt⟩,
             fun _ => ⟨[0#64], 0#64, 0#64, 0#64, _, hdom0, hrej, hrejSt⟩,
             machineHandler_forbidden_of_accept unlockUseMachine _ [1#64] 0#64 0#64 0#64 _ hdom1 hacc haccSt⟩
  · intro h hh
    simp only [unlockUseMachine, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact ⟨[0#64], 0#64, 0#64, 0#64, _, hreach0,
        denoteMachineDetStep_valid unlockUseMachine [0#64] 0#64 0#64 0#64 0#64, by decide⟩
    · exact ⟨[1#64], 0#64, 0#64, 0#64, _, hreach1,
        denoteMachineDetStep_valid unlockUseMachine [1#64] 1#64 0#64 0#64 0#64, by decide⟩

/-! ============================================================================
    Section 2: Non-Breaking Core IR Evolution & Conservative Lifting (v2 → v3)
    ============================================================================ -/

/-- Explicit declassification rule for a v3+ specification (Core #6). -/
structure DeclassifyRule where
  cmdId     : Nat
  guardPred : WPred
  released  : WExpr
  deriving Repr

/-- External service port contract (`extern` / `assume`, Core #4) marked `[ASSUMED]`. -/
structure ExternContract where
  portTag     : Nat
  atLeastOnce : Bool := true
  mayReorder  : Bool := false
  mayTimeout  : Bool := false
  postAssume  : List WPred := []
  deriving Repr

/-- Coinductive productive stream metadata (Core #1): bounded steps per emitted chunk. -/
structure StreamMeta where
  chunkWords       : Nat
  maxStepsPerChunk : Nat
  deriving DecidableEq, BEq, Repr

/-- Optional finite entropy-tape distribution and expected-steps budget (Core #7). -/
structure EntropyDomainSpec where
  tapeDist      : FinDist EntropyTape
  expectedBound : Option NNRat := none

/-- Optional 2-run trace-level hyperproperty clause over RV64IM execution (Core #6). -/
structure HyperPropClause where
  publicStateEq : MachineState → MachineState → Prop
  declassifyVal : MachineState → U64 := fun _ => 0#64
  extractPub    : MachineState → List U64
  enabled       : Bool := false

/-- Conservative v3+ specification extension wrapping a canonical v2 `Wrela.Semantics.WrelaSpec`
    with optional additive v3+ clauses. -/
structure WrelaSpecV3 where
  base                  : WrelaSpec
  secretFields          : List Nat := []
  declassifyRules       : List DeclassifyRule := []
  externContracts       : List ExternContract := []
  streamMeta            : Option StreamMeta := none
  entropyDomain         : Option EntropyDomainSpec := none
  hyperProp             : Option HyperPropClause := none
  initReachableRequired : Bool := false

/-- Additive obligation for declared secret state fields (vacuously `True` when empty). -/
def secretFieldsObligation (base : WrelaSpec) (secretFields : List Nat) : Prop :=
  if secretFields.isEmpty then True
  else
    match base with
    | .machine d => ∀ idx ∈ secretFields, idx < d.fields.length
    | .compose d => ∀ idx ∈ secretFields, idx < (composeAllFields d).length
    | .pure _    => True

/-- Additive obligation for external service contracts (`[ASSUMED]` ports, vacuously `True` when empty). -/
def externObligation (base : WrelaSpec) (externs : List ExternContract) : Prop :=
  if externs.isEmpty then True
  else
    match base with
    | .machine d =>
      ∀ ec ∈ externs, ec.portTag < 2 ^ 64 ∧ ∃ ed ∈ d.effects, ed.tag = ec.portTag
    | .compose d =>
      ∀ ec ∈ externs, ec.portTag < 2 ^ 64 ∧ ∃ ee ∈ d.exposedEffects, ee.extTag = ec.portTag
    | .pure _    => True

/-- Additive obligation for productive streams (vacuously `True` when `none`). -/
def streamObligation (sm : Option StreamMeta) (cb : CostBound) : Prop :=
  match sm with
  | none => True
  | some m =>
    1 ≤ m.chunkWords ∧
    1 ≤ m.maxStepsPerChunk ∧
    cb.totalSteps m.chunkWords ≤ m.maxStepsPerChunk

/-- Additive obligation for entropy-tape expected-steps bounds (vacuously `True` when `none`). -/
def entropyObligation (base : WrelaSpec) (ed : Option EntropyDomainSpec) (cb : CostBound) : Prop :=
  match ed with
  | none => True
  | some dom =>
    match dom.expectedBound with
    | none => True
    | some eb =>
      let sz :=
        match base with
        | .pure d    => (pureSizeRange d).2
        | .machine d => machineStateLen d
        | .compose d => composeStateLen d
      NNRat.le (expectedSteps dom.tapeDist (fun _ => cb.totalSteps sz)) eb

/-- Additive obligation for trace-level 2-run hyperproperties (vacuously `True` when `none` or disabled). -/
def hyperPropObligation (hp : Option HyperPropClause) (words : List InstWord) : Prop :=
  match hp with
  | none => True
  | some hc =>
    if hc.enabled then
      DeclassifyingNI
        (fun s1 s2 =>
          s1.code = loadWords CODE_BASE words ∧
          s2.code = loadWords CODE_BASE words ∧
          hc.publicStateEq s1 s2)
        hc.declassifyVal
        (Rv64RunOutcome id HALT_ADDR hc.extractPub)
    else
      True

/-- Additive obligation for `init`-reachability non-vacuity (vacuously `True` when `false`). -/
def initReachableObligation (base : WrelaSpec) (req : Bool) : Prop :=
  if req then
    match base with
    | .pure _    => True
    | .machine d => machineSpecNonVacuousInit d
    | .compose d => ∀ c ∈ d.children, machineSpecNonVacuousInit c
  else
    True

/-- Unified v3+ total correctness obligation conservatively extending v2 `TotalCorrect`. -/
def TotalCorrectV3 (spec : WrelaSpecV3) (words : List InstWord) (cb : CostBound) : Prop :=
  TotalCorrect spec.base words cb ∧
  secretFieldsObligation spec.base spec.secretFields ∧
  externObligation spec.base spec.externContracts ∧
  streamObligation spec.streamMeta cb ∧
  entropyObligation spec.base spec.entropyDomain cb ∧
  hyperPropObligation spec.hyperProp words ∧
  initReachableObligation spec.base spec.initReachableRequired

/-- Conservative embedding of any v2 `Wrela.Semantics.WrelaSpec` into `WrelaSpecV3`
    with trivial/empty v3+ additive clauses. -/
def liftSpecV2ToV3 (spec : Wrela.Semantics.WrelaSpec) : WrelaSpecV3 :=
  { base                  := spec
    secretFields          := []
    declassifyRules       := []
    externContracts       := []
    streamMeta            := none
    entropyDomain         := none
    hyperProp             := none
    initReachableRequired := false }

/-- Conservative lifting theorem (`TotalCorrect_v2 → TotalCorrect_v3`):
    every v2 verified binary receipt lifts losslessly to a v3+ verified receipt without
    re-proving the binary. -/
theorem totalCorrect_v2_to_v3 :
    ∀ (spec : Wrela.Semantics.WrelaSpec) (words : List (BitVec 32)) (cb : CostBound),
      TotalCorrect spec words cb → TotalCorrectV3 (liftSpecV2ToV3 spec) words cb := by
  intro spec words cb htc
  exact ⟨htc, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Soundness projection from v3+ back to v2 `TotalCorrect`. -/
theorem totalCorrect_v3_to_v2 (spec : WrelaSpecV3) (words : List (BitVec 32)) (cb : CostBound)
    (h : TotalCorrectV3 spec words cb) : TotalCorrect spec.base words cb :=
  h.1

/-- Exact conservative equivalence on lifted v2 specifications. -/
theorem totalCorrectV3_lift_iff (spec : Wrela.Semantics.WrelaSpec)
    (words : List (BitVec 32)) (cb : CostBound) :
    TotalCorrectV3 (liftSpecV2ToV3 spec) words cb ↔ TotalCorrect spec words cb :=
  ⟨totalCorrect_v3_to_v2 (liftSpecV2ToV3 spec) words cb, totalCorrect_v2_to_v3 spec words cb⟩

/-! ============================================================================
    Section 3: CAS Refutation Proofs (`SpecImpossible`)
    ============================================================================ -/

/-- Pure specification validity predicate (canonical alias for `denotePureValid`). -/
def pureSpecHolds (d : PureSpecDef) (inp : PureInput) (out : List U64) : Prop :=
  denotePureValid d inp out

/-- CAS Refutation Proof predicate (`SpecImpossible`):
    certifies that a specification is mathematically impossible / unsatisfiable:
    - `pure d`: there exists an admissible input admitting NO valid output.
    - `machine d`: either some admissible `(st, cmd, args)` admits NO valid transition, or
      `machineSpecNonVacuousInit d` fails (e.g., broken `init` or Garden-of-Eden handler).
    - `compose d`: `composeSpecNonVacuous d` fails. -/
def SpecImpossible : Wrela.Semantics.WrelaSpec → Prop
  | .pure d =>
    ∃ inp : PureInput, pureDomain d inp ∧ ∀ out : List U64, ¬ pureSpecHolds d inp out
  | .machine d =>
    (∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      machineDomain d st ∧
      ∀ st' rep effs, ¬ machineStepRel d st cmd args st' rep effs) ∨
    ¬ machineSpecNonVacuousInit d
  | .compose d =>
    ¬ composeSpecNonVacuous d

/-- Core CAS refutation soundness theorem:
    if `SpecImpossible (.pure d)` holds, then NO RV64IM binary `words` and NO `CostBound` `cb`
    can ever satisfy `TotalCorrect (.pure d) words cb`. -/
theorem specImpossible_blocks_totalCorrect (d : PureSpecDef)
    (himp : SpecImpossible (.pure d)) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrect (.pure d) words cb := by
  intro words cb htc
  obtain ⟨inp, hdom, hno⟩ := himp
  obtain ⟨_, _, hrun⟩ := htc
  obtain ⟨_, s', _, _, _, hvalid⟩ := hrun inp hdom
  exact hno _ hvalid

/-- A pure refutation also blocks `TotalCorrectV3` for any v3+ extension wrapping `.pure d`. -/
theorem specImpossible_pure_blocks_totalCorrectV3 (spec : WrelaSpecV3) (d : PureSpecDef)
    (hbase : spec.base = .pure d)
    (himp : SpecImpossible (.pure d)) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrectV3 spec words cb := by
  intro words cb htc3
  have htc : TotalCorrect (.pure d) words cb := by
    rw [← hbase]; exact htc3.1
  exact specImpossible_blocks_totalCorrect d himp words cb htc

/-- A dead-state machine refutation blocks `TotalCorrect (.machine d)` for every binary and bound. -/
theorem specImpossible_machine_dead_blocks_totalCorrect (d : MachineSpecDef)
    (hdead : ∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      machineDomain d st ∧
      ∀ st' rep effs, ¬ machineStepRel d st cmd args st' rep effs) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrect (.machine d) words cb := by
  intro words cb htc
  obtain ⟨st, cmd, ⟨a0, a1, a2⟩, hdom, hno⟩ := hdead
  obtain ⟨_, _, hrun⟩ := htc
  obtain ⟨_, s', _, _, _, _, _, hvalid⟩ := hrun st cmd a0 a1 a2 hdom
  exact hno
    (readOutWordsAt standardFrame.outBase s'.mem (machineStateLen d))
    (s'.getReg .x11)
    (readEffectsAt standardFrame.effectBase s'.mem (s'.getReg .x12).toNat)
    ⟨s'.getReg .x10, hvalid⟩

/-- Any machine `SpecImpossible (.machine d)` (dead transition OR failed `init`-reachability
    non-vacuity) blocks `TotalCorrectV3` whenever `initReachableRequired = true`. -/
theorem specImpossible_machine_blocks_totalCorrectV3 (d : MachineSpecDef)
    (spec : WrelaSpecV3)
    (hbase : spec.base = .machine d)
    (hreq : spec.initReachableRequired = true)
    (himp : SpecImpossible (.machine d)) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrectV3 spec words cb := by
  intro words cb htc3
  rcases himp with hdead | hnv
  · have htc : TotalCorrect (.machine d) words cb := by
      rw [← hbase]; exact htc3.1
    exact specImpossible_machine_dead_blocks_totalCorrect d hdead words cb htc
  · have hinit := htc3.2.2.2.2.2.2
    unfold initReachableObligation at hinit
    rw [hreq, hbase] at hinit
    exact hnv hinit

/-- Any composition `SpecImpossible (.compose d)` directly refutes `NonVacuous (.compose d)`. -/
theorem specImpossible_compose_blocks_nonVacuous (d : ComposeSpecDef)
    (himp : SpecImpossible (.compose d)) :
    ¬ NonVacuous (.compose d) :=
  himp

/-! ### Concrete Proved Refutation Witness Examples -/

/-- Concrete contradictory pure specification requiring `out[0] = 1` AND `out[0] = 2`. -/
def impossiblePureSpec : PureSpecDef where
  arrayBounds := []
  scalarCount := 0
  outWords    := 1
  outIsArray  := false
  requires    := []
  ensures     := [.cmp .eq (.outWord 0) (.lit 1#64),
                  .cmp .eq (.outWord 0) (.lit 2#64)]
  tie         := .any
  budget      := { linNum := 0, linDen := 1, constVal := 16 }

/-- Proved CAS refutation proof for `impossiblePureSpec`. -/
theorem impossiblePureSpec_is_impossible :
    SpecImpossible (.pure impossiblePureSpec) := by
  refine ⟨{ arrays := [], scalars := [] }, ?_, ?_⟩
  · refine ⟨by decide, by decide, fun _ => rfl, by decide, rfl, rfl, ?_, by decide, ?_⟩
    · intro i hi; cases hi
    · intro p hp; cases hp
  · intro out hvalid
    have hens := denotePureValid_implies_ensures hvalid
    have h1 : evalPred (EvalEnv.ofPure { arrays := [], scalars := [] } out)
        (.cmp .eq (.outWord 0) (.lit 1#64)) :=
      hens.2 _ (by simp [impossiblePureSpec])
    have h2 : evalPred (EvalEnv.ofPure { arrays := [], scalars := [] } out)
        (.cmp .eq (.outWord 0) (.lit 2#64)) :=
      hens.2 _ (by simp [impossiblePureSpec])
    simp only [evalPred, evalCmp, evalExpr, EvalEnv.ofPure, beq_iff_eq] at h1 h2
    have h12 : (1#64 : U64) = 2#64 := h1.symm.trans h2
    exact absurd h12 (by decide)

/-- Corollary: NO binary and NO `CostBound` can ever satisfy `TotalCorrect (.pure impossiblePureSpec)`. -/
theorem impossiblePureSpec_no_totalCorrect (words : List (BitVec 32)) (cb : CostBound) :
    ¬ TotalCorrect (.pure impossiblePureSpec) words cb :=
  specImpossible_blocks_totalCorrect impossiblePureSpec impossiblePureSpec_is_impossible words cb

/-- Corollary: `gardenOfEdenMachine` is refuted under v3 `SpecImpossible`. -/
theorem gardenOfEden_is_specImpossible :
    SpecImpossible (.machine gardenOfEdenMachine) :=
  Or.inr gardenOfEden_fails_init_nonVacuous

end Wrela.Constitution.Lift
