/-
  Wrela.Constitution.Lift: Non-breaking Core IR evolution, conservative v2→v3 receipt lifting
  (`TotalCorrect_v2 → TotalCorrect_v3` & `WithinBudget_v2 → WithinBudget_v3`), strict
  BehaviorId / DeployId separation, reachability-from-`init` non-vacuity for both machines
  and compositions (blocking Garden-of-Eden handlers and dead reject guards), and non-vacuous
  CAS refutation proofs (`SpecImpossible`).

  Zero `sorry`, zero custom axioms, zero floats, zero `native_decide`/`bv_decide`.
-/
import Wrela.Semantics
import Wrela.Constitution.Bridge
import Wrela.Core.DataAndStreams
import Wrela.Core.HyperProbReflect

namespace Wrela.Constitution.Lift

open Wrela.Isa.Rv64
open Wrela.Semantics
open Wrela.Constitution
open Wrela.Core.DataAndStreams
open Wrela.Core.HyperProbReflect

/-! ============================================================================
    Section 1: Reachability-from-`init` Non-Vacuity (`ReachableFromInit` & `ComposeReachableFromInit`)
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
    `(st, cmd, args) ↦ (st', rep, effs)` enforcing post-state invariant preservation
    (`machineDomain d st'`) and bounded emitted effects (`effs.length ≤ d.maxEffects`),
    matching every semantic conjunct of `TotalCorrect (.machine d)` verbatim. -/
def machineStepRel (d : MachineSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  machineDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  ∃ status : U64,
    denoteMachineValid d st cmd args.1 args.2.1 args.2.2
      { status := status, reply := rep, postState := st', effects := effs }

/-- Accepting relational single-step machine transition (`status = 0#64`) enforcing
    `machineDomain d st' ∧ effs.length ≤ d.maxEffects`. -/
def machineAcceptStepRel (d : MachineSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  machineDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  denoteMachineValid d st cmd args.1 args.2.1 args.2.2
    { status := 0#64, reply := rep, postState := st', effects := effs }

theorem machineAcceptStepRel_implies_stepRel {d : MachineSpecDef} {st st' : List U64}
    {cmd rep : U64} {args : U64 × U64 × U64} {effs : List EffectRecord}
    (h : machineAcceptStepRel d st cmd args st' rep effs) :
    machineStepRel d st cmd args st' rep effs :=
  ⟨h.1, h.2.1, 0#64, h.2.2⟩

/-- Inductive reachability from `machineInitState d` via finite sequences of valid accepting
    handler transitions whose intermediate states all satisfy `machineDomain d` and bounded effects. -/
inductive ReachableFromInit (d : MachineSpecDef) : List U64 → Prop where
  | init (hdom : machineDomain d (machineInitState d)) :
      ReachableFromInit d (machineInitState d)
  | step {st st' : List U64} {cmd rep : U64} {args : U64 × U64 × U64}
      {effs : List EffectRecord}
      (hreach : ReachableFromInit d st)
      (hstep : machineAcceptStepRel d st cmd args st' rep effs) :
      ReachableFromInit d st'

/-- Every state reachable from `init` satisfies `machineDomain d`. -/
theorem reachableFromInit_domain {d : MachineSpecDef} {st : List U64}
    (h : ReachableFromInit d st) : machineDomain d st := by
  cases h with
  | init hdom => exact hdom
  | step _ hstep => exact hstep.1

/-- Helper step constructor driven directly by computable `denoteMachineDetStep`. -/
theorem reachableFromInit_detStep {d : MachineSpecDef} {st : List U64}
    (cmd a0 a1 a2 : U64)
    (hreach : ReachableFromInit d st)
    (hok : (denoteMachineDetStep d st cmd a0 a1 a2).status = 0#64)
    (hdom' : machineDomain d (denoteMachineDetStep d st cmd a0 a1 a2).postState)
    (heff' : (denoteMachineDetStep d st cmd a0 a1 a2).effects.length ≤ d.maxEffects) :
    ReachableFromInit d (denoteMachineDetStep d st cmd a0 a1 a2).postState := by
  have hval := denoteMachineDetStep_valid d st cmd a0 a1 a2
  cases hout : denoteMachineDetStep d st cmd a0 a1 a2 with
  | mk status reply postState effects =>
    rw [hout] at hval hok hdom' heff'
    dsimp only at hok hdom' heff'
    subst hok
    exact ReachableFromInit.step (args := (a0, a1, a2)) hreach ⟨hdom', heff', hval⟩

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
    at every step that `status = 0#64`, `machineDomainBool d postState = true`, and
    `effects.length ≤ d.maxEffects`. -/
def execTraceFrom (d : MachineSpecDef) : List U64 → List HandlerCall → Option (List U64)
  | curSt, [] => some curSt
  | curSt, call :: rest =>
    let out := denoteMachineDetStep d curSt call.cmd call.a0 call.a1 call.a2
    if out.status == 0#64 && machineDomainBool d out.postState &&
       decide (out.effects.length ≤ d.maxEffects) then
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
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      have hdom' := (machineDomainBool_eq_true_iff d _).mp hcond.1.2
      have hreach' := reachableFromInit_detStep call.cmd call.a0 call.a1 call.a2 hreach
        hcond.1.1 hdom' hcond.2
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

/-- Strengthened v3+ machine non-vacuity blocking BOTH unreachable "Garden-of-Eden" handlers
    AND dead reject guards (closing C1 + H2):
    - `machineSpecNonVacuous d` and valid `machineInitState d`,
    - EVERY handler admits an accepting transition (`status = 0#64`) from a state `st`
      satisfying `ReachableFromInit d st` whose post-state preserves `machineDomain d`
      and `out.effects.length ≤ d.maxEffects`, AND
    - EVERY guarded handler (`requires ≠ [] ∨ pick.isSome ∨ postReqs ≠ []`) ALSO admits a
      rejecting transition (`status = 1#64`) from a state `st` satisfying `ReachableFromInit d st`
      preserving `machineDomain d` and `out.effects.length ≤ d.maxEffects`! -/
def machineSpecNonVacuousInit (d : MachineSpecDef) : Prop :=
  machineSpecNonVacuous d ∧
  machineDomain d (machineInitState d) ∧
  ∀ h ∈ d.handlers,
    (∃ st a0 a1 a2 out,
      ReachableFromInit d st ∧
      denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
      out.status = 0#64 ∧
      machineDomain d out.postState ∧
      out.effects.length ≤ d.maxEffects) ∧
    ((h.requires ≠ [] ∨ h.pick.isSome ∨ h.postReqs ≠ []) →
      ∃ st a0 a1 a2 out,
        ReachableFromInit d st ∧
        denoteMachineValid d st (BitVec.ofNat 64 h.cmdId) a0 a1 a2 out ∧
        out.status = 1#64 ∧
        machineDomain d out.postState ∧
        out.effects.length ≤ d.maxEffects)

/-! ### Composite Reachability-from-`init` (`ComposeReachableFromInit`) — Closing H2 -/

/-- Canonical flattened initial state of a composition constructed by concatenating
    each child's `machineInitState`. -/
def composeInitState (d : ComposeSpecDef) : List U64 :=
  (d.children.map machineInitState).flatten

theorem composeInitState_length (d : ComposeSpecDef) :
    (composeInitState d).length = composeStateLen d := by
  unfold composeInitState composeStateLen
  suffices ∀ (cs : List MachineSpecDef),
      (cs.map machineInitState).flatten.length = (cs.map machineStateLen).sum from
    this d.children
  intro cs
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp [machineInitState_length c, ih]

/-- Relational single-step composition transition predicate over `Wrela.Semantics.denoteComposeValid`
    enforcing post-state invariant preservation (`composeDomain d st'`) and bounded exposed effects
    (`effs.length ≤ d.maxEffects`). -/
def composeStepRel (d : ComposeSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  composeDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  ∃ status : U64,
    denoteComposeValid d st cmd args.1 args.2.1 args.2.2
      { status := status, reply := rep, postState := st', effects := effs }

/-- Accepting relational single-step composition transition (`status = 0#64`). -/
def composeAcceptStepRel (d : ComposeSpecDef) (st : List U64) (cmd : U64)
    (args : U64 × U64 × U64) (st' : List U64) (rep : U64) (effs : List EffectRecord) : Prop :=
  composeDomain d st' ∧
  effs.length ≤ d.maxEffects ∧
  denoteComposeValid d st cmd args.1 args.2.1 args.2.2
    { status := 0#64, reply := rep, postState := st', effects := effs }

/-- Inductive reachability from `composeInitState d` via finite sequences of valid accepting
    composite transitions preserving `composeDomain d` and bounded exposed effects. -/
inductive ComposeReachableFromInit (d : ComposeSpecDef) : List U64 → Prop where
  | init (hdom : composeDomain d (composeInitState d)) :
      ComposeReachableFromInit d (composeInitState d)
  | step {st st' : List U64} {cmd rep : U64} {args : U64 × U64 × U64}
      {effs : List EffectRecord}
      (hreach : ComposeReachableFromInit d st)
      (hstep : composeAcceptStepRel d st cmd args st' rep effs) :
      ComposeReachableFromInit d st'

/-- Every composite state reachable from `composeInitState d` satisfies `composeDomain d`. -/
theorem composeReachableFromInit_domain {d : ComposeSpecDef} {st : List U64}
    (h : ComposeReachableFromInit d st) : composeDomain d st := by
  cases h with
  | init hdom => exact hdom
  | step _ hstep => exact hstep.1

/-- Strengthened v3+ composition non-vacuity enforcing reachability from `composeInitState d`
    for EVERY exposed handler's accepting witness AND (when guarded) rejecting witness,
    in addition to child-level `machineSpecNonVacuousInit`. -/
def composeSpecNonVacuousInit (d : ComposeSpecDef) : Prop :=
  composeSpecNonVacuous d ∧
  composeDomain d (composeInitState d) ∧
  (∀ c ∈ d.children, machineSpecNonVacuousInit c) ∧
  ∀ eh ∈ d.exposedHandlers,
    (∃ st a0 a1 a2 out,
      ComposeReachableFromInit d st ∧
      denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out ∧
      out.status = 0#64 ∧
      composeDomain d out.postState ∧
      out.effects.length ≤ d.maxEffects) ∧
    (composeHandlerHasGuards d eh →
      ∃ st a0 a1 a2 out,
        ComposeReachableFromInit d st ∧
        denoteComposeValid d st (BitVec.ofNat 64 eh.cmdId) a0 a1 a2 out ∧
        out.status = 1#64 ∧
        composeDomain d out.postState ∧
        out.effects.length ≤ d.maxEffects)

/-! ### Concrete Garden-of-Eden, Dead-Reject-Guard, and Positive Multi-Step Witnesses -/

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
    · have hacc := denoteMachineDetStep_valid gardenOfEdenMachine [0#64] 0#64 0#64 0#64 0#64
      have haccSt : (denoteMachineDetStep gardenOfEdenMachine [0#64] 0#64 0#64 0#64 0#64).status = 0#64 := by
        decide
      have hrej := denoteMachineDetStep_valid gardenOfEdenMachine [1#64] 0#64 0#64 0#64 0#64
      have hrejSt : (denoteMachineDetStep gardenOfEdenMachine [1#64] 0#64 0#64 0#64 0#64).status = 1#64 := by
        decide
      refine ⟨⟨[0#64], 0#64, 0#64, 0#64, _, gardenOfEden_dom_0, hacc, haccSt⟩,
              fun _ => ⟨[1#64], 0#64, 0#64, 0#64, _, gardenOfEden_dom_1, hrej, hrejSt⟩,
              machineHandler_forbidden_of_accept gardenOfEdenMachine _ [0#64] 0#64 0#64 0#64 _
                gardenOfEden_dom_0 hacc haccSt⟩
    · have hacc := denoteMachineDetStep_valid gardenOfEdenMachine [1#64] 1#64 0#64 0#64 0#64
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
  | @step s s' cmd rep args effs _ hstep ih =>
    subst ih
    have hdet := (denoteMachineValid_iff_det gardenOfEdenMachine [0#64] cmd args.1 args.2.1 args.2.2
      { status := 0#64, reply := rep, postState := s', effects := effs }
      gardenOfEden_isDet).mp hstep.2.2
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
  obtain ⟨⟨st, a0, a1, a2, out, hreach, hval, hok, _, _⟩, _⟩ := hall _ h1mem
  have hst0 : st = [0#64] := gardenOfEden_reachable_eq_zero st hreach
  subst hst0
  have hdet := (denoteMachineValid_iff_det gardenOfEdenMachine [0#64] (BitVec.ofNat 64 1)
    a0 a1 a2 out gardenOfEden_isDet).mp hval
  have hrej : (denoteMachineDetStep gardenOfEdenMachine [0#64] (BitVec.ofNat 64 1) a0 a1 a2).status = 1#64 :=
    rfl
  rw [hdet, hrej] at hok
  exact absurd hok (by decide)

/-- Concrete Dead-Reject-Guard machine (H2 counterexample):
    single handler `0` requires `phase == 0` and stays at `phase = 0` forever.
    Accepting is reachable from `init = [0#64]`, and rejecting exists at unreachable `[1#64]`,
    yet NO state reachable from `init = [0#64]` can EVER trigger the guard's rejection branch! -/
def deadRejectGuardMachine : MachineSpecDef where
  fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }]
  invariants := [.cmp .le (.state 0 (.lit 0#64)) (.lit 1#64)]
  effects := []
  handlers :=
    [{ cmdId    := 0
       argCount := 0
       requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)]
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 0#64 }]
       emits    := []
       reply    := .lit 7#64 }]
  maxEffects := 0
  budget := { linNum := 0, linDen := 1, constVal := 32 }

private theorem deadRejectGuard_isDet : machineIsDet deadRejectGuardMachine = true := by decide

private theorem deadRejectGuard_reachable_eq_zero (st : List U64)
    (h : ReachableFromInit deadRejectGuardMachine st) : st = [0#64] := by
  induction h with
  | init _ => rfl
  | @step s s' cmd rep args effs _ hstep ih =>
    subst ih
    have hdet := (denoteMachineValid_iff_det deadRejectGuardMachine [0#64] cmd args.1 args.2.1 args.2.2
      { status := 0#64, reply := rep, postState := s', effects := effs }
      deadRejectGuard_isDet).mp hstep.2.2
    by_cases hc0 : cmd.toNat = 0
    · have hstep0 : denoteMachineDetStep deadRejectGuardMachine [0#64] cmd args.1 args.2.1 args.2.2 =
          { status := 0#64, reply := 7#64, postState := [0#64], effects := [] } := by
        unfold denoteMachineDetStep lookupHandler
        simp only [deadRejectGuardMachine, hc0]
        rfl
      rw [hstep0, MachineOutput.mk.injEq] at hdet
      exact hdet.2.2.1
    · have hlu : lookupHandler deadRejectGuardMachine.handlers cmd.toNat = none := by
        unfold lookupHandler
        simp only [deadRejectGuardMachine, List.find?_cons, List.find?_nil]
        have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun heq => hc0 heq.symm)
        simp [b0]
      have hstepN : denoteMachineDetStep deadRejectGuardMachine [0#64] cmd args.1 args.2.1 args.2.2 =
          machineReject [0#64] := by
        unfold denoteMachineDetStep; rw [hlu]
      rw [hstepN] at hdet
      have hst : (0#64 : U64) = 1#64 := congrArg MachineOutput.status hdet
      exact absurd hst (by decide)

/-- Proved dead-reject-guard rejection (H2): `deadRejectGuardMachine` FAILS strengthened
    `machineSpecNonVacuousInit` because its guard `phase == 0` can never reject from any
    reachable state! -/
theorem deadRejectGuard_fails_init_nonVacuous :
    ¬ machineSpecNonVacuousInit deadRejectGuardMachine := by
  intro ⟨_, _, hall⟩
  have h0mem : ({ cmdId    := 0
                  argCount := 0
                  requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)]
                  updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 0#64 }]
                  emits    := []
                  reply    := .lit 7#64 } : HandlerDef) ∈ deadRejectGuardMachine.handlers := by
    simp [deadRejectGuardMachine]
  obtain ⟨_, hrejFn⟩ := hall _ h0mem
  obtain ⟨st, a0, a1, a2, out, hreach, hval, hrejSt, _, _⟩ :=
    hrejFn (Or.inl (by simp))
  have hst0 : st = [0#64] := deadRejectGuard_reachable_eq_zero st hreach
  subst hst0
  have hdet := (denoteMachineValid_iff_det deadRejectGuardMachine [0#64] 0#64 a0 a1 a2 out
    deadRejectGuard_isDet).mp hval
  have hacc : (denoteMachineDetStep deadRejectGuardMachine [0#64] 0#64 a0 a1 a2).status = 0#64 := rfl
  rw [hdet, hacc] at hrejSt
  exact absurd hrejSt (by decide)

/-- Positive multi-step reachable machine: handler `0` (`unlock`) transitions `phase: 0 → 1`,
    making handler `1` (`use`, requiring `phase == 1`) constructively reachable from `init = [0#64]`
    AND making BOTH handlers' accepting and rejecting branches reachable from `init`! -/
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

/-- Proved positive reachability-from-`init` witness using `validTraceFromInit_implies_reachable`
    satisfying BOTH reachable accept AND reachable reject + post-state invariant + effect bounds! -/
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
    · refine ⟨⟨[0#64], 0#64, 0#64, 0#64, _, hreach0,
                denoteMachineDetStep_valid unlockUseMachine [0#64] 0#64 0#64 0#64 0#64,
                by decide, hdom1, by decide⟩,
              fun _ => ⟨[1#64], 0#64, 0#64, 0#64, _, hreach1,
                denoteMachineDetStep_valid unlockUseMachine [1#64] 0#64 0#64 0#64 0#64,
                by decide, hdom1, by decide⟩⟩
    · refine ⟨⟨[1#64], 0#64, 0#64, 0#64, _, hreach1,
                denoteMachineDetStep_valid unlockUseMachine [1#64] 1#64 0#64 0#64 0#64,
                by decide, hdom1, by decide⟩,
              fun _ => ⟨[0#64], 0#64, 0#64, 0#64, _, hreach0,
                denoteMachineDetStep_valid unlockUseMachine [0#64] 1#64 0#64 0#64 0#64,
                by decide, hdom0, by decide⟩⟩

/-! ============================================================================
    Section 2: Non-Breaking Core IR Evolution & Conservative Lifting (v2 → v3)
    Strict `BehaviorId` (`WrelaSpecV3`/`TotalCorrectV3`) vs `DeployId` (`DeployBudgetV3`/`WithinBudgetV3`)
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

/-- Purely behavioral productive stream metadata (Core #1): carries the chunk width and
    the actual `StreamSpec` (zero deploy-only numeric bounds like `maxStepsPerChunk` —
    those live strictly in `DeployBudgetV3` / `WithinBudgetV3`!). -/
structure StreamMeta where
  chunkWords : Nat
  streamSpec : Wrela.Core.DataAndStreams.StreamSpec (List U64) (List U64) (List U64)

/-- Purely behavioral entropy-tape domain specification (Core #7): carries the finite
    `EntropyTape` distribution and mapped tape word count (zero deploy-only numeric bounds
    like `expectedBound` — those live strictly in `DeployBudgetV3` / `WithinBudgetV3`!). -/
structure EntropyDomainSpec where
  tapeDist     : FinDist EntropyTape
  entropyWords : Nat
  entropyBase  : Word := 0x4000a000#64

/-- Unconditional 2-run trace-level hyperproperty clause over RV64IM execution (Core #6).
    Whenever present (`some hc`), it is ALWAYS enforced (zero `enabled := false` escape hatch!). -/
structure HyperPropClause where
  publicStateEq : MachineState → MachineState → Prop
  declassifyVal : MachineState → U64 := fun _ => 0#64
  extractPub    : MachineState → List U64

/-- Purely behavioral conservative v3+ specification extension (`BehaviorId` layer) wrapping a
    canonical v2 `Wrela.Semantics.WrelaSpec` with strictly semantic additive clauses
    (zero deploy-only numeric caps!). -/
structure WrelaSpecV3 where
  base                  : WrelaSpec
  secretFields          : List Nat := []
  declassifyRules       : List DeclassifyRule := []
  externContracts       : List ExternContract := []
  streamMeta            : Option StreamMeta := none
  entropyDomain         : Option EntropyDomainSpec := none
  hyperProp             : Option HyperPropClause := none
  initReachableRequired : Bool := false

/-- Deploy-only v3+ resource budget limits (`DeployId` layer — strictly separated from `BehaviorId`). -/
structure DeployBudgetV3 where
  maxStepsPerChunk : Option Nat := none
  expectedBound    : Option NNRat := none

/-! ### Derived Public-State Equivalence & Declassification Projection from `secretFields` / `declassifyRules` -/

/-- Two flattened machine/composition states agree on all public (non-secret) fields:
    every field index NOT in `secretFields` has identical words across `st1` and `st2`. -/
def publicStateWordsEq (fields : List StateFieldSpec) (secretFields : List Nat)
    (st1 st2 : List U64) : Prop :=
  st1.length = st2.length ∧
  ∀ (idx : Nat) (h : idx < fields.length),
    idx ∉ secretFields →
    ∀ (elem : Nat), elem < (fields[idx]'h).wordCount →
      readStateField fields st1 idx elem = readStateField fields st2 idx elem

/-- Project a flattened state to its public (non-secret) field words only. -/
def extractPublicStateWords (fields : List StateFieldSpec) (secretFields : List Nat)
    (st : List U64) : List U64 :=
  ((List.range fields.length).filter (fun idx => !secretFields.contains idx)).flatMap (fun idx =>
    match fields[idx]? with
    | none   => []
    | some f => (List.range f.wordCount).map (fun elem => readStateField fields st idx elem))

/-- Derive the declassification value vector directly from `declassifyRules` on `(st, cmd, a0, a1, a2)`:
    each rule releases `some (evalExpr env r.released)` iff `cmd.toNat == r.cmdId` and
    `evalPredBool env r.guardPred = true`, and `none` otherwise. -/
def evalDeclassifyRules (fields : List StateFieldSpec) (rules : List DeclassifyRule)
    (st : List U64) (cmd a0 a1 a2 : U64) : List (Option U64) :=
  let env := EvalEnv.ofMachine fields st st [a0, a1, a2] []
  rules.map (fun r =>
    if cmd.toNat == r.cmdId && evalPredBool env r.guardPred then
      some (evalExpr env r.released)
    else
      none)

/-- Machine/compose call input bundle `(st, cmd, a0, a1, a2)`. -/
abbrev MachineCallInput := List U64 × U64 × U64 × U64 × U64

/-- Public machine input equivalence derived directly from `secretFields`. -/
def machinePublicInputEq (d : MachineSpecDef) (secretFields : List Nat)
    (in1 in2 : MachineCallInput) : Prop :=
  machineDomain d in1.1 ∧
  machineDomain d in2.1 ∧
  publicStateWordsEq d.fields secretFields in1.1 in2.1 ∧
  in1.2 = in2.2

/-- Public composition input equivalence derived directly from `secretFields`. -/
def composePublicInputEq (d : ComposeSpecDef) (secretFields : List Nat)
    (in1 in2 : MachineCallInput) : Prop :=
  composeDomain d in1.1 ∧
  composeDomain d in2.1 ∧
  publicStateWordsEq (composeAllFields d) secretFields in1.1 in2.1 ∧
  in1.2 = in2.2

/-- Public output extractor for a halted RV64IM machine state: status, reply, effect count,
    all public (non-secret) post-state words, and emitted effect records. -/
def extractMachinePubOut (fields : List StateFieldSpec) (stateLen : Nat)
    (secretFields : List Nat) (s' : MachineState) :
    U64 × U64 × U64 × List U64 × List EffectRecord :=
  (s'.getReg .x10,
   s'.getReg .x11,
   s'.getReg .x12,
   extractPublicStateWords fields secretFields (readOutWords s'.mem stateLen),
   readEffects s'.mem (s'.getReg .x12).toNat)

/-- Additive non-interference obligation directly enforcing BOTH `secretFields` AND
    `declassifyRules` via trace-level RV64IM `DeclassifyingNI` over `stepNWithObs`
    (vacuously `True` iff both lists are empty). -/
def secretFieldsObligation (base : WrelaSpec) (secretFields : List Nat)
    (declassifyRules : List DeclassifyRule) (words : List InstWord) : Prop :=
  if secretFields.isEmpty && declassifyRules.isEmpty then True
  else
    match base with
    | .machine d =>
      (∀ idx ∈ secretFields, idx < d.fields.length) ∧
      (∀ r ∈ declassifyRules, r.cmdId < 2 ^ 64) ∧
      DeclassifyingNI
        (machinePublicInputEq d secretFields)
        (fun inp => evalDeclassifyRules d.fields declassifyRules
          inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2)
        (Rv64RunOutcome
          (fun inp => initMachineState words inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2)
          HALT_ADDR
          (extractMachinePubOut d.fields (machineStateLen d) secretFields))
    | .compose d =>
      (∀ idx ∈ secretFields, idx < (composeAllFields d).length) ∧
      (∀ r ∈ declassifyRules, r.cmdId < 2 ^ 64) ∧
      DeclassifyingNI
        (composePublicInputEq d secretFields)
        (fun inp => evalDeclassifyRules (composeAllFields d) declassifyRules
          inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2)
        (Rv64RunOutcome
          (fun inp => initMachineState words inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2)
          HALT_ADDR
          (extractMachinePubOut (composeAllFields d) (composeStateLen d) secretFields))
    | .pure _ => False

/-- Additive obligation for external service contracts (`[ASSUMED]` ports) enforcing actual
    contract preservation (NOT just `portTag` existence!):
    1. Declared/exposed port tag is `< 2^64` and exists in `d.effects` / `d.exposedEffects`.
    2. Whenever any valid transition emits on `ec.portTag`, the post-state preserves the
       machine/compose domain AND satisfies every predicate in `ec.postAssume` over
       `(postState, preState, [eff.arg0, eff.arg1, eff.arg2])`.
    3. Under `ec.atLeastOnce = true ∨ ec.mayTimeout = true`, redelivering the same command
       `(cmd, a0, a1, a2)` from `out.postState` preserves the domain AND does NOT emit a
       duplicate effect on `ec.portTag` (idempotent commit / no double-write).
    (Vacuously `True` iff `externs.isEmpty`; pure specs cannot declare external effect contracts.) -/
def externObligation (base : WrelaSpec) (externs : List ExternContract) : Prop :=
  if externs.isEmpty then True
  else
    match base with
    | .machine d =>
      ∀ ec ∈ externs,
        ec.portTag < 2 ^ 64 ∧
        (∃ ed ∈ d.effects, ed.tag = ec.portTag) ∧
        ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
          machineDomain d st →
          denoteMachineValid d st cmd a0 a1 a2 out →
          ∀ eff ∈ out.effects,
            eff.tag.toNat = ec.portTag →
            machineDomain d out.postState ∧
            (∀ p ∈ ec.postAssume,
              evalPred (EvalEnv.ofMachine d.fields out.postState st [eff.arg0, eff.arg1, eff.arg2] []) p) ∧
            ((ec.atLeastOnce = true ∨ ec.mayTimeout = true) →
              ∀ out2 : MachineOutput,
                denoteMachineValid d out.postState cmd a0 a1 a2 out2 →
                machineDomain d out2.postState ∧
                ∀ eff2 ∈ out2.effects, eff2.tag.toNat ≠ ec.portTag)
    | .compose d =>
      ∀ ec ∈ externs,
        ec.portTag < 2 ^ 64 ∧
        (∃ ee ∈ d.exposedEffects, ee.extTag = ec.portTag) ∧
        ∀ (st : List U64) (cmd a0 a1 a2 : U64) (out : MachineOutput),
          composeDomain d st →
          denoteComposeValid d st cmd a0 a1 a2 out →
          ∀ eff ∈ out.effects,
            eff.tag.toNat = ec.portTag →
            composeDomain d out.postState ∧
            (∀ p ∈ ec.postAssume,
              evalPred (EvalEnv.ofMachine (composeAllFields d) out.postState st
                [eff.arg0, eff.arg1, eff.arg2] []) p) ∧
            ((ec.atLeastOnce = true ∨ ec.mayTimeout = true) →
              ∀ out2 : MachineOutput,
                denoteComposeValid d out.postState cmd a0 a1 a2 out2 →
                composeDomain d out2.postState ∧
                ∀ eff2 ∈ out2.effects, eff2.tag.toNat ≠ ec.portTag)
    | .pure _ => False

/-- Additive semantic obligation for productive streams inside `TotalCorrectV3`
    (zero deploy-only numeric caps): enforces genuine `ProductiveStream m.streamSpec`
    AND RV64IM chunk execution matching `runChunkFuel` from every `stateInv`-valid state! -/
def streamObligation (sm : Option StreamMeta) (words : List InstWord) (cb : CostBound) : Prop :=
  match sm with
  | none => True
  | some m =>
    1 ≤ m.chunkWords ∧
    ProductiveStream m.streamSpec ∧
    ∀ (st inp : List U64),
      m.streamSpec.stateInv st →
      inp.length = m.chunkWords →
      ∃ (steps : Nat) (s' : MachineState) (st' out : List U64) (specTicks : Nat),
        stepN steps (initMachineState words (st ++ inp) 0#64 0#64 0#64 0#64) = some s' ∧
        s'.pc = HALT_ADDR ∧
        s'.cost.le (cb.eval inp.length) ∧
        specTicks ≤ m.streamSpec.chunkBound inp ∧
        runChunkFuel m.streamSpec st inp (m.streamSpec.chunkBound inp) = some (st', out, specTicks) ∧
        m.streamSpec.stateInv st' ∧
        readOutWords s'.mem st'.length = st' ∧
        readOutWordsAt (OUT_BASE + BitVec.ofNat 64 (8 * st'.length)) s'.mem out.length = out

/-- Overlay `count` contiguous 64-bit words `[tape 0, ..., tape (count - 1)]` from an
    `EntropyTape` into `[entropyBase, entropyBase + 8 * count)` while leaving every byte
    outside untouched. -/
def overlayEntropyTape (entropyBase : Word) (tape : EntropyTape) (count : Nat)
    (m : Word → BitVec 8) : Word → BitVec 8 :=
  fun addr =>
    if inAddrRange entropyBase (8 * count) addr then
      initMemWords entropyBase ((List.range count).map tape) addr
    else
      m addr

/-- Initial RV64IM state for executing a pure binary with `EntropyTape` words mapped at `entropyBase`
    (`x17 = entropyBase`, `x18 = entropyWords`). -/
def initEntropyPureState (entropyBase : Word) (words : List InstWord) (inp : PureInput)
    (tape : EntropyTape) (entropyWords : Nat) : MachineState :=
  let baseSt := initPureState words inp
  { baseSt with
    regs := fun r => match r with
      | .x17 => entropyBase
      | .x18 => BitVec.ofNat 64 entropyWords
      | _    => baseSt.regs r
    mem  := overlayEntropyTape entropyBase tape entropyWords baseSt.mem }

/-- Initial RV64IM state for executing a machine/compose binary with `EntropyTape` words mapped at
    `entropyBase` (`x18 = entropyBase`, `x19 = entropyWords`, preserving `x17 = EFFECT_BASE`). -/
def initEntropyMachineState (entropyBase : Word) (words : List InstWord)
    (st : List U64) (cmd a0 a1 a2 : U64)
    (tape : EntropyTape) (entropyWords : Nat) : MachineState :=
  let baseSt := initMachineState words st cmd a0 a1 a2
  { baseSt with
    regs := fun r => match r with
      | .x18 => entropyBase
      | .x19 => BitVec.ofNat 64 entropyWords
      | _    => baseSt.regs r
    mem  := overlayEntropyTape entropyBase tape entropyWords baseSt.mem }

/-- Additive semantic obligation for entropy-tape randomized execution inside `TotalCorrectV3`
    (zero deploy-only numeric bounds): connects `words` to REAL per-tape RV64IM execution
    with `tape` mapped at `dom.entropyBase` producing spec-valid outputs within `cb`! -/
def entropyObligation (base : WrelaSpec) (ed : Option EntropyDomainSpec)
    (words : List InstWord) (cb : CostBound) : Prop :=
  match ed with
  | none => True
  | some dom =>
    dom.entropyWords ≤ 256 ∧
    match base with
    | .pure d =>
      ∃ stepsOf : PureInput → EntropyTape → Nat,
        ∀ (inp : PureInput) (tape : EntropyTape),
          pureDomain d inp →
          ∃ s',
            stepN (stepsOf inp tape)
              (initEntropyPureState dom.entropyBase words inp tape dom.entropyWords) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (pureInputSize inp.arrays)) ∧
            denotePureValid d inp
              (if d.outIsArray then readOutWords s'.mem d.outWords else [s'.getReg .x10])
    | .machine d =>
      ∃ stepsOf : List U64 → U64 → U64 → U64 → U64 → EntropyTape → Nat,
        ∀ (st : List U64) (cmd a0 a1 a2 : U64) (tape : EntropyTape),
          machineDomain d st →
          ∃ s',
            stepN (stepsOf st cmd a0 a1 a2 tape)
              (initEntropyMachineState dom.entropyBase words st cmd a0 a1 a2 tape dom.entropyWords) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (machineStateLen d)) ∧
            (s'.getReg .x12).toNat ≤ d.maxEffects ∧
            machineDomain d (readOutWords s'.mem (machineStateLen d)) ∧
            denoteMachineValid d st cmd a0 a1 a2
              { status    := s'.getReg .x10
                reply     := s'.getReg .x11
                postState := readOutWords s'.mem (machineStateLen d)
                effects   := readEffects s'.mem (s'.getReg .x12).toNat }
    | .compose d =>
      ∃ stepsOf : List U64 → U64 → U64 → U64 → U64 → EntropyTape → Nat,
        ∀ (st : List U64) (cmd a0 a1 a2 : U64) (tape : EntropyTape),
          composeDomain d st →
          ∃ s',
            stepN (stepsOf st cmd a0 a1 a2 tape)
              (initEntropyMachineState dom.entropyBase words st cmd a0 a1 a2 tape dom.entropyWords) = some s' ∧
            s'.pc = HALT_ADDR ∧
            s'.cost.le (cb.eval (composeStateLen d)) ∧
            (s'.getReg .x12).toNat ≤ d.maxEffects ∧
            composeDomain d (readOutWords s'.mem (composeStateLen d)) ∧
            denoteComposeValid d st cmd a0 a1 a2
              { status    := s'.getReg .x10
                reply     := s'.getReg .x11
                postState := readOutWords s'.mem (composeStateLen d)
                effects   := readEffects s'.mem (s'.getReg .x12).toNat }

/-- Additive obligation for trace-level 2-run hyperproperties (unconditionally enforced whenever
    `some hc`, with ZERO `enabled := false` escape hatch!). -/
def hyperPropObligation (hp : Option HyperPropClause) (words : List InstWord) : Prop :=
  match hp with
  | none => True
  | some hc =>
    DeclassifyingNI
      (fun s1 s2 =>
        s1.code = loadWords CODE_BASE words ∧
        s2.code = loadWords CODE_BASE words ∧
        hc.publicStateEq s1 s2)
      hc.declassifyVal
      (Rv64RunOutcome id HALT_ADDR hc.extractPub)

/-- Additive obligation for `init`-reachability non-vacuity enforcing BOTH `machineSpecNonVacuousInit`
    for machines AND `composeSpecNonVacuousInit` (via `ComposeReachableFromInit`) for compositions! -/
def initReachableObligation (base : WrelaSpec) (req : Bool) : Prop :=
  if req then
    match base with
    | .pure _    => True
    | .machine d => machineSpecNonVacuousInit d
    | .compose d => composeSpecNonVacuousInit d
  else
    True

/-- Unified purely behavioral v3+ total correctness obligation (`BehaviorId` layer),
    conservatively extending v2 `TotalCorrect` with ZERO deploy-only numeric bounds! -/
def TotalCorrectV3 (spec : WrelaSpecV3) (words : List InstWord) (cb : CostBound) : Prop :=
  TotalCorrect spec.base words cb ∧
  secretFieldsObligation spec.base spec.secretFields spec.declassifyRules words ∧
  externObligation spec.base spec.externContracts ∧
  streamObligation spec.streamMeta words cb ∧
  entropyObligation spec.base spec.entropyDomain words cb ∧
  hyperPropObligation spec.hyperProp words ∧
  initReachableObligation spec.base spec.initReachableRequired

/-! ### Deploy-Only v3+ Budget Admissibility (`WithinBudgetV3`) -/

/-- Deploy-time stream chunk step cap check (`DeployBudgetV3.maxStepsPerChunk`). -/
def streamBudgetObligation (sm : Option StreamMeta) (deploy : DeployBudgetV3)
    (cb : CostBound) : Prop :=
  match sm, deploy.maxStepsPerChunk with
  | some m, some maxSteps =>
    1 ≤ maxSteps ∧ cb.totalSteps m.chunkWords ≤ maxSteps
  | _, _ => True

/-- Deploy-time expected-steps bound check (`DeployBudgetV3.expectedBound`) tied directly
    to REAL per-tape RV64IM halting step counts over `dom.tapeDist` (never a constant
    `cb.totalSteps sz`)! -/
def entropyBudgetObligation (base : WrelaSpec) (ed : Option EntropyDomainSpec)
    (deploy : DeployBudgetV3) (words : List InstWord) : Prop :=
  match ed, deploy.expectedBound with
  | some dom, some eb =>
    match base with
    | .pure d =>
      ∀ inp : PureInput, pureDomain d inp →
        ∃ stepsOf : EntropyTape → Nat,
          (∀ tape : EntropyTape,
            ∃ s', stepN (stepsOf tape)
              (initEntropyPureState dom.entropyBase words inp tape dom.entropyWords) = some s' ∧
              s'.pc = HALT_ADDR) ∧
          NNRat.le (expectedSteps dom.tapeDist stepsOf) eb
    | .machine d =>
      ∀ (st : List U64) (cmd a0 a1 a2 : U64), machineDomain d st →
        ∃ stepsOf : EntropyTape → Nat,
          (∀ tape : EntropyTape,
            ∃ s', stepN (stepsOf tape)
              (initEntropyMachineState dom.entropyBase words st cmd a0 a1 a2 tape dom.entropyWords) = some s' ∧
              s'.pc = HALT_ADDR) ∧
          NNRat.le (expectedSteps dom.tapeDist stepsOf) eb
    | .compose d =>
      ∀ (st : List U64) (cmd a0 a1 a2 : U64), composeDomain d st →
        ∃ stepsOf : EntropyTape → Nat,
          (∀ tape : EntropyTape,
            ∃ s', stepN (stepsOf tape)
              (initEntropyMachineState dom.entropyBase words st cmd a0 a1 a2 tape dom.entropyWords) = some s' ∧
              s'.pc = HALT_ADDR) ∧
          NNRat.le (expectedSteps dom.tapeDist stepsOf) eb
  | _, _ => True

/-- Unified v3+ deploy-time budget admissibility obligation (`DeployId` layer),
    conservatively extending v2 `WithinBudget` and keeping deploy numeric limits strictly
    outside `WrelaSpecV3` / `TotalCorrectV3`. -/
def WithinBudgetV3 (spec : WrelaSpecV3) (deploy : DeployBudgetV3)
    (words : List InstWord) (cb : CostBound) : Prop :=
  WithinBudget spec.base cb ∧
  streamBudgetObligation spec.streamMeta deploy cb ∧
  entropyBudgetObligation spec.base spec.entropyDomain deploy words

/-- Conservative embedding of any v2 `Wrela.Semantics.WrelaSpec` into `WrelaSpecV3`
    with empty behavioral v3+ additive clauses. -/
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

/-- Conservative lifting theorem for deploy-time budgets (`WithinBudget_v2 → WithinBudget_v3`). -/
theorem withinBudget_v2_to_v3 (spec : Wrela.Semantics.WrelaSpec) (deploy : DeployBudgetV3)
    (words : List (BitVec 32)) (cb : CostBound)
    (hwb : WithinBudget spec cb) :
    WithinBudgetV3 (liftSpecV2ToV3 spec) deploy words cb :=
  ⟨hwb, trivial, trivial⟩

/-- Exact conservative equivalence on lifted v2 deploy budgets. -/
theorem withinBudgetV3_lift_iff (spec : Wrela.Semantics.WrelaSpec) (deploy : DeployBudgetV3)
    (words : List (BitVec 32)) (cb : CostBound) :
    WithinBudgetV3 (liftSpecV2ToV3 spec) deploy words cb ↔ WithinBudget spec cb :=
  ⟨fun h => h.1, withinBudget_v2_to_v3 spec deploy words cb⟩

/-! ### Non-Vacuity Witnesses for `externObligation` Contract Preservation -/

/-- Non-idempotent machine that declares effect port `10` yet re-emits on port `10` on
    every repeated call (violating `atLeastOnce` redelivery idempotence!). -/
def doubleEmitMachine : MachineSpecDef where
  fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }]
  invariants := []
  effects := [{ tag := 10, arity := 0 }]
  handlers :=
    [{ cmdId    := 0
       argCount := 0
       requires := []
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
       emits    := [{ tag := 10, args := [] }]
       reply    := .lit 0#64 }]
  maxEffects := 1
  budget := { constVal := 16 }

/-- Proved contract-enforcement check: `doubleEmitMachine` FAILS `externObligation` for an
    `atLeastOnce` contract on port `10`, even though port `10` IS declared in `d.effects`! -/
theorem doubleEmitMachine_fails_externObligation :
    ¬ externObligation (.machine doubleEmitMachine)
        [{ portTag := 10, atLeastOnce := true, mayTimeout := true, postAssume := [] }] := by
  intro hext
  have h10 := hext { portTag := 10, atLeastOnce := true, mayTimeout := true, postAssume := [] }
    (List.Mem.head _)
  have hdom0 : machineDomain doubleEmitMachine [0#64] :=
    (machineDomainBool_eq_true_iff doubleEmitMachine [0#64]).mp (by decide)
  let out1 := denoteMachineDetStep doubleEmitMachine [0#64] 0#64 0#64 0#64 0#64
  have hval1 := denoteMachineDetStep_valid doubleEmitMachine [0#64] 0#64 0#64 0#64 0#64
  have heff1 : ({ tag := 10#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 } : EffectRecord) ∈ out1.effects := by
    simp [out1, denoteMachineDetStep, lookupHandler, doubleEmitMachine, denoteHandlerDetStep,
          evalPredsBool, applyUpdates, applySingleUpdate, evalEmits, evalEmit, evalExpr]
  have ⟨_, _, hidemp⟩ := h10.2.2 [0#64] 0#64 0#64 0#64 0#64 out1 hdom0 hval1 _ heff1 rfl
  let out2 := denoteMachineDetStep doubleEmitMachine out1.postState 0#64 0#64 0#64 0#64
  have hval2 := denoteMachineDetStep_valid doubleEmitMachine out1.postState 0#64 0#64 0#64 0#64
  have ⟨_, hnoDup⟩ := hidemp (Or.inl rfl) out2 hval2
  have heff2 : ({ tag := 10#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 } : EffectRecord) ∈ out2.effects := by
    simp [out2, out1, denoteMachineDetStep, lookupHandler, doubleEmitMachine, denoteHandlerDetStep,
          evalPredsBool, applyUpdates, applySingleUpdate, evalEmits, evalEmit, evalExpr,
          fieldOffset, EvalEnv.ofMachine]
  exact hnoDup _ heff2 rfl

/-- Idempotent machine emitting on port `10` ONLY when `done == 0` and transitioning `done := 1`:
    satisfies `externObligation` with `atLeastOnce := true`, `mayTimeout := true`, and
    `postAssume := [done == 1]`! -/
def idempotentExternMachine : MachineSpecDef where
  fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }]
  invariants := [.cmp .le (.state 0 (.lit 0#64)) (.lit 1#64)]
  effects := [{ tag := 10, arity := 0 }]
  handlers :=
    [{ cmdId    := 0
       argCount := 0
       requires := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)]
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
       emits    := [{ tag := 10, args := [] }]
       reply    := .lit 0#64 }]
  maxEffects := 1
  budget := { constVal := 16 }

theorem idempotentExternMachine_passes_externObligation :
    externObligation (.machine idempotentExternMachine)
      [{ portTag := 10, atLeastOnce := true, mayTimeout := true,
         postAssume := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 1#64)] }] := by
  have hdet : machineIsDet idempotentExternMachine = true := by decide
  have hdom1 : machineDomain idempotentExternMachine [1#64] :=
    (machineDomainBool_eq_true_iff idempotentExternMachine [1#64]).mp (by decide)
  intro ec hec
  simp only [List.mem_singleton] at hec
  subst hec
  refine ⟨by decide, ⟨{ tag := 10, arity := 0 }, by simp [idempotentExternMachine], rfl⟩, ?_⟩
  intro st cmd a0 a1 a2 out hdom hval eff heff htag
  have hEq := (denoteMachineValid_iff_det idempotentExternMachine st cmd a0 a1 a2 out hdet).mp hval
  subst hEq
  have hlen : st.length = 1 := hdom.1
  match st with
  | [w0] =>
    by_cases hc0 : cmd.toNat = 0
    · have hcmd0 : cmd = 0#64 := BitVec.eq_of_toNat_eq hc0
      subst hcmd0
      by_cases hw0 : w0 = 0#64
      · subst hw0
        have houtEq : denoteMachineDetStep idempotentExternMachine [0#64] 0#64 a0 a1 a2 =
            { status := 0#64, reply := 0#64, postState := [1#64],
              effects := [{ tag := 10#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 }] } := by
          simp [denoteMachineDetStep, lookupHandler, idempotentExternMachine, denoteHandlerDetStep,
                evalPredsBool, evalPredBool, evalCmp, evalExpr, readStateField, fieldOffset,
                EvalEnv.ofMachine, applyUpdates, applySingleUpdate, evalEmits, evalEmit]
        rw [houtEq]
        refine ⟨hdom1, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          simp [evalPred, evalCmp, evalExpr, readStateField, fieldOffset, EvalEnv.ofMachine,
                idempotentExternMachine]
        · intro _ out2 hval2
          have hEq2 := (denoteMachineValid_iff_det idempotentExternMachine [1#64] 0#64 a0 a1 a2 out2 hdet).mp hval2
          subst hEq2
          have hout2Eq : denoteMachineDetStep idempotentExternMachine [1#64] 0#64 a0 a1 a2 =
              machineReject [1#64] := by
            simp [denoteMachineDetStep, lookupHandler, idempotentExternMachine, denoteHandlerDetStep,
                  evalPredsBool, evalPredBool, evalCmp, evalExpr, readStateField, fieldOffset,
                  EvalEnv.ofMachine]
          rw [hout2Eq]
          exact ⟨hdom1, fun _ h => by cases h⟩
      · have hbeq : (w0 == 0#64) = false := beq_false_of_ne hw0
        have houtEq : denoteMachineDetStep idempotentExternMachine [w0] 0#64 a0 a1 a2 =
            machineReject [w0] := by
          simp [denoteMachineDetStep, lookupHandler, idempotentExternMachine, denoteHandlerDetStep,
                evalPredsBool, evalPredBool, evalCmp, evalExpr, readStateField, fieldOffset,
                EvalEnv.ofMachine, hbeq]
        rw [houtEq] at heff
        cases heff
    · have hlu : lookupHandler idempotentExternMachine.handlers cmd.toNat = none := by
        unfold lookupHandler
        simp only [idempotentExternMachine, List.find?_cons, List.find?_nil]
        have b0 : (0 == cmd.toNat) = false := beq_false_of_ne (fun h => hc0 h.symm)
        simp [b0]
      have houtEq : denoteMachineDetStep idempotentExternMachine [w0] cmd a0 a1 a2 =
          machineReject [w0] := by
        unfold denoteMachineDetStep; rw [hlu]
      rw [houtEq] at heff
      cases heff
  | [] | _ :: _ :: _ => simp at hlen

/-- Proved `postAssume` violation check: requiring an unsatisfied post-assumption
    `state[0] == 0` on port `10` causes `idempotentExternMachine` to FAIL `externObligation`! -/
theorem idempotentExternMachine_fails_false_postAssume :
    ¬ externObligation (.machine idempotentExternMachine)
        [{ portTag := 10, atLeastOnce := false, mayTimeout := false,
           postAssume := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)] }] := by
  intro hext
  have h10 := hext { portTag := 10, atLeastOnce := false, mayTimeout := false,
                     postAssume := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)] } (List.Mem.head _)
  have hdom0 : machineDomain idempotentExternMachine [0#64] :=
    (machineDomainBool_eq_true_iff idempotentExternMachine [0#64]).mp (by decide)
  let out1 := denoteMachineDetStep idempotentExternMachine [0#64] 0#64 0#64 0#64 0#64
  have hval1 := denoteMachineDetStep_valid idempotentExternMachine [0#64] 0#64 0#64 0#64 0#64
  have heff1 : ({ tag := 10#64, arg0 := 0#64, arg1 := 0#64, arg2 := 0#64 } : EffectRecord) ∈ out1.effects := by
    simp [out1, denoteMachineDetStep, lookupHandler, idempotentExternMachine, denoteHandlerDetStep,
          evalPredsBool, evalPredBool, evalCmp, evalExpr, readStateField, fieldOffset,
          EvalEnv.ofMachine, applyUpdates, applySingleUpdate, evalEmits, evalEmit]
  have ⟨_, hpost, _⟩ := h10.2.2 [0#64] 0#64 0#64 0#64 0#64 out1 hdom0 hval1 _ heff1 rfl
  have hp := hpost (.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)) (List.Mem.head _)
  simp [out1, denoteMachineDetStep, lookupHandler, idempotentExternMachine, denoteHandlerDetStep,
        evalPred, evalCmp, evalPredsBool, evalPredBool, evalExpr, readStateField, fieldOffset,
        EvalEnv.ofMachine, applyUpdates, applySingleUpdate] at hp

/-! ============================================================================
    Section 3: Non-Vacuous CAS Refutation Proofs (`SpecImpossible`)
    ============================================================================ -/

/-- Pure specification validity predicate (canonical alias for `denotePureValid`). -/
def pureSpecHolds (d : PureSpecDef) (inp : PureInput) (out : List U64) : Prop :=
  denotePureValid d inp out

/-- CAS Refutation Proof predicate (`SpecImpossible`):
    certifies that a specification is mathematically impossible / unsatisfiable:
    - `pure d`: there exists an admissible input admitting NO valid output.
    - `machine d`: either some admissible `(st, cmd, args)` admits NO invariant-preserving
      bounded-effect transition (`machineStepRel`), OR `machineSpecNonVacuousInit d` fails.
    - `compose d`: either some admissible `(st, cmd, args)` admits NO invariant-preserving
      bounded-effect composite transition (`composeStepRel`), OR `composeSpecNonVacuousInit d` fails. -/
def SpecImpossible : Wrela.Semantics.WrelaSpec → Prop
  | .pure d =>
    ∃ inp : PureInput, pureDomain d inp ∧ ∀ out : List U64, ¬ pureSpecHolds d inp out
  | .machine d =>
    (∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      machineDomain d st ∧
      ∀ st' rep effs, ¬ machineStepRel d st cmd args st' rep effs) ∨
    ¬ machineSpecNonVacuousInit d
  | .compose d =>
    (∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      composeDomain d st ∧
      ∀ st' rep effs, ¬ composeStepRel d st cmd args st' rep effs) ∨
    ¬ composeSpecNonVacuousInit d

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

/-- A dead-state / invariant-violating machine refutation blocks `TotalCorrect (.machine d)`
    for EVERY RV64IM binary and EVERY `CostBound`! -/
theorem specImpossible_machine_dead_blocks_totalCorrect (d : MachineSpecDef)
    (hdead : ∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      machineDomain d st ∧
      ∀ st' rep effs, ¬ machineStepRel d st cmd args st' rep effs) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrect (.machine d) words cb := by
  intro words cb htc
  obtain ⟨st, cmd, ⟨a0, a1, a2⟩, hdom, hno⟩ := hdead
  obtain ⟨_, _, hrun⟩ := htc
  obtain ⟨_, s', _, _, _, heffLe, hpostDom, hvalid⟩ := hrun st cmd a0 a1 a2 hdom
  exact hno
    (readOutWordsAt standardFrame.outBase s'.mem (machineStateLen d))
    (s'.getReg .x11)
    (readEffectsAt standardFrame.effectBase s'.mem (s'.getReg .x12).toNat)
    ⟨hpostDom, by rw [readEffectsAt_length]; exact heffLe, s'.getReg .x10, hvalid⟩

/-- Any machine `SpecImpossible (.machine d)` (dead/invariant-violating transition OR failed
    `init`-reachability non-vacuity) blocks `TotalCorrectV3` whenever `initReachableRequired = true`. -/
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

/-- A dead-state / invariant-violating composition refutation blocks `TotalCorrect (.compose d)`
    for EVERY RV64IM binary and EVERY `CostBound`! -/
theorem specImpossible_compose_dead_blocks_totalCorrect (d : ComposeSpecDef)
    (hdead : ∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      composeDomain d st ∧
      ∀ st' rep effs, ¬ composeStepRel d st cmd args st' rep effs) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrect (.compose d) words cb := by
  intro words cb htc
  obtain ⟨st, cmd, ⟨a0, a1, a2⟩, hdom, hno⟩ := hdead
  obtain ⟨_, _, _, hrun⟩ := htc
  obtain ⟨_, s', _, _, _, heffLe, hpostDom, hvalid⟩ := hrun st cmd a0 a1 a2 hdom
  exact hno
    (readOutWordsAt standardFrame.outBase s'.mem (composeStateLen d))
    (s'.getReg .x11)
    (readEffectsAt standardFrame.effectBase s'.mem (s'.getReg .x12).toNat)
    ⟨hpostDom, by rw [readEffectsAt_length]; exact heffLe, s'.getReg .x10, hvalid⟩

/-- Any composition `SpecImpossible (.compose d)` (dead/invariant-violating transition OR failed
    `composeSpecNonVacuousInit d`) blocks `TotalCorrectV3` whenever `initReachableRequired = true`. -/
theorem specImpossible_compose_blocks_totalCorrectV3 (d : ComposeSpecDef)
    (spec : WrelaSpecV3)
    (hbase : spec.base = .compose d)
    (hreq : spec.initReachableRequired = true)
    (himp : SpecImpossible (.compose d)) :
    ∀ (words : List (BitVec 32)) (cb : CostBound),
      ¬ TotalCorrectV3 spec words cb := by
  intro words cb htc3
  rcases himp with hdead | hnv
  · have htc : TotalCorrect (.compose d) words cb := by
      rw [← hbase]; exact htc3.1
    exact specImpossible_compose_dead_blocks_totalCorrect d hdead words cb htc
  · have hinit := htc3.2.2.2.2.2.2
    unfold initReachableObligation at hinit
    rw [hreq, hbase] at hinit
    exact hnv hinit

/-! ### Concrete Proved Refutation Witness Examples (Non-Vacuity of ALL 3 `SpecImpossible` Branches) -/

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

/-- Concrete invariant-violating machine (proving C1 `specImpossible_machine_dead_blocks_totalCorrect`
    is genuinely NON-VACUOUS!):
    - Invariant: `field0 == 0`.
    - Handler `0` unconditionally writes `field0 := 1`, breaking the invariant on every call! -/
def invariantViolatingMachine : MachineSpecDef where
  fields := [{ wordCount := 1, durable := true, initWords := some [0#64] }]
  invariants := [.cmp .eq (.state 0 (.lit 0#64)) (.lit 0#64)]
  effects := []
  handlers :=
    [{ cmdId    := 0
       argCount := 0
       requires := []
       updates  := [{ fieldIdx := 0, elemIdx := .lit 0#64, value := .lit 1#64 }]
       emits    := []
       reply    := .lit 0#64 }]
  maxEffects := 0
  budget := { constVal := 16 }

/-- Proved dead-transition witness for `invariantViolatingMachine` (proving the dead-state
    disjunct of `SpecImpossible (.machine d)` is inhabited and non-vacuous!). -/
theorem invariantViolatingMachine_dead :
    ∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      machineDomain invariantViolatingMachine st ∧
      ∀ st' rep effs, ¬ machineStepRel invariantViolatingMachine st cmd args st' rep effs := by
  have hdom0 : machineDomain invariantViolatingMachine [0#64] :=
    (machineDomainBool_eq_true_iff invariantViolatingMachine [0#64]).mp (by decide)
  have hdet : machineIsDet invariantViolatingMachine = true := by decide
  refine ⟨[0#64], 0#64, (0#64, 0#64, 0#64), hdom0, ?_⟩
  intro st' rep effs ⟨hpostDom, _, status, hval⟩
  have hEq := (denoteMachineValid_iff_det invariantViolatingMachine [0#64] 0#64 0#64 0#64 0#64
    { status := status, reply := rep, postState := st', effects := effs } hdet).mp hval
  have hst' : st' = [1#64] := by
    have hps := congrArg MachineOutput.postState hEq
    simpa [denoteMachineDetStep, lookupHandler, invariantViolatingMachine, denoteHandlerDetStep,
           evalPredsBool, applyUpdates, applySingleUpdate, evalExpr, fieldOffset, EvalEnv.ofMachine]
      using hps
  subst hst'
  have hbool : machineDomainBool invariantViolatingMachine [1#64] = true :=
    (machineDomainBool_eq_true_iff invariantViolatingMachine [1#64]).mpr hpostDom
  have hfalse : machineDomainBool invariantViolatingMachine [1#64] = false := by decide
  rw [hfalse] at hbool
  exact Bool.noConfusion hbool

/-- Proved CAS refutation for `invariantViolatingMachine` via the dead-transition branch! -/
theorem invariantViolatingMachine_is_specImpossible :
    SpecImpossible (.machine invariantViolatingMachine) :=
  Or.inl invariantViolatingMachine_dead

/-- Corollary: NO RV64IM binary and NO `CostBound` can ever satisfy
    `TotalCorrect (.machine invariantViolatingMachine)`! -/
theorem invariantViolatingMachine_no_totalCorrect (words : List (BitVec 32)) (cb : CostBound) :
    ¬ TotalCorrect (.machine invariantViolatingMachine) words cb :=
  specImpossible_machine_dead_blocks_totalCorrect invariantViolatingMachine
    invariantViolatingMachine_dead words cb

/-- Concrete invariant-violating composition (proving `specImpossible_compose_dead_blocks_totalCorrect`
    is genuinely NON-VACUOUS!): wraps a single `invariantViolatingMachine` child with exposed cmd 0. -/
def invariantViolatingCompose : ComposeSpecDef where
  children        := [invariantViolatingMachine]
  routes          := []
  exposedHandlers := [{ cmdId := 0, argCount := 0, dstChild := 0, dstCmdId := 0, argMap := [] }]
  exposedEffects  := []
  invariants      := []
  maxHops         := 0
  maxEffects      := 0
  budget          := { constVal := 32 }

/-- Proved dead-transition witness for `invariantViolatingCompose` (proving the dead-state
    disjunct of `SpecImpossible (.compose d)` is inhabited and non-vacuous!). -/
theorem invariantViolatingCompose_dead :
    ∃ (st : List U64) (cmd : U64) (args : U64 × U64 × U64),
      composeDomain invariantViolatingCompose st ∧
      ∀ st' rep effs, ¬ composeStepRel invariantViolatingCompose st cmd args st' rep effs := by
  have hdom0 : composeDomain invariantViolatingCompose [0#64] := by
    refine ⟨rfl, by decide, by decide, by decide, ?_, fun _ h => by cases h⟩
    intro c hc
    have hc0 : c = 0 := by simp [invariantViolatingCompose] at hc; omega
    subst hc0
    exact (machineDomainBool_eq_true_iff invariantViolatingMachine [0#64]).mp (by decide)
  have hdet : composeIsDet invariantViolatingCompose = true := by decide
  refine ⟨[0#64], 0#64, (0#64, 0#64, 0#64), hdom0, ?_⟩
  intro st' rep effs ⟨hpostDom, _, status, hval⟩
  have hEq := (denoteComposeValid_iff_det invariantViolatingCompose [0#64] 0#64 0#64 0#64 0#64
    { status := status, reply := rep, postState := st', effects := effs } hdet).mp hval
  have hst' : st' = [1#64] := by
    have hps := congrArg MachineOutput.postState hEq
    have hdetVal : (denoteComposeDetStep invariantViolatingCompose [0#64] 0#64 0#64 0#64 0#64).postState = [1#64] := rfl
    exact hps.trans hdetVal
  subst hst'
  have hchild0 := hpostDom.2.2.2.2.1 0 (by decide)
  have hbool : machineDomainBool invariantViolatingMachine [1#64] = true :=
    (machineDomainBool_eq_true_iff invariantViolatingMachine [1#64]).mpr hchild0
  have hfalse : machineDomainBool invariantViolatingMachine [1#64] = false := by decide
  rw [hfalse] at hbool
  exact Bool.noConfusion hbool

/-- Proved CAS refutation for `invariantViolatingCompose` via the dead-transition branch! -/
theorem invariantViolatingCompose_is_specImpossible :
    SpecImpossible (.compose invariantViolatingCompose) :=
  Or.inl invariantViolatingCompose_dead

/-- Corollary: NO RV64IM binary and NO `CostBound` can ever satisfy
    `TotalCorrect (.compose invariantViolatingCompose)`! -/
theorem invariantViolatingCompose_no_totalCorrect (words : List (BitVec 32)) (cb : CostBound) :
    ¬ TotalCorrect (.compose invariantViolatingCompose) words cb :=
  specImpossible_compose_dead_blocks_totalCorrect invariantViolatingCompose
    invariantViolatingCompose_dead words cb

/-- Corollary: `gardenOfEdenMachine` is refuted under v3 `SpecImpossible`. -/
theorem gardenOfEden_is_specImpossible :
    SpecImpossible (.machine gardenOfEdenMachine) :=
  Or.inr gardenOfEden_fails_init_nonVacuous

/-- Corollary: `deadRejectGuardMachine` is refuted under v3 `SpecImpossible`. -/
theorem deadRejectGuard_is_specImpossible :
    SpecImpossible (.machine deadRejectGuardMachine) :=
  Or.inr deadRejectGuard_fails_init_nonVacuous

end Wrela.Constitution.Lift
