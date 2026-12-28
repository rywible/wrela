/-
  WrelaCore.Core.TracesAndDist: Wave 1 (PX-12) chronological trace temporal logic,
  bounded-tick correlated response, environment trace assumptions, budget-independent
  stream productivity, clock/epoch regression & authority suspension, bounded-state
  3-valued finite DST monitors, normalized finite distributions, universal-safety vs
  distributional-law separation, exact uniform-thirds impossibility on fair bits, and
  unbounded-horizon query rejection.

  Soundness discipline:
  - Zero `sorry`, zero custom axioms (strictly `{propext, Quot.sound, Classical.choice}`),
    zero `native_decide` / `bv_decide`, zero `unsafe` / `partial` / `implemented_by`,
    zero IEEE-754 floats.
  - Pure `WrelaCore` Tier 0A module: zero imports from `WrelaTargets` or `WrelaCI`.
-/
import WrelaCore.Core.BoundedValues
import WrelaCore.Core.HyperProbReflect
import WrelaCore.Core.RelationalContract
import WrelaCore.Core.Refinement

namespace WrelaCore.Core.TracesAndDist

open WrelaCore.Core.DataAndStreams
open WrelaCore.Core.HyperProbReflect
open WrelaCore.Core.RelationalContract
open WrelaCore.Core.Refinement
open WrelaCore.Core.BoundedValues

/-! ============================================================================
    1. Chronological Trace Model & Temporal Operators (`Always`, `Eventually`,
       Strong `Until`, Weak `WeakUntil`, Bounded `WithinTicks`)
    ============================================================================ -/

/-- Infinite chronological execution trace (`0` = first event, `t` = event at step `t`). -/
abbrev InfTrace (Ev : Type) := Nat → Ev

/-- Finite chronological trace prefix (`pref[0]` = oldest event, `pref[len - 1]` = newest). -/
abbrev FinTrace (Ev : Type) := List Ev

/-- Prefix relation: finite trace `pref` matches the first `pref.length` events of `tr`. -/
def IsPrefix {Ev : Type} (pref : FinTrace Ev) (tr : InfTrace Ev) : Prop :=
  ∀ i (h : i < pref.length), pref[i] = tr i

/-- Pointwise-in-time trace predicate (evaluated at step `t` of an infinite trace). -/
abbrev TracePred (Ev : Type) := InfTrace Ev → Nat → Prop

/-- `AlwaysAt P tr t`: `P` holds at every step `k ≥ t`. -/
def AlwaysAt {Ev : Type} (P : TracePred Ev) (tr : InfTrace Ev) (t : Nat) : Prop :=
  ∀ k, t ≤ k → P tr k

/-- `Always P tr`: `P` holds at every step `k ≥ 0`. -/
def Always {Ev : Type} (P : TracePred Ev) (tr : InfTrace Ev) : Prop :=
  AlwaysAt P tr 0

/-- `EventuallyAt P tr t`: `P` holds at some step `k ≥ t`. -/
def EventuallyAt {Ev : Type} (P : TracePred Ev) (tr : InfTrace Ev) (t : Nat) : Prop :=
  ∃ k, t ≤ k ∧ P tr k

/-- `Eventually P tr`: `P` holds at some step `k ≥ 0`. -/
def Eventually {Ev : Type} (P : TracePred Ev) (tr : InfTrace Ev) : Prop :=
  EventuallyAt P tr 0

/-- Strong `UntilAt P Q tr t` (`P until Q`): `Q` MUST eventually occur at some `k ≥ t`,
    and `P` holds at every strictly earlier step `j ∈ [t, k)`. -/
def UntilAt {Ev : Type} (P Q : TracePred Ev) (tr : InfTrace Ev) (t : Nat) : Prop :=
  ∃ k, t ≤ k ∧ Q tr k ∧ ∀ j, t ≤ j → j < k → P tr j

/-- Strong `Until P Q tr` from `t = 0`. -/
def Until {Ev : Type} (P Q : TracePred Ev) (tr : InfTrace Ev) : Prop :=
  UntilAt P Q tr 0

/-- Weak `WeakUntilAt P Q tr t` (`P weak_until Q`): either `UntilAt P Q tr t`, OR `AlwaysAt P tr t`.
    Explicitly distinct from strong `Until`! -/
def WeakUntilAt {Ev : Type} (P Q : TracePred Ev) (tr : InfTrace Ev) (t : Nat) : Prop :=
  UntilAt P Q tr t ∨ AlwaysAt P tr t

/-- Weak `WeakUntil P Q tr` from `t = 0`. -/
def WeakUntil {Ev : Type} (P Q : TracePred Ev) (tr : InfTrace Ev) : Prop :=
  WeakUntilAt P Q tr 0

theorem until_implies_weakUntil {Ev : Type} {P Q : TracePred Ev} {tr : InfTrace Ev}
    (h : Until P Q tr) : WeakUntil P Q tr :=
  Or.inl h

theorem always_implies_weakUntil {Ev : Type} {P Q : TracePred Ev} {tr : InfTrace Ev}
    (h : Always P tr) : WeakUntil P Q tr :=
  Or.inr h

theorem until_implies_eventually {Ev : Type} {P Q : TracePred Ev} {tr : InfTrace Ev}
    (h : Until P Q tr) : Eventually Q tr := by
  obtain ⟨k, hk, hq, _⟩ := h
  exact ⟨k, hk, hq⟩

/-- Explicit semantic separation between strong `Until` and weak `WeakUntil`:
    if `P` holds forever and `Q` never occurs, `WeakUntil P Q tr` holds while `¬ Until P Q tr`. -/
theorem weakUntil_strictly_weaker_than_until :
    let tr : InfTrace Bool := fun _ => true
    let P : TracePred Bool := fun s t => s t = true
    let Q : TracePred Bool := fun s t => s t = false
    WeakUntil P Q tr ∧ ¬ Until P Q tr := by
  refine ⟨Or.inr (fun _ _ => rfl), ?_⟩
  rintro ⟨k, _, hq, _⟩
  cases hq

/-! ### Correlated Bounded-Tick Response (`WithinTicks`) -/

/-- Count the number of subsequent tick events `j` in the half-open interval `(lo, hi]`
    (`lo < j ≤ hi`) along infinite trace `tr`. -/
def countTicksAfter {Ev : Type} (isTick : Ev → Bool) (tr : InfTrace Ev) (lo hi : Nat) : Nat :=
  if hi ≤ lo then
    0
  else
    ((List.range (hi - lo)).filter (fun offset => isTick (tr (lo + 1 + offset)))).length

private theorem countTicksAfter_self {Ev : Type} (isTick : Ev → Bool) (tr : InfTrace Ev) (t : Nat) :
    countTicksAfter isTick tr t t = 0 := by
  simp [countTicksAfter]

private theorem countTicksAfter_succ {Ev : Type} (isTick : Ev → Bool) (tr : InfTrace Ev)
    (lo hi : Nat) (hle : lo ≤ hi) :
    countTicksAfter isTick tr lo (hi + 1) =
      countTicksAfter isTick tr lo hi + (if isTick (tr (hi + 1)) then 1 else 0) := by
  unfold countTicksAfter
  have h1 : ¬ (hi + 1 ≤ lo) := by omega
  simp only [h1, ↓reduceIte]
  have hdiff : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hdiff, List.range_succ, List.filter_append, List.length_append]
  have heqIdx : lo + 1 + (hi - lo) = hi + 1 := by omega
  by_cases heq : hi ≤ lo
  · have hloEq : lo = hi := by omega
    subst hloEq
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, List.range_zero, List.filter_nil,
               List.length_nil, Nat.zero_add, List.filter_cons, Nat.add_zero]
    cases isTick (tr (lo + 1)) <;> simp
  · simp only [heq, ↓reduceIte, List.filter_cons, List.filter_nil, heqIdx]
    cases isTick (tr (hi + 1)) <;> simp

theorem countTicksAfter_mono {Ev : Type} (isTick : Ev → Bool) (tr : InfTrace Ev)
    {lo h1 h2 : Nat} (hlo : lo ≤ h1) (hle : h1 ≤ h2) :
    countTicksAfter isTick tr lo h1 ≤ countTicksAfter isTick tr lo h2 := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    rw [countTicksAfter_succ isTick tr lo m (Nat.le_trans hlo hm)]
    omega

/-- Bounded-tick response obligation for a trigger at step `t0`:
    - Counts subsequent ticks after `t0` (`countTicksAfter isTick tr t0 t_r`).
    - Inclusive of deadline `K`: response (or cancellation) at `t_r ≥ t0` with
      `countTicksAfter ≤ K` satisfies (including simultaneous response at `t_r = t0`,
      where `countTicksAfter = 0 ≤ K`).
    - Strictly requires correlation match `matchesId (tr t0) (tr t_r) = true`:
      a response for another ID does NOT satisfy! -/
def WithinTicksAt {Ev : Type} (K : Nat)
    (isResponse : Ev → Bool) (matchesId : Ev → Ev → Bool)
    (isCancel : Ev → Bool) (isTick : Ev → Bool)
    (tr : InfTrace Ev) (t0 : Nat) : Prop :=
  ∃ t_r,
    t0 ≤ t_r ∧
    countTicksAfter isTick tr t0 t_r ≤ K ∧
    ((isResponse (tr t_r) = true ∧ matchesId (tr t0) (tr t_r) = true) ∨
     (isCancel (tr t_r) = true ∧ matchesId (tr t0) (tr t_r) = true))

/-- Trace-wide bounded-tick response law: every trigger event at any `t0 : Nat` receives a
    matching correlated response (or explicit cancellation) within `≤ K` subsequent ticks. -/
def WithinTicks {Ev : Type} (K : Nat)
    (isTrigger isResponse : Ev → Bool)
    (matchesId : Ev → Ev → Bool)
    (isTick : Ev → Bool)
    (tr : InfTrace Ev)
    (isCancel : Ev → Bool := fun _ => false) : Prop :=
  ∀ t0 : Nat, isTrigger (tr t0) = true →
    WithinTicksAt K isResponse matchesId isCancel isTick tr t0

/-- Simultaneous trigger + response at the same step `t0` satisfies `WithinTicksAt K` for any `K`. -/
theorem withinTicksAt_simultaneous {Ev : Type} (K : Nat)
    (isResponse : Ev → Bool) (matchesId : Ev → Ev → Bool)
    (isCancel isTick : Ev → Bool) (tr : InfTrace Ev) (t0 : Nat)
    (hresp : isResponse (tr t0) = true) (hmatch : matchesId (tr t0) (tr t0) = true) :
    WithinTicksAt K isResponse matchesId isCancel isTick tr t0 :=
  ⟨t0, Nat.le_refl t0, by rw [countTicksAfter_self]; exact Nat.zero_le K, Or.inl ⟨hresp, hmatch⟩⟩

/-- Cancellation with matching ID within `≤ K` ticks cleanly closes the obligation. -/
theorem withinTicksAt_cancelled {Ev : Type} (K : Nat)
    (isResponse : Ev → Bool) (matchesId : Ev → Ev → Bool)
    (isCancel isTick : Ev → Bool) (tr : InfTrace Ev) (t0 t_c : Nat)
    (hle : t0 ≤ t_c) (hticks : countTicksAfter isTick tr t0 t_c ≤ K)
    (hcan : isCancel (tr t_c) = true) (hmatch : matchesId (tr t0) (tr t_c) = true) :
    WithinTicksAt K isResponse matchesId isCancel isTick tr t0 :=
  ⟨t_c, hle, hticks, Or.inr ⟨hcan, hmatch⟩⟩

/-! ============================================================================
    2. Environment Trace Assumptions, Stream Productivity & Clock/Epoch Recovery
    ============================================================================ -/

/-- Separate environment trace assumption & guarantee specification with mandatory
    non-vacuity witness (`admissibleWitness : ∃ tr, envAssume tr`). -/
structure TraceAssumes (Ev : Type) where
  envAssume         : InfTrace Ev → Prop
  admissibleWitness : ∃ tr : InfTrace Ev, envAssume tr
  sysGuarantee      : InfTrace Ev → Prop

/-- Assume-guarantee trace obligation: every admissible environment trace satisfies
    the system guarantee. -/
def AssumeGuaranteeTrace {Ev : Type} (ta : TraceAssumes Ev) : Prop :=
  ∀ tr : InfTrace Ev, ta.envAssume tr → ta.sysGuarantee tr

/-- Behavioral stream productivity (`StreamProductive`) — strictly independent of any
    numeric instruction/step budget in `DeployId`! -/
structure StreamProductive {S Chunk Out : Type}
    (inv : S → Prop) (dom : S → Chunk → Prop) (step : S → Chunk → S → Out → Prop) : Prop where
  init_inhabited : ∃ s0, inv s0
  productive     : ∀ s c, inv s → dom s c → ∃ s' o, step s c s' o ∧ inv s'

/-- Bridge from `DataAndStreams.ProductiveStream`: forgetting the numeric `chunkBound`
    still yields behavioral `StreamProductive`! -/
theorem productiveStream_implies_streamProductive {S I O : Type}
    (spec : StreamSpec S I O) (hp : ProductiveStream spec) :
    StreamProductive spec.stateInv (fun _ _ => True)
      (fun s c s' o => ∃ fuel steps, runChunkFuel spec s c fuel = some (s', o, steps)) where
  init_inhabited := ⟨spec.initState, hp.1⟩
  productive := by
    intro s c hinv _
    obtain ⟨s', o, steps, _, hrun, hinv'⟩ := hp.2.2 s c hinv
    exact ⟨s', o, ⟨spec.chunkBound c, steps, hrun⟩, hinv'⟩

/-- External monotonic clock sample carrying explicit `(epoch, ticks)`. -/
structure ClockSample where
  epoch : Nat
  ticks : Nat
  deriving DecidableEq, BEq, Repr

/-- Persisted clock & lease-authority state (stored atomically with durable state). -/
structure ClockEpochState where
  lastEpoch      : Nat
  lastTicks      : Nat
  authorityValid : Bool
  deriving DecidableEq, BEq, Repr

/-- Explicit error domain for clock transitions and time-based lease authorization. -/
inductive ClockStepErr where
  | sameEpochRegression
  | authoritySuspended
  deriving DecidableEq, BEq, Repr

/-- Checked clock progression policy (Contract B §2.2):
    - Same epoch, `sample.ticks < lastTicks`: strictly REJECT with `sameEpochRegression`
      (clamping is forbidden as proof of elapsed time!).
    - Same epoch, `sample.ticks ≥ lastTicks`: accept (stalled `sample.ticks = lastTicks`
      is permitted and does not advance time).
    - Epoch change (`sample.epoch ≠ lastEpoch`): immediately suspend time-based authority
      (`authorityValid := false`) until explicit recovery runs! -/
def clockAdvance (st : ClockEpochState) (sample : ClockSample) :
    Except ClockStepErr ClockEpochState :=
  if sample.epoch == st.lastEpoch then
    if sample.ticks < st.lastTicks then
      .error .sameEpochRegression
    else
      .ok { lastEpoch := st.lastEpoch, lastTicks := sample.ticks, authorityValid := st.authorityValid }
  else
    .ok { lastEpoch := sample.epoch, lastTicks := sample.ticks, authorityValid := false }

/-- Relational predicate for a valid clock step. -/
def ClockStepValid (st st' : ClockEpochState) (sample : ClockSample) : Prop :=
  clockAdvance st sample = .ok st'

/-- Checked time-based lease authorization: fails closed with `authoritySuspended` after
    any epoch change until explicit recovery re-establishes authority. -/
def clockAuthorizeLease (st : ClockEpochState) (leaseExpiryTicks : Nat) :
    Except ClockStepErr Bool :=
  if !st.authorityValid then
    .error .authoritySuspended
  else
    .ok (st.lastTicks ≤ leaseExpiryTicks)

/-- Explicit proved epoch-recovery transition re-establishing time-based authority. -/
def clockRecoverEpoch (st : ClockEpochState) (recoveryVerified : Bool) : ClockEpochState :=
  { st with authorityValid := recoveryVerified }

theorem clockAdvance_rejects_sameEpoch_regression (st : ClockEpochState) (sample : ClockSample)
    (heq : sample.epoch = st.lastEpoch) (hreg : sample.ticks < st.lastTicks) :
    clockAdvance st sample = .error .sameEpochRegression := by
  unfold clockAdvance
  simp [heq, hreg]

theorem clockAdvance_stalled_ok (st : ClockEpochState) :
    clockAdvance st { epoch := st.lastEpoch, ticks := st.lastTicks } = .ok st := by
  unfold clockAdvance
  simp

theorem clockAdvance_epoch_change_suspends_authority (st : ClockEpochState) (sample : ClockSample)
    (hne : sample.epoch ≠ st.lastEpoch) (expiry : Nat) :
    ∃ st',
      clockAdvance st sample = .ok st' ∧
      st'.authorityValid = false ∧
      clockAuthorizeLease st' expiry = .error .authoritySuspended := by
  unfold clockAdvance
  have hbeq : (sample.epoch == st.lastEpoch) = false := beq_false_of_ne hne
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
  exact ⟨{ lastEpoch := sample.epoch, lastTicks := sample.ticks, authorityValid := false },
         rfl, rfl, rfl⟩

theorem clockAdvance_sameEpoch_monotone {st st' : ClockEpochState} {sample : ClockSample}
    (heq : sample.epoch = st.lastEpoch) (hstep : ClockStepValid st st' sample) :
    st.lastTicks ≤ st'.lastTicks ∧ st'.lastEpoch = st.lastEpoch := by
  unfold ClockStepValid clockAdvance at hstep
  simp only [heq, beq_self_eq_true, ↓reduceIte] at hstep
  by_cases hlt : sample.ticks < st.lastTicks
  · simp [hlt] at hstep
  · simp only [hlt, ↓reduceIte, Except.ok.injEq] at hstep
    subst hstep
    dsimp only
    exact ⟨by omega, rfl⟩

/-! ============================================================================
    3. Bounded Finite DST Monitor (`MonitorVerdict`, `MonitorState`, Soundness)
    ============================================================================ -/

/-- 3-valued finite-prefix temporal monitor verdict (Contract B §2.2):
    `.pending` is NEVER reported as `.satisfied` or `[PROVED]`. -/
inductive MonitorVerdict where
  | satisfied
  | violated
  | pending
  deriving DecidableEq, BEq, Repr

/-- Single active pending bounded-response obligation tracked by the finite DST monitor. -/
structure PendingObl (Id : Type) where
  corrId       : Id
  triggerIdx   : Nat
  ticksElapsed : Nat
  deriving DecidableEq, BEq, Repr

/-- Bounded finite monitor state: O(active obligations) memory, with separate
    `assumptionViolated` tracking. -/
structure MonitorState (Id : Type) where
  stepIdx            : Nat
  pending            : List (PendingObl Id)
  violated           : Bool
  violatedTriggerIdx : Option Nat
  assumptionViolated : Bool
  deriving DecidableEq, BEq, Repr

/-- Final summary report returned by the finite DST monitor. -/
structure MonitorReport where
  verdict            : MonitorVerdict
  assumptionViolated : Bool
  activeCount        : Nat
  deriving DecidableEq, BEq, Repr

/-- Parameter bundle for monitoring a correlated bounded-tick response property +
    environment assumption predicate over a finite chronological trace prefix. -/
structure ResponseMonitorSpec (Ev Id : Type) [DecidableEq Id] where
  deadlineK    : Nat
  triggerId    : Ev → Option Id
  responseId   : Ev → Option Id
  cancelId     : Ev → Option Id := fun _ => none
  isTick       : Ev → Bool
  assumeStepOk : Ev → Bool := fun _ => true

namespace ResponseMonitorSpec

/-- Initial clean monitor state at step `0`. -/
def initState {Id : Type} : MonitorState Id :=
  { stepIdx            := 0
    pending            := []
    violated           := false
    violatedTriggerIdx := none
    assumptionViolated := false }

/-- Advance the bounded monitor by one chronological event `ev`:
    1. Record environment assumption violation independently (`assumptionViolated`).
    2. If `isTick ev`, increment `ticksElapsed` of all previously-open obligations;
       if any now has `ticksElapsed > deadlineK`, record a permanent violation.
    3. If `triggerId ev = some id`, open `{ corrId := id, triggerIdx := stepIdx, ticksElapsed := 0 }`.
    4. If `responseId ev = some id` or `cancelId ev = some id`, close matching open obligations. -/
def stepMonitor {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (st : MonitorState Id) (ev : Ev) : MonitorState Id :=
  let assumeViol' := st.assumptionViolated || !spec.assumeStepOk ev
  let ticked : List (PendingObl Id) :=
    if spec.isTick ev then
      st.pending.map (fun o => { o with ticksElapsed := o.ticksElapsed + 1 })
    else
      st.pending
  let expired := ticked.find? (fun o => decide (spec.deadlineK < o.ticksElapsed))
  let (viol', violIdx') :=
    if st.violated then
      (true, st.violatedTriggerIdx)
    else
      match expired with
      | some o => (true, some o.triggerIdx)
      | none   => (false, none)
  let alive := ticked.filter (fun o => decide (o.ticksElapsed ≤ spec.deadlineK))
  let afterTrig : List (PendingObl Id) :=
    match spec.triggerId ev with
    | some id => alive ++ [({ corrId := id, triggerIdx := st.stepIdx, ticksElapsed := 0 } : PendingObl Id)]
    | none    => alive
  let resolvedId (id : Id) : Bool :=
    (spec.responseId ev == some id) || (spec.cancelId ev == some id)
  let afterResp := afterTrig.filter (fun o => !resolvedId o.corrId)
  { stepIdx            := st.stepIdx + 1
    pending            := afterResp
    violated           := viol'
    violatedTriggerIdx := violIdx'
    assumptionViolated := assumeViol' }

/-- Run the bounded monitor chronologically over a finite prefix `pref`. -/
def runPrefix {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (pref : FinTrace Ev) : MonitorState Id :=
  pref.foldl spec.stepMonitor initState

/-- Extract the 3-valued `MonitorReport` from a final `MonitorState`. -/
def reportOf {Id : Type} (st : MonitorState Id) : MonitorReport :=
  let v : MonitorVerdict :=
    if st.violated then .violated
    else if st.pending.isEmpty then .satisfied
    else .pending
  { verdict := v, assumptionViolated := st.assumptionViolated, activeCount := st.pending.length }

/-- Evaluate a finite prefix into its 3-valued `MonitorReport`. -/
def evalPrefix {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (pref : FinTrace Ev) : MonitorReport :=
  reportOf (spec.runPrefix pref)

/-- Matching infinite-trace `WithinTicks` specification induced by `spec`. -/
def toWithinTicks {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (tr : InfTrace Ev) : Prop :=
  WithinTicks spec.deadlineK
    (fun e => (spec.triggerId e).isSome)
    (fun e => (spec.responseId e).isSome)
    (fun eTrig eResp =>
      match spec.triggerId eTrig with
      | some id => (spec.responseId eResp == some id) || (spec.cancelId eResp == some id)
      | none    => false)
    spec.isTick
    tr
    (fun e => (spec.cancelId e).isSome)

/-- Bounded-state theorem: active monitor list length never exceeds the prefix length
    (and each event adds at most 1 pending obligation). -/
theorem stepMonitor_pending_length_le {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (st : MonitorState Id) (ev : Ev) :
    (spec.stepMonitor st ev).pending.length ≤ st.pending.length + 1 := by
  unfold stepMonitor
  dsimp only
  have h1 : (List.filter (fun o : PendingObl Id => decide (o.ticksElapsed ≤ spec.deadlineK))
      (if spec.isTick ev then st.pending.map (fun o => { o with ticksElapsed := o.ticksElapsed + 1 })
       else st.pending)).length ≤ st.pending.length := by
    cases htk : spec.isTick ev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact List.length_filter_le _ _
    | true =>
      simp only [↓reduceIte]
      have hflt := List.length_filter_le
        (fun o : PendingObl Id => decide (o.ticksElapsed ≤ spec.deadlineK))
        (st.pending.map (fun o => { o with ticksElapsed := o.ticksElapsed + 1 }))
      simpa using hflt
  have h2 := List.length_filter_le
    (fun o : PendingObl Id => !((spec.responseId ev == some o.corrId) || (spec.cancelId ev == some o.corrId)))
    (match spec.triggerId ev with
     | some id =>
       (List.filter (fun o : PendingObl Id => decide (o.ticksElapsed ≤ spec.deadlineK))
         (if spec.isTick ev then st.pending.map (fun o => { o with ticksElapsed := o.ticksElapsed + 1 })
          else st.pending)) ++ [{ corrId := id, triggerIdx := st.stepIdx, ticksElapsed := 0 }]
     | none =>
       List.filter (fun o : PendingObl Id => decide (o.ticksElapsed ≤ spec.deadlineK))
         (if spec.isTick ev then st.pending.map (fun o => { o with ticksElapsed := o.ticksElapsed + 1 })
          else st.pending))
  cases htr : spec.triggerId ev with
  | none =>
    rw [htr] at h2
    dsimp only at h2 ⊢
    omega
  | some id =>
    rw [htr] at h2
    dsimp only at h2 ⊢
    simp only [List.length_append, List.length_singleton] at h2
    omega

theorem runPrefix_pending_length_le {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (pref : FinTrace Ev) :
    (spec.runPrefix pref).pending.length ≤ pref.length := by
  suffices ∀ (xs : List Ev) (st : MonitorState Id),
      (xs.foldl spec.stepMonitor st).pending.length ≤ st.pending.length + xs.length by
    simpa [runPrefix, initState] using this pref initState
  intro xs
  induction xs with
  | nil => intro st; simp
  | cons ev rest ih =>
    intro st
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (spec.stepMonitor st ev)
    have h2 := spec.stepMonitor_pending_length_le st ev
    omega

/-- Internal invariant relating `MonitorState` at step `n` to any infinite trace `tr`
    extending the first `n` events. -/
private def MonitorInv {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (tr : InfTrace Ev) (st : MonitorState Id) : Prop :=
  (∀ o ∈ st.pending,
    o.triggerIdx < st.stepIdx ∧
    spec.triggerId (tr o.triggerIdx) = some o.corrId ∧
    o.ticksElapsed = countTicksAfter spec.isTick tr o.triggerIdx (st.stepIdx - 1) ∧
    ∀ j, o.triggerIdx ≤ j → j < st.stepIdx →
      spec.responseId (tr j) ≠ some o.corrId ∧ spec.cancelId (tr j) ≠ some o.corrId) ∧
  (st.violated = true →
    ∃ t0, t0 < st.stepIdx ∧
      (spec.triggerId (tr t0)).isSome = true ∧
      ¬ WithinTicksAt spec.deadlineK
          (fun e => (spec.responseId e).isSome)
          (fun eTrig eResp =>
            match spec.triggerId eTrig with
            | some id => (spec.responseId eResp == some id) || (spec.cancelId eResp == some id)
            | none    => false)
          (fun e => (spec.cancelId e).isSome)
          spec.isTick tr t0)

private theorem stepMonitor_preserves_inv {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (tr : InfTrace Ev) (st : MonitorState Id)
    (hinv : MonitorInv spec tr st) :
    MonitorInv spec tr (spec.stepMonitor st (tr st.stepIdx)) := by
  rcases hinv with ⟨hpend, hviol⟩
  unfold MonitorInv stepMonitor
  dsimp only
  let ev := tr st.stepIdx
  let ticked : List (PendingObl Id) :=
    if spec.isTick ev then st.pending.map (fun o => { o with ticksElapsed := o.ticksElapsed + 1 })
    else st.pending
  have hticked : ∀ o ∈ ticked,
      o.triggerIdx < st.stepIdx ∧
      spec.triggerId (tr o.triggerIdx) = some o.corrId ∧
      o.ticksElapsed = countTicksAfter spec.isTick tr o.triggerIdx st.stepIdx ∧
      ∀ j, o.triggerIdx ≤ j → j < st.stepIdx →
        spec.responseId (tr j) ≠ some o.corrId ∧ spec.cancelId (tr j) ≠ some o.corrId := by
    intro o ho
    by_cases ht : spec.isTick ev = true
    · simp only [ticked, ht, ↓reduceIte, List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      obtain ⟨hidx, htrig, hcnt, hnores⟩ := hpend o0 ho0
      refine ⟨hidx, htrig, ?_, hnores⟩
      have hsucc : st.stepIdx = (st.stepIdx - 1) + 1 := by omega
      have hle : o0.triggerIdx ≤ st.stepIdx - 1 := by omega
      rw [hcnt, hsucc, countTicksAfter_succ spec.isTick tr o0.triggerIdx (st.stepIdx - 1) hle]
      rw [← hsucc]
      simp [ev, ht]
    · have htf : spec.isTick ev = false := Bool.eq_false_iff.mpr ht
      simp only [ticked, htf, Bool.false_eq_true, ↓reduceIte] at ho
      obtain ⟨hidx, htrig, hcnt, hnores⟩ := hpend o ho
      refine ⟨hidx, htrig, ?_, hnores⟩
      have hsucc : st.stepIdx = (st.stepIdx - 1) + 1 := by omega
      have hle : o.triggerIdx ≤ st.stepIdx - 1 := by omega
      rw [hcnt, hsucc, countTicksAfter_succ spec.isTick tr o.triggerIdx (st.stepIdx - 1) hle]
      rw [← hsucc]
      simp [ev, htf]
  constructor
  · intro o ho
    have ⟨hoTrig, hoNotRes⟩ := List.mem_filter.mp ho
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hoNotRes
    have hcurNo : spec.responseId (tr st.stepIdx) ≠ some o.corrId ∧
                  spec.cancelId (tr st.stepIdx) ≠ some o.corrId := hoNotRes
    have hsub1 : st.stepIdx + 1 - 1 = st.stepIdx := by omega
    rw [hsub1]
    cases htr : spec.triggerId (tr st.stepIdx) with
    | none =>
      simp only [htr] at hoTrig
      have hoT := (List.mem_filter.mp hoTrig).1
      obtain ⟨hidx, htrig, hcnt, hnores⟩ := hticked o hoT
      refine ⟨by omega, htrig, hcnt, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = st.stepIdx
      · subst hjeq; exact hcurNo
      · exact hnores j hj1 (by omega)
    | some id =>
      simp only [htr, List.mem_append, List.mem_singleton] at hoTrig
      rcases hoTrig with hoAlive | rfl
      · have hoT := (List.mem_filter.mp hoAlive).1
        obtain ⟨hidx, htrig, hcnt, hnores⟩ := hticked o hoT
        refine ⟨by omega, htrig, hcnt, fun j hj1 hj2 => ?_⟩
        by_cases hjeq : j = st.stepIdx
        · subst hjeq; exact hcurNo
        · exact hnores j hj1 (by omega)
      · refine ⟨Nat.lt_succ_self _, htr, (countTicksAfter_self spec.isTick tr st.stepIdx).symm,
                fun j hj1 hj2 => ?_⟩
        dsimp only at hj1
        have hjeq : j = st.stepIdx := by omega
        subst hjeq
        exact hcurNo
  · intro hv
    by_cases hprev : st.violated = true
    · obtain ⟨t0, ht0, htrig0, hnotw⟩ := hviol hprev
      exact ⟨t0, by omega, htrig0, hnotw⟩
    · have hpf : st.violated = false := Bool.eq_false_iff.mpr hprev
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hv
      cases hfind : ticked.find? (fun o => decide (spec.deadlineK < o.ticksElapsed)) with
      | none =>
        simp [ticked, ev, hfind] at hv
      | some o =>
        have hoMem : o ∈ ticked := List.mem_of_find?_eq_some hfind
        have hoExp : spec.deadlineK < o.ticksElapsed := by
          have := List.find?_some hfind
          simpa using this
        obtain ⟨hidx, htrig, hcnt, hnores⟩ := hticked o hoMem
        refine ⟨o.triggerIdx, by omega, by simp [htrig], ?_⟩
        rintro ⟨t_r, htrGe, htrTicks, htrMatch⟩
        by_cases hlt : t_r < st.stepIdx
        · have ⟨hnoR, hnoC⟩ := hnores t_r htrGe hlt
          rcases htrMatch with ⟨_, hm⟩ | ⟨_, hm⟩
          · simp only [htrig, Bool.or_eq_true, beq_iff_eq] at hm
            rcases hm with hR | hC
            · exact hnoR hR
            · exact hnoC hC
          · simp only [htrig, Bool.or_eq_true, beq_iff_eq] at hm
            rcases hm with hR | hC
            · exact hnoR hR
            · exact hnoC hC
        · have hge : st.stepIdx ≤ t_r := by omega
          have hmono := countTicksAfter_mono spec.isTick tr (Nat.le_of_lt hidx) hge
          omega

private theorem foldl_stepMonitor_inv {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (tr : InfTrace Ev) :
    ∀ (xs : List Ev) (st : MonitorState Id),
      (∀ i (h : i < xs.length), xs[i] = tr (st.stepIdx + i)) →
      MonitorInv spec tr st →
      MonitorInv spec tr (xs.foldl spec.stepMonitor st)
  | [], st, _, hinv => hinv
  | ev :: rest, st, hpref, hinv => by
    simp only [List.foldl_cons]
    have h0 : ev = tr st.stepIdx := by
      have := hpref 0 (by simp)
      simpa using this
    rw [h0]
    have hinv1 := stepMonitor_preserves_inv spec tr st hinv
    apply foldl_stepMonitor_inv spec tr rest (spec.stepMonitor st (tr st.stepIdx))
    · intro i hi
      have hpi := hpref (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hpi
      have hstepIdx : (spec.stepMonitor st (tr st.stepIdx)).stepIdx = st.stepIdx + 1 := rfl
      rw [hstepIdx, hpi]
      congr 1
      omega
    · exact hinv1

/-- **Soundness Theorem (`monitor_violated_implies_inf_violated`):**
    If the bounded finite DST monitor reports `.violated` on finite prefix `pref`, then
    EVERY infinite execution `tr` extending `pref` strictly violates `WithinTicks`! -/
theorem monitor_violated_implies_inf_violated {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (pref : FinTrace Ev) (tr : InfTrace Ev)
    (hpref : IsPrefix pref tr)
    (hviol : (spec.evalPrefix pref).verdict = .violated) :
    ¬ spec.toWithinTicks tr := by
  have hstViol : (spec.runPrefix pref).violated = true := by
    unfold evalPrefix reportOf at hviol
    cases hv : (spec.runPrefix pref).violated with
    | true => rfl
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hviol
      by_cases hp : (spec.runPrefix pref).pending = []
      · simp [hp] at hviol
      · simp [hp] at hviol
  have hinit : MonitorInv spec tr initState :=
    ⟨(fun _ h => by cases h), (fun h => by cases h)⟩
  have hfin := foldl_stepMonitor_inv spec tr pref initState
    (fun i hi => by simpa [initState] using hpref i hi) hinit
  obtain ⟨t0, _, htrig0, hnotw⟩ := hfin.2 hstViol
  intro hwt
  exact hnotw (hwt t0 htrig0)

/-- **Soundness of `.pending` (`monitor_pending_not_proved`):**
    If the bounded monitor reports `.pending` on prefix `pref`, then extending `pref` with
    any non-resolving event `eIdle` yields an infinite trace that strictly violates
    `WithinTicks` (proving `.pending` is NEVER equivalent to `[PROVED]`!). -/
theorem monitor_pending_not_proved {Ev Id : Type} [DecidableEq Id]
    (spec : ResponseMonitorSpec Ev Id) (pref : FinTrace Ev)
    (hpend : (spec.evalPrefix pref).verdict = .pending)
    (eIdle : Ev) (hnoR : spec.responseId eIdle = none) (hnoC : spec.cancelId eIdle = none) :
    ∃ tr : InfTrace Ev, IsPrefix pref tr ∧ ¬ spec.toWithinTicks tr := by
  have hne : (spec.runPrefix pref).pending ≠ [] := by
    unfold evalPrefix reportOf at hpend
    cases hv : (spec.runPrefix pref).violated with
    | true => simp [hv] at hpend
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hpend
      intro hemp
      simp [hemp] at hpend
  let tr : InfTrace Ev := fun i => pref.getD i eIdle
  have hprefTr : IsPrefix pref tr := by
    intro i hi
    simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hinit : MonitorInv spec tr initState :=
    ⟨(fun _ h => by cases h), (fun h => by cases h)⟩
  have hfin := foldl_stepMonitor_inv spec tr pref initState
    (fun i hi => by simpa [initState] using hprefTr i hi) hinit
  have hstepLen : (spec.runPrefix pref).stepIdx = pref.length := by
    suffices ∀ (xs : List Ev) (st : MonitorState Id),
        (xs.foldl spec.stepMonitor st).stepIdx = st.stepIdx + xs.length by
      simpa [runPrefix, initState] using this pref initState
    intro xs
    induction xs with
    | nil => intro st; simp
    | cons ev rest ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (spec.stepMonitor st ev)]
      have : (spec.stepMonitor st ev).stepIdx = st.stepIdx + 1 := rfl
      omega
  cases hp : (spec.runPrefix pref).pending with
  | nil => exact absurd hp hne
  | cons o rest =>
    have hoMem : o ∈ (spec.runPrefix pref).pending := by rw [hp]; exact List.Mem.head _
    obtain ⟨hidx, htrig, _, hnores⟩ := hfin.1 o hoMem
    unfold runPrefix at hstepLen
    rw [hstepLen] at hidx hnores
    refine ⟨tr, hprefTr, ?_⟩
    intro hwt
    obtain ⟨t_r, htrGe, _, htrMatch⟩ := hwt o.triggerIdx (by simp [htrig])
    by_cases hlt : t_r < pref.length
    · have ⟨hR, hC⟩ := hnores t_r htrGe hlt
      rcases htrMatch with ⟨_, hm⟩ | ⟨_, hm⟩
      · simp only [htrig, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with h1 | h2
        · exact hR h1
        · exact hC h2
      · simp only [htrig, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with h1 | h2
        · exact hR h1
        · exact hC h2
    · have hge : pref.length ≤ t_r := by omega
      have htrEq : tr t_r = eIdle := by
        simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rcases htrMatch with ⟨hR, _⟩ | ⟨hC, _⟩
      · simp [htrEq, hnoR] at hR
      · simp [htrEq, hnoC] at hC

/-- Finite-prefix monitor for `Eventually P`: returns `.satisfied` iff `P` occurred in the
    prefix, and `.pending` otherwise (NEVER falsely reporting `Eventually` proved!). -/
def monitorEventually {Ev : Type} (p : Ev → Bool) (pref : FinTrace Ev) : MonitorVerdict :=
  if pref.any p then .satisfied else .pending

/-- Soundness of `.pending` for `Eventually`: an unseen future event yields `.pending`,
    and there ALWAYS exists an infinite extension where `Eventually P` is false (provided
    a non-`P` event exists). -/
theorem monitorEventually_pending_not_proved {Ev : Type} (p : Ev → Bool)
    (pref : FinTrace Ev) (hpend : monitorEventually p pref = .pending)
    (eFalse : Ev) (hfalse : p eFalse = false) :
    ∃ tr : InfTrace Ev, IsPrefix pref tr ∧ ¬ Eventually (fun s t => p (s t) = true) tr := by
  have hno : ∀ e ∈ pref, p e = false := by
    unfold monitorEventually at hpend
    cases ha : pref.any p with
    | true => simp [ha] at hpend
    | false =>
      intro e he
      cases hpe : p e with
      | false => rfl
      | true =>
        have ht := List.any_eq_true.mpr ⟨e, he, hpe⟩
        rw [ht] at ha; cases ha
  let tr : InfTrace Ev := fun i => pref.getD i eFalse
  refine ⟨tr, ?_, ?_⟩
  · intro i hi
    simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rintro ⟨k, _, hpk⟩
    by_cases hlt : k < pref.length
    · have hmem : pref[k] ∈ pref := List.getElem_mem hlt
      have heq : tr k = pref[k] := by
        simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [heq, hno pref[k] hmem] at hpk
      cases hpk
    · have hge : pref.length ≤ k := by omega
      have heq : tr k = eFalse := by
        simp [tr, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [heq, hfalse] at hpk
      cases hpk

end ResponseMonitorSpec

/-! ============================================================================
    4. Finite Distributions, Universal Safety vs Distributional Law &
       Exact Uniform-Thirds Impossibility Theorem
    ============================================================================ -/

/-- Explicit error domain for finite distribution validation and query classification. -/
inductive DistErr where
  | emptySupport
  | nonPositiveWeight
  | massNotOne
  | unboundedHorizonNotFinite
  | sourceIncompatible
  deriving DecidableEq, BEq, Repr

/-- Exact sum of a list of `CanonRat` weights. -/
def canonRatSum : List CanonRat → CanonRat
  | []      => CanonRat.zero
  | w :: ws => CanonRat.add w (canonRatSum ws)

/-- Normalized rational distribution predicate: nonempty support, strictly positive weights,
    and exact total mass `= 1`. -/
def NormalizedDist {A : Type} (entries : List (A × CanonRat)) : Prop :=
  entries ≠ [] ∧
  (∀ p ∈ entries, CanonRat.lt CanonRat.zero p.2) ∧
  canonRatSum (entries.map Prod.snd) = CanonRat.one

/-- Convert a strictly positive `CanonRat` to `NNRat`. -/
def canonRatToNNRat (r : CanonRat) : NNRat :=
  ⟨r.num.natAbs, r.den, r.denPos⟩

private theorem canonRatToNNRat_add_equiv {a b : CanonRat}
    (ha : 0 ≤ a.num) (hb : 0 ≤ b.num) :
    NNRat.equiv (NNRat.add (canonRatToNNRat a) (canonRatToNNRat b))
      (canonRatToNNRat (CanonRat.add a b)) := by
  have hval := CanonRat.add_val a b
  change (CanonRat.add a b).num * ((a.den * b.den : Nat) : Int) =
    (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((CanonRat.add a b).den : Int) at hval
  have hsumNonneg : 0 ≤ a.num * (b.den : Int) + b.num * (a.den : Int) := by
    have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (by have := b.denPos; omega)
    have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (by have := a.denPos; omega)
    exact Int.add_nonneg h1 h2
  have haddNonneg : 0 ≤ (CanonRat.add a b).num := by
    have hdenProd : (0 : Int) < ((a.den * b.den : Nat) : Int) := by
      have := Nat.mul_pos a.denPos b.denPos; omega
    have hdenAdd : (0 : Int) < ((CanonRat.add a b).den : Int) := by
      have := (CanonRat.add a b).denPos; omega
    have hR : 0 ≤ (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((CanonRat.add a b).den : Int) :=
      Int.mul_nonneg hsumNonneg (by omega)
    rw [← hval] at hR
    by_cases hn : 0 ≤ (CanonRat.add a b).num
    · exact hn
    · have hneg : (CanonRat.add a b).num * ((a.den * b.den : Nat) : Int) < 0 := by
        have hlt : (CanonRat.add a b).num < 0 := by omega
        have := Int.mul_lt_mul_of_pos_right hlt hdenProd
        simpa using this
      omega
  unfold NNRat.equiv NNRat.add canonRatToNNRat
  dsimp only
  have haNat : (a.num.natAbs : Int) = a.num := by omega
  have hbNat : (b.num.natAbs : Int) = b.num := by omega
  have habNat : ((CanonRat.add a b).num.natAbs : Int) = (CanonRat.add a b).num := by omega
  have hInt : (((a.num.natAbs * b.den + b.num.natAbs * a.den) * (CanonRat.add a b).den : Nat) : Int) =
      (((CanonRat.add a b).num.natAbs * (a.den * b.den) : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, haNat, hbNat, habNat]
    exact hval.symm
  exact Int.ofNat.inj hInt

private theorem canonRatSum_nonneg : ∀ (ws : List CanonRat),
    (∀ w ∈ ws, 0 ≤ w.num) → 0 ≤ (canonRatSum ws).num
  | [], _ => by simp [canonRatSum, CanonRat.zero]
  | w :: ws, hall => by
    have hw := hall w (List.Mem.head _)
    have hws := canonRatSum_nonneg ws (fun u hu => hall u (List.Mem.tail _ hu))
    unfold canonRatSum
    have hval := CanonRat.add_val w (canonRatSum ws)
    change (CanonRat.add w (canonRatSum ws)).num * ((w.den * (canonRatSum ws).den : Nat) : Int) =
      (w.num * ((canonRatSum ws).den : Int) + (canonRatSum ws).num * (w.den : Int)) *
        ((CanonRat.add w (canonRatSum ws)).den : Int) at hval
    have hsumNonneg : 0 ≤ w.num * ((canonRatSum ws).den : Int) +
        (canonRatSum ws).num * (w.den : Int) := by
      have h1 : 0 ≤ w.num * ((canonRatSum ws).den : Int) :=
        Int.mul_nonneg hw (by have := (canonRatSum ws).denPos; omega)
      have h2 : 0 ≤ (canonRatSum ws).num * (w.den : Int) :=
        Int.mul_nonneg hws (by have := w.denPos; omega)
      exact Int.add_nonneg h1 h2
    have hdenProd : (0 : Int) < ((w.den * (canonRatSum ws).den : Nat) : Int) := by
      have := Nat.mul_pos w.denPos (canonRatSum ws).denPos; omega
    have hR : 0 ≤ (w.num * ((canonRatSum ws).den : Int) +
        (canonRatSum ws).num * (w.den : Int)) * ((CanonRat.add w (canonRatSum ws)).den : Int) :=
      Int.mul_nonneg hsumNonneg (by have := (CanonRat.add w (canonRatSum ws)).denPos; omega)
    rw [← hval] at hR
    by_cases hn : 0 ≤ (CanonRat.add w (canonRatSum ws)).num
    · exact hn
    · have hlt : (CanonRat.add w (canonRatSum ws)).num < 0 := by omega
      have hneg := Int.mul_lt_mul_of_pos_right hlt hdenProd
      simp only [Int.zero_mul] at hneg
      omega

private theorem weightSum_map_canonRat {A : Type} (entries : List (A × CanonRat))
    (hnn : ∀ p ∈ entries, 0 ≤ p.2.num) :
    NNRat.equiv (weightSum (entries.map (fun p => (p.1, canonRatToNNRat p.2))))
      (canonRatToNNRat (canonRatSum (entries.map Prod.snd))) := by
  suffices ∀ (xs : List (A × CanonRat)) (acc : NNRat),
      (∀ p ∈ xs, 0 ≤ p.2.num) →
      NNRat.equiv
        ((xs.map (fun p => (p.1, canonRatToNNRat p.2))).foldl (fun a p => NNRat.add a p.2) acc)
        (NNRat.add acc (canonRatToNNRat (canonRatSum (xs.map Prod.snd)))) by
    unfold weightSum
    have h := this entries NNRat.zero hnn
    exact NNRat.equiv_trans h (NNRat.zero_add_equiv _)
  intro xs
  induction xs with
  | nil =>
    intro acc _
    simp only [List.map_nil, List.foldl_nil, canonRatSum]
    exact NNRat.equiv_symm (NNRat.add_zero_equiv acc)
  | cons p rest ih =>
    intro acc hall
    simp only [List.map_cons, List.foldl_cons, canonRatSum]
    have htail := ih (NNRat.add acc (canonRatToNNRat p.2))
      (fun q hq => hall q (List.Mem.tail _ hq))
    have h1 := NNRat.equiv_trans htail (NNRat.add_assoc_equiv acc _ _)
    have hp0 : 0 ≤ p.2.num := hall p (List.Mem.head _)
    have hrest0 : 0 ≤ (canonRatSum (rest.map Prod.snd)).num :=
      canonRatSum_nonneg (rest.map Prod.snd) (fun w hw => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
        exact hall q (List.Mem.tail _ hq))
    have hadd := canonRatToNNRat_add_equiv hp0 hrest0
    exact NNRat.equiv_trans h1 (NNRat.add_equiv_congr (NNRat.equiv_refl acc) hadd)

/-- Checked constructor turning canonical rational entries into a verified `FinDist A`,
    explicitly rejecting empty support, non-positive weights, and non-normalized mass `≠ 1`! -/
def mkNormalizedDist {A : Type} (entries : List (A × CanonRat)) : Except DistErr (FinDist A) :=
  if hne : entries = [] then
    .error .emptySupport
  else if hpos : entries.all (fun p => CanonRat.blt CanonRat.zero p.2) then
    if hsum : canonRatSum (entries.map Prod.snd) = CanonRat.one then
      .ok
        { entries := entries.map (fun p => (p.1, canonRatToNNRat p.2))
          sumOne  := by
            have hnn : ∀ p ∈ entries, 0 ≤ p.2.num := by
              intro p hp
              have hlt := List.all_eq_true.mp hpos p hp
              unfold CanonRat.blt CanonRat.lt CanonRat.zero at hlt
              simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, decide_eq_true_eq] at hlt
              omega
            have heq := weightSum_map_canonRat entries hnn
            rw [hsum] at heq
            exact heq }
    else
      .error .massNotOne
  else
    .error .nonPositiveWeight

theorem mkNormalizedDist_rejects_empty {A : Type} :
    mkNormalizedDist (A := A) [] = .error .emptySupport := rfl

theorem mkNormalizedDist_rejects_massNotOne {A : Type} (entries : List (A × CanonRat))
    (hne : entries ≠ [])
    (hpos : ∀ p ∈ entries, CanonRat.lt CanonRat.zero p.2)
    (hnotone : canonRatSum (entries.map Prod.snd) ≠ CanonRat.one) :
    mkNormalizedDist entries = .error .massNotOne := by
  unfold mkNormalizedDist
  have hall : entries.all (fun p => CanonRat.blt CanonRat.zero p.2) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    unfold CanonRat.blt
    exact decide_eq_true (hpos p hp)
  simp [hne, hall, hnotone]

/-- Exact finite probability query bound to a normalized distribution `d`. -/
def probQuery {A : Type} (d : FinDist A) (pred : A → Bool) : NNRat :=
  probOf d pred

/-- Exact finite expectation query bound to a normalized distribution `d`. -/
def expectedQuery {A : Type} (d : FinDist A) (f : A → Nat) : NNRat :=
  expectedSteps d f

/-- Exact finite distribution query specification binding source distribution and deterministic
    evaluator. -/
structure DistQuerySpec (S O : Type) where
  source : FinDist S
  eval   : S → O

def DistQuerySpec.prob {S O : Type} (q : DistQuerySpec S O) (ev : O → Bool) : NNRat :=
  probQuery (FinDist.map q.eval q.source) ev

def DistQuerySpec.expected {S O : Type} (q : DistQuerySpec S O) (f : O → Nat) : NNRat :=
  expectedQuery (FinDist.map q.eval q.source) f

theorem DistQuerySpec.prob_eq {S O : Type} (q : DistQuerySpec S O) (ev : O → Bool) :
    q.prob ev = probOf q.source (fun s => ev (q.eval s)) :=
  probOf_map q.eval q.source ev

/-- Exact rational pushforward realization (`RealizesDist source f target`):
    `f` pushes `source` forward to the EXACT rational probability law `target`! -/
def RealizesDist {S O : Type} (source : FinDist S) (f : S → O) (target : FinDist O) : Prop :=
  DistRefines f source target

/-- Strict separation of universal safety (`∀ s, safe s (f s)`) from exact distributional
    realization (`RealizesDist source f target`):
    universal safety MUST hold on EVERY input `s : S` (including zero-mass or adversarial inputs)
    independently of probability weights! -/
structure SafeAndDistRealized {S O : Type}
    (safe : S → O → Prop) (source : FinDist S) (f : S → O) (target : FinDist O) : Prop where
  universalSafety : ∀ s : S, safe s (f s)
  distRealized    : RealizesDist source f target

/-- Separation theorem #1: `RealizesDist` alone does NOT guarantee universal safety (an
    off-support / zero-mass adversarial input can still violate `safe`!). -/
theorem distRealized_not_implies_universalSafety :
    let source : FinDist Bool := FinDist.pure true
    let f : Bool → Bool := id
    let safe : Bool → Bool → Prop := fun _ out => out = true
    RealizesDist source f (FinDist.pure true) ∧ ¬ (∀ b : Bool, safe b (f b)) := by
  refine ⟨DistRefines.refl (FinDist.pure true), ?_⟩
  intro hall
  have h := hall false
  cases h

/-- Separation theorem #2: universal safety alone does NOT guarantee `RealizesDist`! -/
theorem universalSafety_not_implies_distRealized :
    let safe : Bool → Bool → Prop := fun _ _ => True
    (∀ b : Bool, safe b b) ∧ ¬ RealizesDist DistRefines.biasedCoin id DistRefines.fairCoin :=
  ⟨fun _ => trivial, DistRefines.same_support_not_distRefines.2⟩

/-! ### Exact Uniform-Thirds Impossibility Theorem on Fixed Finite Fair-Bit Tapes -/

/-- Exact list of all `2^k` bitvectors of width `k`. -/
def allBitVecs (k : Nat) : List (BitVec k) :=
  (List.finRange (2 ^ k)).map (fun i => BitVec.ofNat k i.val)

theorem allBitVecs_length (k : Nat) : (allBitVecs k).length = 2 ^ k := by
  simp [allBitVecs]

theorem allBitVecs_ne_nil (k : Nat) : allBitVecs k ≠ [] := by
  intro h
  have hlen := allBitVecs_length k
  rw [h] at hlen
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  simp at hlen
  omega

/-- Fair-bit source distribution assigning exact uniform mass `1 / 2^k` to every `k`-bit tape. -/
def fairBitDist (k : Nat) : FinDist (BitVec k) :=
  FinDist.uniform (allBitVecs k) (allBitVecs_ne_nil k)

/-- Exact uniform distribution over `Fin 3` (`1/3, 1/3, 1/3`). -/
def uniformFin3 : FinDist (Fin 3) where
  entries :=
    [ (⟨0, by decide⟩, ⟨1, 3, by decide⟩)
    , (⟨1, by decide⟩, ⟨1, 3, by decide⟩)
    , (⟨2, by decide⟩, ⟨1, 3, by decide⟩) ]
  sumOne := by decide

/-- Predicate asserting that total function `f : BitVec k → Fin 3` realizes exact uniform
    thirds on a fixed `k`-bit fair-bit tape. -/
def RealizesFairBitUniform3 (k : Nat) (f : BitVec k → Fin 3) : Prop :=
  RealizesDist (fairBitDist k) f uniformFin3

/-- Elementary number-theoretic lemma: `3` never divides `2^k` for any `k : Nat`. -/
theorem pow_two_mod_three_ne_zero (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    omega

private theorem probOf_uniform_aux {A : Type} (xs : List A) (d : Nat) (hd : 0 < d) (ev : A → Bool) :
    NNRat.equiv
      ((xs.map (fun x => (x, (⟨1, d, hd⟩ : NNRat)))).foldl
        (fun acc p => NNRat.add acc (if ev p.1 then p.2 else NNRat.zero)) NNRat.zero)
      ⟨(xs.filter ev).length, d, hd⟩ := by
  suffices ∀ (ys : List A) (acc : NNRat),
      NNRat.equiv
        ((ys.map (fun x => (x, (⟨1, d, hd⟩ : NNRat)))).foldl
          (fun a p => NNRat.add a (if ev p.1 then p.2 else NNRat.zero)) acc)
        (NNRat.add acc ⟨(ys.filter ev).length, d, hd⟩) by
    exact NNRat.equiv_trans (this xs NNRat.zero) (NNRat.zero_add_equiv _)
  intro ys
  induction ys with
  | nil =>
    intro acc
    simp only [List.map_nil, List.foldl_nil, List.filter_nil, List.length_nil]
    unfold NNRat.equiv NNRat.add
    dsimp only
    simp only [Nat.zero_mul, Nat.add_zero]
    ac_rfl
  | cons x rest ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, List.filter_cons]
    have hrec := ih (NNRat.add acc (if ev x then ⟨1, d, hd⟩ else NNRat.zero))
    apply NNRat.equiv_trans hrec
    apply NNRat.equiv_trans (NNRat.add_assoc_equiv acc _ _)
    apply NNRat.add_equiv_congr (NNRat.equiv_refl acc)
    cases ev x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact NNRat.zero_add_equiv _
    | true =>
      simp only [↓reduceIte, List.length_cons]
      unfold NNRat.equiv NNRat.add
      dsimp only
      rw [Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_comm]

theorem probOf_uniform_eq {A : Type} (xs : List A) (hne : xs ≠ []) (ev : A → Bool) :
    NNRat.equiv (probOf (FinDist.uniform xs hne) ev)
      ⟨(xs.filter ev).length, xs.length, by cases xs with | nil => exact absurd rfl hne | cons _ _ => exact Nat.succ_pos _⟩ :=
  probOf_uniform_aux xs xs.length _ ev

/-- **Exact Uniform-Thirds Impossibility Theorem (`uniform_thirds_impossible_on_fair_bits`):**
    For ALL finite bit lengths `k : Nat` and ALL total deterministic functions
    `f : BitVec k → Fin 3`, `f` CANNOT realize exact uniform thirds `(1/3, 1/3, 1/3)` on a
    fixed `k`-bit fair-bit tape, because `3 * c = 2^k` has no solution in `Nat`! -/
theorem uniform_thirds_impossible_on_fair_bits (k : Nat) (f : BitVec k → Fin 3) :
    ¬ RealizesFairBitUniform3 k f := by
  intro hreal
  let ev0 : Fin 3 → Bool := fun x => x == ⟨0, by decide⟩
  have heq0 := hreal ev0
  rw [probOf_map] at heq0
  have hL := probOf_uniform_eq (allBitVecs k) (allBitVecs_ne_nil k) (fun bv => ev0 (f bv))
  have hR : NNRat.equiv (probOf uniformFin3 ev0) ⟨1, 3, by decide⟩ := by decide
  have hcomb : NNRat.equiv
      ⟨((allBitVecs k).filter (fun bv => ev0 (f bv))).length, (allBitVecs k).length,
        by rw [allBitVecs_length]; exact Nat.two_pow_pos k⟩
      ⟨1, 3, by decide⟩ :=
    NNRat.equiv_trans (NNRat.equiv_symm hL) (NNRat.equiv_trans heq0 hR)
  unfold NNRat.equiv at hcomb
  dsimp only at hcomb
  rw [allBitVecs_length, Nat.one_mul] at hcomb
  have hmod0 : 2 ^ k % 3 = 0 := by
    rw [← hcomb]
    exact Nat.mul_mod_left _ 3
  exact pow_two_mod_three_ne_zero k hmod0

/-! ### Unbounded Infinite-Process Query Rejection (`DistQuerySupport`) -/

/-- Classifier distinguishing supported finite `FinDist` queries from unsupported unbounded
    infinite-process queries (`Prob(eventually(P))`, deferred to independent track D2). -/
inductive DistQueryKind where
  | finiteEventProb
  | finiteExpected
  | unboundedEventuallyProb
  deriving DecidableEq, BEq, Repr

/-- Explicit admission support classifier rejecting unbounded horizon queries pre-admission
    (never silently substituting a bounded horizon!). -/
def classifyDistQuery : DistQueryKind → Except DistErr Unit
  | .finiteEventProb         => .ok ()
  | .finiteExpected          => .ok ()
  | .unboundedEventuallyProb => .error .unboundedHorizonNotFinite

theorem unbounded_eventually_prob_rejected :
    classifyDistQuery .unboundedEventuallyProb = .error .unboundedHorizonNotFinite := rfl

end WrelaCore.Core.TracesAndDist
