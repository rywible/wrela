/-
  WrelaTargets.Isa.Spiking: Exact integer/fixed-point event-driven spiking neural
  network (LIF neuromorphic & physical reservoir) model.
  Proves strict spike causality, refractory-bounded firing rate (energy &
  anti-runaway stability), an exact 2-input coincidence detector iff theorem
  for arbitrary window `Δ`, and an adversarial zero-refractory runaway counterexample.

  Zero `Float`, zero `sorry`, zero custom axioms.
-/

import WrelaCore.Semantics

namespace WrelaTargets.Isa.Spiking

/-! ## Core Neuromorphic & Reservoir Types (100% Float-Free Exact Integers) -/

/-- Exact integer Leaky Integrate-and-Fire (LIF) neuron state and parameters.
    Supports BOTH exact float-free multiplicative leak (`leakNum / leakDen` per tick when
    `leakSub = 0`, matching `specs/v5/spiking_coincidence.wrela`'s `3/4` decay) AND exact
    bounded saturating subtractive leak (`max 0 (m - dt * leakSub)` when `leakSub > 0`,
    eliminating exponential `2^(Δ+1)` weight overflow for arbitrary windows `Δ`). -/
structure LifNeuron where
  membrane   : Int
  threshold  : Int
  leakNum    : Nat
  leakDen    : Nat
  refractory : Nat
  lastUpdate : Nat := 0
  lastSpike  : Option Nat := none
  resetVal   : Int := 0
  leakSub    : Nat := 0
  deriving DecidableEq, BEq, Repr

/-- Architectural parameter well-formedness for a LIF neuron:
    strictly positive leak denominator (`0 < leakDen`), contractive/non-amplifying
    leak ratio (`leakNum ≤ leakDen`), and sub-threshold post-spike reset (`resetVal < threshold`). -/
def LifNeuron.wellFormed (n : LifNeuron) : Prop :=
  0 < n.leakDen ∧ n.leakNum ≤ n.leakDen ∧ n.resetVal < n.threshold

/-- Synaptic weight matrix `W src dst : Int`. -/
abbrev WeightMatrix := Nat → Nat → Int

/-- Synaptic axonal delay matrix `D src dst : Nat`. -/
abbrev DelayMatrix := Nat → Nat → Nat

/-- Causal timestamped spike event delivered from `src` to `dst` at `time`. -/
structure SpikeEvent where
  time   : Nat
  src    : Nat
  dst    : Nat
  weight : Int
  deriving DecidableEq, BEq, Repr

/-- Event-driven spiking neural network / physical reservoir configuration. -/
structure SpikingNet where
  numNeurons : Nat
  neurons    : Nat → LifNeuron
  weights    : WeightMatrix
  delays     : DelayMatrix

/-- Result of processing a single incoming `SpikeEvent`. -/
structure StepResult where
  net     : SpikingNet
  fired   : Bool
  emitted : List SpikeEvent

/-! ## Exact Integer Membrane Leak & Event-Driven Step (`processSpike`) -/

/-- Exact float-free integer multiplicative membrane leak over `dt` ticks:
    each tick maps `m ↦ (m * leakNum).tdiv leakDen` (toward zero). -/
def applyLeak (m : Int) (leakNum leakDen : Nat) : Nat → Int
  | 0     => m
  | k + 1 =>
    if leakDen == 0 then 0
    else applyLeak ((m * (leakNum : Int)).tdiv (leakDen : Int)) leakNum leakDen k

/-- Unified exact float-free LIF leak:
    - When `n.leakSub = 0`: multiplicative fixed-point decay `applyLeak n.membrane n.leakNum n.leakDen dt`.
    - When `n.leakSub > 0`: bounded saturating linear leak `max 0 (m - dt * leakSub)` on positive membrane. -/
def applyLifLeak (n : LifNeuron) (dt : Nat) : Int :=
  if n.leakSub == 0 then
    applyLeak n.membrane n.leakNum n.leakDen dt
  else if n.membrane > 0 then
    let dec := n.membrane - (dt : Int) * (n.leakSub : Int)
    if dec > 0 then dec else 0
  else
    n.membrane

/-- Check whether neuron `n` is still within its refractory period at time `t`. -/
def LifNeuron.isRefractory (n : LifNeuron) (t : Nat) : Bool :=
  match n.lastSpike with
  | none    => false
  | some ts => decide (t < ts + n.refractory)

/-- Generate all outgoing causal spikes when neuron `src` fires at time `t`. -/
def emitSpikesFrom (net : SpikingNet) (src : Nat) (t : Nat) : List SpikeEvent :=
  (List.range net.numNeurons).filterMap fun dst =>
    let w := net.weights src dst
    if w == 0 then none
    else some { time := t + net.delays src dst, src := src, dst := dst, weight := w }

/-- Single event-driven queue step (`processSpike`):
    strictly rejects out-of-order timestamps (`ev.time < n.lastUpdate` returns `none`),
    applies exact integer membrane leak over exact `dt = ev.time - n.lastUpdate` for BOTH
    refractory and non-refractory updates (preventing timestamp rewind or leak freezing),
    respects refractory period `n.refractory`, and emits causal downstream spikes when
    the updated membrane crosses `n.threshold`. -/
def processSpike (net : SpikingNet) (ev : SpikeEvent) : Option StepResult :=
  let n := net.neurons ev.dst
  if ev.time < n.lastUpdate then
    none
  else
    let dt := ev.time - n.lastUpdate
    let decayed := applyLifLeak n dt
    if n.isRefractory ev.time then
      let n' := { n with
        membrane   := decayed
        lastUpdate := ev.time }
      some { net     := { net with neurons := fun i => if i == ev.dst then n' else net.neurons i }
             fired   := false
             emitted := [] }
    else
      let v' := decayed + ev.weight
      if v' ≥ n.threshold then
        let n' := { n with
          membrane   := n.resetVal
          lastUpdate := ev.time
          lastSpike  := some ev.time }
        some { net     := { net with neurons := fun i => if i == ev.dst then n' else net.neurons i }
               fired   := true
               emitted := emitSpikesFrom net ev.dst ev.time }
      else
        let n' := { n with
          membrane   := v'
          lastUpdate := ev.time }
        some { net     := { net with neurons := fun i => if i == ev.dst then n' else net.neurons i }
               fired   := false
               emitted := [] }

/-- Out-of-order spike timestamps (`ev.time < n.lastUpdate`) are strictly rejected (`none`). -/
theorem processSpike_out_of_order_none (net : SpikingNet) (ev : SpikeEvent)
    (hlt : ev.time < (net.neurons ev.dst).lastUpdate) :
    processSpike net ev = none := by
  unfold processSpike
  simp [hlt]

/-- `processSpike` preserves `LifNeuron.wellFormed` for every neuron in the network. -/
theorem processSpike_preserves_wellFormed {net : SpikingNet} {ev : SpikeEvent} {res : StepResult}
    (hwf : ∀ i, (net.neurons i).wellFormed)
    (hstep : processSpike net ev = some res) :
    ∀ i, (res.net.neurons i).wellFormed := by
  unfold processSpike at hstep
  dsimp only at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · injection hstep with hres; subst hres
      intro i; dsimp only
      by_cases hi : i = ev.dst
      · subst hi; simp only [beq_self_eq_true, ↓reduceIte]; exact hwf ev.dst
      · simp only [beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte]; exact hwf i
    · split at hstep
      · injection hstep with hres; subst hres
        intro i; dsimp only
        by_cases hi : i = ev.dst
        · subst hi; simp only [beq_self_eq_true, ↓reduceIte]; exact hwf ev.dst
        · simp only [beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte]; exact hwf i
      · injection hstep with hres; subst hres
        intro i; dsimp only
        by_cases hi : i = ev.dst
        · subst hi; simp only [beq_self_eq_true, ↓reduceIte]; exact hwf ev.dst
        · simp only [beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte]; exact hwf i

/-- During a refractory arrival (`n.lastUpdate ≤ ev.time` and `n.isRefractory ev.time = true`),
    `processSpike` applies exact `applyLifLeak` over `ev.time - n.lastUpdate`, advances `lastUpdate`
    without rewinding, and does not fire. -/
theorem processSpike_refractory_applies_leak (net : SpikingNet) (ev : SpikeEvent)
    (hord : (net.neurons ev.dst).lastUpdate ≤ ev.time)
    (href : (net.neurons ev.dst).isRefractory ev.time = true) :
    ∃ res : StepResult,
      processSpike net ev = some res ∧
      res.fired = false ∧
      res.emitted = [] ∧
      (res.net.neurons ev.dst).membrane =
        applyLifLeak (net.neurons ev.dst) (ev.time - (net.neurons ev.dst).lastUpdate) ∧
      (res.net.neurons ev.dst).lastUpdate = ev.time := by
  have hnotlt : ¬ (ev.time < (net.neurons ev.dst).lastUpdate) := by omega
  unfold processSpike
  simp only [hnotlt, ↓reduceIte, href]
  exact ⟨_, rfl, rfl, rfl, by simp, by simp⟩

/-! ## Theorem 1: Strict Spike Causality (`spiking_causality`) -/

private theorem mem_emitSpikesFrom {net : SpikingNet} {src t : Nat} {evOut : SpikeEvent}
    (hmem : evOut ∈ emitSpikesFrom net src t) :
    ∃ dst < net.numNeurons,
      net.weights src dst ≠ 0 ∧
      evOut = { time := t + net.delays src dst, src := src, dst := dst, weight := net.weights src dst } := by
  unfold emitSpikesFrom at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨dst, hrange, hsome⟩
  rw [List.mem_range] at hrange
  dsimp only at hsome
  split at hsome
  · cases hsome
  · next hne =>
    injection hsome with heq
    refine ⟨dst, hrange, ?_, heq.symm⟩
    intro hw
    exact hne (by simp [hw])

/-- Strict Spike Causality Theorem (`spiking_causality`):
    Whenever all synaptic delays satisfy `delay ≤ net.delays i j` with `0 < delay`,
    every spike emitted by `processSpike net evIn = some res` satisfies
    `evOut.time ≥ evIn.time + delay` and strictly `evIn.time < evOut.time`
    (zero instantaneous or backwards-in-time events). -/
theorem spiking_causality (net : SpikingNet) (evIn : SpikeEvent) (res : StepResult) (delay : Nat)
    (hstep : processSpike net evIn = some res)
    (hpos : 0 < delay)
    (hdelay : ∀ i j, delay ≤ net.delays i j) :
    ∀ evOut ∈ res.emitted,
      evIn.time + delay ≤ evOut.time ∧ evIn.time < evOut.time := by
  intro evOut hmem
  unfold processSpike at hstep
  dsimp only at hstep
  split at hstep
  · cases hstep
  · split at hstep
    · injection hstep with hres; subst hres; simp at hmem
    · split at hstep
      · injection hstep with hres; subst hres
        dsimp only at hmem
        rcases mem_emitSpikesFrom hmem with ⟨dst, _, _, rfl⟩
        have hd := hdelay evIn.dst dst
        dsimp only
        omega
      · injection hstep with hres; subst hres; simp at hmem

/-! ## Closed-Loop Recurrent Event-Driven Priority Queue Simulator (`stepQueue`) -/

/-- Timestamp-sortedness invariant on the event priority queue. -/
def QueueSorted : List SpikeEvent → Prop
  | []        => True
  | e :: rest => (∀ e' ∈ rest, e.time ≤ e'.time) ∧ QueueSorted rest

/-- Insert a `SpikeEvent` into a timestamp-sorted event queue. -/
def insertEvent (ev : SpikeEvent) : List SpikeEvent → List SpikeEvent
  | [] => [ev]
  | e :: rest =>
    if ev.time ≤ e.time then ev :: e :: rest
    else e :: insertEvent ev rest

/-- Insert a list of emitted spikes into a timestamp-sorted event queue. -/
def enqueueEvents (emitted queue : List SpikeEvent) : List SpikeEvent :=
  emitted.foldl (fun q e => insertEvent e q) queue

private theorem mem_insertEvent (ev x : SpikeEvent) :
    ∀ q : List SpikeEvent, x ∈ insertEvent ev q ↔ x = ev ∨ x ∈ q
  | [] => by simp [insertEvent]
  | e :: rest => by
    unfold insertEvent
    split
    · simp
    · simp only [List.mem_cons, mem_insertEvent ev x rest]
      constructor
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)
      · intro h
        rcases h with rfl | rfl | hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hmem)

private theorem insertEvent_sorted (ev : SpikeEvent) :
    ∀ q : List SpikeEvent, QueueSorted q → QueueSorted (insertEvent ev q)
  | [], _ => ⟨(fun _ h => by cases h), trivial⟩
  | e :: rest, ⟨hall, hrest⟩ => by
    unfold insertEvent
    split
    · next hle =>
      refine ⟨?_, hall, hrest⟩
      intro x hx
      cases hx with
      | head => exact hle
      | tail _ hmem => exact Nat.le_trans hle (hall x hmem)
    · next hgt =>
      refine ⟨?_, insertEvent_sorted ev rest hrest⟩
      intro x hx
      rw [mem_insertEvent] at hx
      rcases hx with rfl | hmem
      · omega
      · exact hall x hmem

private theorem mem_enqueueEvents (emitted : List SpikeEvent) :
    ∀ (q : List SpikeEvent) (x : SpikeEvent),
      x ∈ enqueueEvents emitted q ↔ x ∈ emitted ∨ x ∈ q := by
  induction emitted with
  | nil => intro q x; simp [enqueueEvents]
  | cons e rest ih =>
    intro q x
    unfold enqueueEvents
    simp only [List.foldl_cons]
    change x ∈ enqueueEvents rest (insertEvent e q) ↔ x ∈ e :: rest ∨ x ∈ q
    rw [ih (insertEvent e q) x, mem_insertEvent, List.mem_cons]
    constructor
    · intro h
      rcases h with h1 | rfl | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr h2
    · intro h
      rcases h with (rfl | h1) | h2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)

private theorem enqueueEvents_sorted (emitted : List SpikeEvent) :
    ∀ q : List SpikeEvent, QueueSorted q → QueueSorted (enqueueEvents emitted q) := by
  induction emitted with
  | nil => intro q hq; exact hq
  | cons e rest ih =>
    intro q hq
    unfold enqueueEvents
    simp only [List.foldl_cons]
    exact ih (insertEvent e q) (insertEvent_sorted e q hq)

/-- Pop the earliest event from the priority queue, process it, and enqueue any causally
    emitted recurrent spikes back into the sorted queue. Returns `none` on out-of-order fault. -/
def stepQueue (net : SpikingNet) (queue : List SpikeEvent) :
    Option (SpikingNet × List SpikeEvent × Option (Nat × Nat)) :=
  match queue with
  | [] => some (net, [], none)
  | ev :: rest =>
    match processSpike net ev with
    | none => none
    | some res =>
      let q' := enqueueEvents res.emitted rest
      some (res.net, q', if res.fired then some (ev.dst, ev.time) else none)

/-- Closed-loop recurrent simulator state pairing the live network, sorted priority queue,
    and each neuron's reverse-chronological firing timestamp log (`fireLog i`). -/
structure QueueState where
  net     : SpikingNet
  queue   : List SpikeEvent
  fireLog : Nat → List Nat

/-- Execute one closed-loop `stepQueue` transition and record any emitted firing timestamp. -/
def QueueState.step (st : QueueState) : Option QueueState :=
  match stepQueue st.net st.queue with
  | none => none
  | some (net', q', firedOpt) =>
    some { net     := net'
           queue   := q'
           fireLog := match firedOpt with
             | none        => st.fireLog
             | some (i, t) => fun j => if j == i then t :: st.fireLog j else st.fireLog j }

/-- Run the closed-loop recurrent simulator `stepQueue` for `steps` iterations. -/
def QueueState.run (st : QueueState) : Nat → Option QueueState
  | 0     => some st
  | k + 1 =>
    match st.step with
    | none     => none
    | some st' => st'.run k

/-- Count spikes emitted by neuron `i` within closed time window `[t0, t0 + T]`. -/
def spikesInWindow (log : List Nat) (t0 T : Nat) : Nat :=
  (log.filter (fun t => decide (t0 ≤ t) && decide (t ≤ t0 + T))).length

/-! ## Theorem 2: Closed-Loop Refractory-Bounded Firing Rate (`spiking_bounded_firing_rate`) -/

/-- Reverse-chronological `R`-refractory spacing invariant on a firing timestamp list:
    every firing timestamp is at least `R` ticks after all earlier firings. -/
def RevRefractorySpaced (R : Nat) : List Nat → Prop
  | []        => True
  | t :: rest => (∀ s ∈ rest, s + R ≤ t) ∧ RevRefractorySpaced R rest

private theorem revRefractorySpaced_filter {R : Nat} (p : Nat → Bool) :
    ∀ ts : List Nat, RevRefractorySpaced R ts → RevRefractorySpaced R (ts.filter p)
  | [], _ => trivial
  | t :: rest, ⟨hall, hrest⟩ => by
    simp only [List.filter_cons]
    cases p t
    · exact revRefractorySpaced_filter p rest hrest
    · refine ⟨?_, revRefractorySpaced_filter p rest hrest⟩
      intro s hs
      rw [List.mem_filter] at hs
      exact hall s hs.1

private theorem revRefractorySpaced_span {R : Nat} :
    ∀ (ts : List Nat) (t0 tmax : Nat),
      RevRefractorySpaced R ts →
      (∀ t ∈ ts, t0 ≤ t ∧ t ≤ tmax) →
      1 ≤ ts.length →
      t0 + (ts.length - 1) * R ≤ tmax
  | [], _, _, _, _, hlen => by simp at hlen
  | [t], t0, tmax, _, hbounds, _ => by
    have ht := hbounds t (by simp)
    simp
    omega
  | t2 :: t1 :: rest, t0, tmax, ⟨hall, hrest⟩, hbounds, _ => by
    have ht2 := hbounds t2 (by simp)
    have ht1_le_t2 : t1 + R ≤ t2 := hall t1 (by simp)
    have hsub_bounds : ∀ s ∈ (t1 :: rest), t0 ≤ s ∧ s ≤ t1 := by
      intro s hs
      have hlo := (hbounds s (List.mem_cons_of_mem t2 hs)).1
      cases hs with
      | head => exact ⟨hlo, Nat.le_refl t1⟩
      | tail _ hmem =>
        have hle := hrest.1 s hmem
        exact ⟨hlo, by omega⟩
    have ih := revRefractorySpaced_span (t1 :: rest) t0 t1 hrest hsub_bounds (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hmul : (rest.length + 1) * R = rest.length * R + R := Nat.succ_mul rest.length R
    omega

private theorem revRefractorySpaced_window_bound {R t0 T : Nat} (hR : 1 ≤ R)
    (ts : List Nat) (hsp : RevRefractorySpaced R ts) :
    spikesInWindow ts t0 T ≤ T / R + 1 := by
  unfold spikesInWindow
  let filtered := ts.filter (fun t => decide (t0 ≤ t) && decide (t ≤ t0 + T))
  have hspF : RevRefractorySpaced R filtered := revRefractorySpaced_filter _ ts hsp
  have hbounds : ∀ t ∈ filtered, t0 ≤ t ∧ t ≤ t0 + T := by
    intro t ht
    rw [List.mem_filter] at ht
    have hcond := ht.2
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
    exact hcond
  cases hlen : filtered.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hspan := revRefractorySpaced_span filtered t0 (t0 + T) hspF hbounds (by omega)
    rw [hlen, Nat.add_sub_cancel] at hspan
    have hmul : k * R ≤ T := by omega
    have hdiv : k ≤ T / R := (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr hmul
    omega

/-- Full closed-loop invariant for the recurrent `stepQueue` simulator:
    1. `QueueSorted st.queue` (priority queue remains timestamp-ordered),
    2. `∀ a b, 1 ≤ st.net.delays a b` (strictly positive synaptic delays — no Zeno hazard),
    3. Every queued event has timestamp `≥ (st.net.neurons j).lastUpdate` for all `j`
       (guaranteeing strict causal progression and zero out-of-order faults),
    4. Tracked neuron `i`'s refractory period, `RevRefractorySpaced` firing log, and
       `lastSpike` remain synchronized across arbitrary recurrent feedback loops. -/
def QueueTraceInvariant (st : QueueState) (i R : Nat) : Prop :=
  QueueSorted st.queue ∧
  (∀ a b, 1 ≤ st.net.delays a b) ∧
  (∀ e ∈ st.queue, ∀ j, (st.net.neurons j).lastUpdate ≤ e.time) ∧
  (st.net.neurons i).refractory = R ∧
  RevRefractorySpaced R (st.fireLog i) ∧
  match st.fireLog i with
  | []     => (st.net.neurons i).lastSpike = none
  | t :: _ => (st.net.neurons i).lastSpike = some t

private theorem queueState_step_preserves_inv (st : QueueState) (i R : Nat)
    (hinv : QueueTraceInvariant st i R) :
    ∃ st' : QueueState, st.step = some st' ∧ QueueTraceInvariant st' i R := by
  rcases hinv with ⟨hsorted, hdelay, hord, href, hsp, hlast⟩
  cases hq : st.queue with
  | nil =>
    refine ⟨st, ?_, ?_⟩
    · cases st; dsimp only at hq; subst hq; rfl
    · exact ⟨hsorted, hdelay, hord, href, hsp, hlast⟩
  | cons ev rest =>
    rw [hq] at hsorted hord
    have ⟨hheadLe, hrestSorted⟩ := hsorted
    have hevOrd : ∀ j, (st.net.neurons j).lastUpdate ≤ ev.time :=
      hord ev (List.Mem.head rest)
    have hnotlt : ¬ (ev.time < (st.net.neurons ev.dst).lastUpdate) := by
      have := hevOrd ev.dst; omega
    -- Extract the successful `processSpike` result
    have hps_some : ∃ res : StepResult, processSpike st.net ev = some res := by
      unfold processSpike
      simp only [hnotlt, ↓reduceIte]
      split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩
    rcases hps_some with ⟨res, hps⟩
    have hqSorted' : QueueSorted (enqueueEvents res.emitted rest) :=
      enqueueEvents_sorted res.emitted rest hrestSorted
    -- Extract structural properties of `res` from `processSpike`
    have hdelays' : res.net.delays = st.net.delays := by
      unfold processSpike at hps; simp only [hnotlt, ↓reduceIte] at hps
      split at hps
      · injection hps with hr; subst hr; rfl
      · split at hps <;> (injection hps with hr; subst hr; rfl)
    have hlu' : ∀ j, (res.net.neurons j).lastUpdate ≤ ev.time := by
      intro j
      unfold processSpike at hps; simp only [hnotlt, ↓reduceIte] at hps
      have hj := hevOrd j
      split at hps
      · injection hps with hr; subst hr; dsimp only
        by_cases hje : j = ev.dst
        · subst hje; simp
        · simp [beq_false_of_ne hje]; exact hj
      · split at hps
        · injection hps with hr; subst hr; dsimp only
          by_cases hje : j = ev.dst
          · subst hje; simp
          · simp [beq_false_of_ne hje]; exact hj
        · injection hps with hr; subst hr; dsimp only
          by_cases hje : j = ev.dst
          · subst hje; simp
          · simp [beq_false_of_ne hje]; exact hj
    have hord' : ∀ e ∈ enqueueEvents res.emitted rest, ∀ j, (res.net.neurons j).lastUpdate ≤ e.time := by
      intro e he j
      rw [mem_enqueueEvents] at he
      have hlj := hlu' j
      rcases he with hem | hrm
      · have hc := spiking_causality st.net ev res 1 hps (by omega) hdelay e hem
        omega
      · have hle := hheadLe e hrm
        omega
    let st' : QueueState :=
      { net     := res.net
        queue   := enqueueEvents res.emitted rest
        fireLog := if res.fired then
            fun j => if j == ev.dst then ev.time :: st.fireLog j else st.fireLog j
          else st.fireLog }
    have hstepEq : st.step = some st' := by
      unfold QueueState.step stepQueue
      rw [hq]; dsimp only; rw [hps]; dsimp only [st']
      cases res.fired <;> rfl
    refine ⟨st', hstepEq, hqSorted', ?_, hord', ?_⟩
    · intro a b; rw [hdelays']; exact hdelay a b
    · -- Preserve refractory, `RevRefractorySpaced`, and `lastSpike` sync for neuron `i`
      unfold processSpike at hps; simp only [hnotlt, ↓reduceIte] at hps
      by_cases hid : i = ev.dst
      · subst hid
        split at hps
        · -- Refractory: does not fire
          injection hps with hr; subst hr
          dsimp only [st']
          simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
          exact ⟨href, hsp, hlast⟩
        · next hnotRef =>
          split at hps
          · -- Fires at `ev.time`!
            injection hps with hr; subst hr
            dsimp only [st']
            simp only [beq_self_eq_true, ↓reduceIte]
            refine ⟨href, ?_, trivial⟩
            cases hlog : st.fireLog ev.dst with
            | nil => exact ⟨(fun _ hs => by cases hs), trivial⟩
            | cons tPrev logRest =>
              rw [hlog] at hlast hsp
              have hgap : tPrev + R ≤ ev.time := by
                unfold LifNeuron.isRefractory at hnotRef
                rw [hlast, href] at hnotRef
                simp only [decide_eq_true_eq] at hnotRef
                omega
              refine ⟨?_, hsp⟩
              intro s hs
              cases hs with
              | head => exact hgap
              | tail _ hmem =>
                have hsPrev := hsp.1 s hmem
                omega
          · -- Sub-threshold: does not fire
            injection hps with hr; subst hr
            dsimp only [st']
            simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
            exact ⟨href, hsp, hlast⟩
      · -- Different neuron `i ≠ ev.dst`
        have hbeq : (i == ev.dst) = false := beq_false_of_ne hid
        split at hps
        · injection hps with hr; subst hr
          dsimp only [st']
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨href, hsp, hlast⟩
        · split at hps
          · injection hps with hr; subst hr
            dsimp only [st']
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact ⟨href, hsp, hlast⟩
          · injection hps with hr; subst hr
            dsimp only [st']
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact ⟨href, hsp, hlast⟩

private theorem queueState_run_preserves_inv (steps i R : Nat) :
    ∀ st : QueueState, QueueTraceInvariant st i R →
      ∃ stN : QueueState, st.run steps = some stN ∧ QueueTraceInvariant stN i R := by
  induction steps with
  | zero =>
    intro st hinv
    exact ⟨st, rfl, hinv⟩
  | succ k ih =>
    intro st hinv
    rcases queueState_step_preserves_inv st i R hinv with ⟨st1, hstep, hinv1⟩
    rcases ih st1 hinv1 with ⟨stN, hrun, hinvN⟩
    refine ⟨stN, ?_, hinvN⟩
    unfold QueueState.run
    rw [hstep]
    exact hrun

/-- **Closed-Loop Bounded Firing Rate & Anti-Zeno Stability Theorem (`spiking_bounded_firing_rate`):**
    Directly over the **closed-loop recurrent priority-queue simulator `stepQueue`** (`QueueState.run`),
    for ANY spiking network with strictly positive axonal delays (`∀ a b, 1 ≤ net.delays a b`,
    eliminating Zeno feedback hazards), ANY initial timestamp-sorted queue `q0` respecting
    neuron `lastUpdate`, ANY neuron `i` with refractory period `R ≥ 1` starting from rest
    (`lastSpike = none`), ANY number of closed-loop steps `steps : Nat`, and ANY time window
    `[t0, t0 + T]`:
    1. Execution completes cleanly without out-of-order causal faults (`st₀.run steps = some stN`),
    2. The priority queue remains strictly sorted (`QueueSorted stN.queue`), and
    3. Neuron `i` emits at most `T / R + 1` spikes during `[t0, t0 + T]`, even under
       arbitrary dense recurrent excitatory feedback! -/
theorem spiking_bounded_firing_rate (net : SpikingNet) (q0 : List SpikeEvent)
    (steps i R t0 T : Nat)
    (hR : 1 ≤ R)
    (hsorted : QueueSorted q0)
    (hdelay : ∀ a b, 1 ≤ net.delays a b)
    (horder : ∀ e ∈ q0, ∀ j, (net.neurons j).lastUpdate ≤ e.time)
    (href : (net.neurons i).refractory = R)
    (hinit : (net.neurons i).lastSpike = none) :
    let st₀ : QueueState := { net := net, queue := q0, fireLog := fun _ => [] }
    ∃ stN : QueueState,
      st₀.run steps = some stN ∧
      QueueSorted stN.queue ∧
      spikesInWindow (stN.fireLog i) t0 T ≤ T / R + 1 := by
  intro st₀
  have hinv0 : QueueTraceInvariant st₀ i R :=
    ⟨hsorted, hdelay, horder, href, trivial, hinit⟩
  rcases queueState_run_preserves_inv steps i R st₀ hinv0 with ⟨stN, hrun, hinvN⟩
  exact ⟨stN, hrun, hinvN.1, revRefractorySpaced_window_bound hR _ hinvN.2.2.2.2.1⟩

/-! ## Theorem 3: Concrete Verified 2-Input Coincidence Detector (`spiking_reservoir_coincidence_detector`) -/

/-- Exact integer halving leak lemma: `k` ticks of `(m * 1) / 2` on a natural number `n`
    equals exact floor division `n / 2^k`. -/
theorem applyLeak_half_nat (n : Nat) : ∀ dt : Nat,
    applyLeak (n : Int) 1 2 dt = ((n / 2 ^ dt : Nat) : Int)
  | 0 => by simp [applyLeak]
  | k + 1 => by
    unfold applyLeak
    have h2ne : ((2 : Nat) == 0) = false := rfl
    rw [h2ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : ((n : Int) * ((1 : Nat) : Int)).tdiv ((2 : Nat) : Int) = ((n / 2 : Nat) : Int) := by
      have hmul : ((n : Int) * ((1 : Nat) : Int)) = (n : Int) := by omega
      rw [hmul]
      rfl
    rw [h1, applyLeak_half_nat (n / 2) k]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]

/-- Exact threshold characterization of `2^(Δ+1) / 2^dt`:
    `2 ≤ 2^(Δ+1) / 2^dt` if and only if `dt ≤ Δ`. -/
private theorem pow2_decay_ge_two_iff (Δ dt : Nat) :
    2 ≤ 2 ^ (Δ + 1) / 2 ^ dt ↔ dt ≤ Δ := by
  constructor
  · intro hge
    by_cases hle : dt ≤ Δ
    · exact hle
    · have hgt : Δ + 1 ≤ dt := by omega
      have hpow : 2 ^ (Δ + 1) ≤ 2 ^ dt := Nat.pow_le_pow_right (by omega) hgt
      have hdiv : 2 ^ (Δ + 1) / 2 ^ dt ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos dt)]
        omega
      omega
  · intro hle
    have hsplit : Δ + 1 = (Δ + 1 - dt) + dt := by omega
    rw [hsplit, Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos dt)]
    have h1 : 1 ≤ Δ + 1 - dt := by omega
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (Δ + 1 - dt) := Nat.pow_le_pow_right (by omega) h1

/-- Bounded, non-overflowing linear synaptic weight for the general `Δ`-window coincidence
    detector: `W = Δ + 1` (replacing the overflowing `2^(Δ+1)` weight so any realistic
    hardware window `Δ < 2^63` fits cleanly inside a 64-bit integer register!). -/
def coincidenceWeight (Δ : Nat) : Int :=
  ((Δ + 1 : Nat) : Int)

/-- `coincidenceWeight Δ` NEVER overflows 64-bit hardware registers for any `Δ < 2^63`. -/
theorem coincidenceWeight_bounded_u64 (Δ : Nat) (hΔ : Δ < 2 ^ 63) :
    0 < coincidenceWeight Δ ∧ coincidenceWeight Δ < (2 ^ 64 : Int) := by
  unfold coincidenceWeight; omega

/-- Concrete 2-input spiking coincidence-detector reservoir network for arbitrary window `Δ`
    using bounded non-overflowing fixed-point LIF parameters (`weight = Δ + 1`,
    `threshold = Δ + 2`, saturating linear leak `leakSub = 1`, `refractory = 1`):
    - Neurons `0` and `1`: two sensory input channels;
    - Neuron `2`: LIF coincidence detector;
    - Neuron `3`: readout output neuron receiving weight `1` with causal delay `1`. -/
def coincidenceNet (Δ : Nat) : SpikingNet where
  numNeurons := 4
  neurons := fun _ =>
    { membrane   := 0
      threshold  := ((Δ + 2 : Nat) : Int)
      leakNum    := 1
      leakDen    := 1
      refractory := 1
      lastUpdate := 0
      lastSpike  := none
      resetVal   := 0
      leakSub    := 1 }
  weights := fun src dst =>
    if src == 2 && dst == 3 then 1 else 0
  delays := fun _ _ => 1

/-- Every neuron in `coincidenceNet Δ` satisfies `LifNeuron.wellFormed`. -/
theorem coincidenceNet_wellFormed (Δ : Nat) :
    ∀ i, ((coincidenceNet Δ).neurons i).wellFormed := by
  intro _
  unfold LifNeuron.wellFormed coincidenceNet
  dsimp only
  omega

/-- Construct the chronologically ordered pair of input spikes arriving at times `t1` and `t2`. -/
def coincidenceInputEvents (Δ t1 t2 : Nat) : SpikeEvent × SpikeEvent :=
  let evA : SpikeEvent := { time := t1, src := 0, dst := 2, weight := coincidenceWeight Δ }
  let evB : SpikeEvent := { time := t2, src := 1, dst := 2, weight := coincidenceWeight Δ }
  if t1 ≤ t2 then (evA, evB) else (evB, evA)

/-- Exact 2-Input Coincidence Detection Theorem (`spiking_reservoir_coincidence_detector`):
    For ANY coincidence window `Δ : Nat` and ANY arrival timestamps `t1, t2 : Nat`
    of the two input spikes (in either order) — using bounded linear `O(Δ)` weights that
    NEVER overflow `u64`:
    1. Both chronological `processSpike` steps succeed without causal fault (`some r1`, `some r2`),
    2. The first spike alone NEVER triggers the coincidence detector (`r1.fired = false`),
    3. The second spike triggers the coincidence detector (`r2.fired = true`)
       IF AND ONLY IF both inputs arrive within window `Δ` (`t1 ≤ t2 + Δ ∧ t2 ≤ t1 + Δ`), and
    4. Whenever it fires, it emits the exact causal output spike to readout neuron `3`
       at timestamp `max t1 t2 + 1`. -/
theorem spiking_reservoir_coincidence_detector (Δ t1 t2 : Nat) :
    let (ev1, ev2) := coincidenceInputEvents Δ t1 t2
    ∃ r1 r2 : StepResult,
      processSpike (coincidenceNet Δ) ev1 = some r1 ∧
      processSpike r1.net ev2 = some r2 ∧
      r1.fired = false ∧
      (r2.fired = true ↔ (t1 ≤ t2 + Δ ∧ t2 ≤ t1 + Δ)) ∧
      (r2.fired = true →
        r2.emitted = [{ time := max t1 t2 + 1, src := 2, dst := 3, weight := 1 }]) := by
  have hordered : ∀ (a b s1 s2 : Nat), a ≤ b →
      let ev1 : SpikeEvent := { time := a, src := s1, dst := 2, weight := coincidenceWeight Δ }
      let ev2 : SpikeEvent := { time := b, src := s2, dst := 2, weight := coincidenceWeight Δ }
      ∃ r1 r2 : StepResult,
        processSpike (coincidenceNet Δ) ev1 = some r1 ∧
        processSpike r1.net ev2 = some r2 ∧
        r1.fired = false ∧
        (r2.fired = true ↔ b - a ≤ Δ) ∧
        (r2.fired = true → r2.emitted = [{ time := b + 1, src := 2, dst := 3, weight := 1 }]) := by
    intro a b s1 s2 hab
    dsimp only
    have hleak0 : applyLifLeak ((coincidenceNet Δ).neurons 2) (a - 0) = 0 := by
      unfold applyLifLeak coincidenceNet; dsimp only; rfl
    have hsub1 : ¬ (0 + coincidenceWeight Δ ≥ ((Δ + 2 : Nat) : Int)) := by
      unfold coincidenceWeight; omega
    let r1 : StepResult :=
      { net :=
          { (coincidenceNet Δ) with
            neurons := fun i =>
              if i == 2 then
                { (coincidenceNet Δ).neurons 2 with
                  membrane   := 0 + coincidenceWeight Δ
                  lastUpdate := a }
              else (coincidenceNet Δ).neurons i }
        fired := false
        emitted := [] }
    have hr1_eq : processSpike (coincidenceNet Δ)
        { time := a, src := s1, dst := 2, weight := coincidenceWeight Δ } = some r1 := by
      unfold processSpike
      have href : ((coincidenceNet Δ).neurons 2).isRefractory a = false := by
        simp [coincidenceNet, LifNeuron.isRefractory]
      have hlu : ((coincidenceNet Δ).neurons 2).lastUpdate = 0 := rfl
      have hth : ((coincidenceNet Δ).neurons 2).threshold = ((Δ + 2 : Nat) : Int) := rfl
      simp only [↓reduceIte, href, Bool.false_eq_true, hlu, hleak0, hth, hsub1]
      rfl
    let decayed2 : Int :=
      if ((Δ + 1 : Nat) : Int) - ((b - a : Nat) : Int) * 1 > 0
      then ((Δ + 1 : Nat) : Int) - ((b - a : Nat) : Int) * 1
      else 0
    have hleak2 : applyLifLeak (r1.net.neurons 2) (b - a) = decayed2 := by
      unfold applyLifLeak r1 coincidenceNet coincidenceWeight decayed2
      simp
    have hcond_iff : decayed2 + coincidenceWeight Δ ≥ ((Δ + 2 : Nat) : Int) ↔ b - a ≤ Δ := by
      unfold decayed2 coincidenceWeight
      split <;> omega
    have hemit : emitSpikesFrom r1.net 2 b =
        [{ time := b + 1, src := 2, dst := 3, weight := 1 }] := by
      unfold emitSpikesFrom r1 coincidenceNet; rfl
    have hnb : ¬ (b < a) := by omega
    by_cases hge : decayed2 + coincidenceWeight Δ ≥ ((Δ + 2 : Nat) : Int)
    · let r2 : StepResult :=
        { net :=
            { r1.net with
              neurons := fun i =>
                if i == 2 then
                  { r1.net.neurons 2 with
                    membrane   := 0
                    lastUpdate := b
                    lastSpike  := some b }
                else r1.net.neurons i }
          fired := true
          emitted := emitSpikesFrom r1.net 2 b }
      have hr2_eq : processSpike r1.net
          { time := b, src := s2, dst := 2, weight := coincidenceWeight Δ } = some r2 := by
        unfold processSpike
        have hnr2 : ¬ (b < (r1.net.neurons 2).lastUpdate) := by
          simp only [r1, beq_self_eq_true, ↓reduceIte]; exact hnb
        have href2 : (r1.net.neurons 2).isRefractory b = false := by
          simp only [r1, coincidenceNet, LifNeuron.isRefractory, beq_self_eq_true, ↓reduceIte]
        simp only [hnr2, href2, Bool.false_eq_true, ↓reduceIte]
        have hth2 : (r1.net.neurons 2).threshold = ((Δ + 2 : Nat) : Int) := by
          simp only [r1, coincidenceNet, beq_self_eq_true, ↓reduceIte]
        have hlu2 : (r1.net.neurons 2).lastUpdate = a := by
          simp only [r1, beq_self_eq_true, ↓reduceIte]
        rw [hlu2, hleak2, hth2]
        simp only [hge, ↓reduceIte, r2, r1, coincidenceNet, beq_self_eq_true]
      exact ⟨r1, r2, hr1_eq, hr2_eq, rfl,
        ⟨fun _ => hcond_iff.mp hge, fun _ => rfl⟩,
        fun _ => hemit⟩
    · let r2 : StepResult :=
        { net :=
            { r1.net with
              neurons := fun i =>
                if i == 2 then
                  { r1.net.neurons 2 with
                    membrane   := decayed2 + coincidenceWeight Δ
                    lastUpdate := b }
                else r1.net.neurons i }
          fired := false
          emitted := [] }
      have hr2_eq : processSpike r1.net
          { time := b, src := s2, dst := 2, weight := coincidenceWeight Δ } = some r2 := by
        unfold processSpike
        have hnr2 : ¬ (b < (r1.net.neurons 2).lastUpdate) := by
          simp only [r1, beq_self_eq_true, ↓reduceIte]; exact hnb
        have href2 : (r1.net.neurons 2).isRefractory b = false := by
          simp only [r1, coincidenceNet, LifNeuron.isRefractory, beq_self_eq_true, ↓reduceIte]
        simp only [hnr2, href2, Bool.false_eq_true, ↓reduceIte]
        have hth2 : (r1.net.neurons 2).threshold = ((Δ + 2 : Nat) : Int) := by
          simp only [r1, coincidenceNet, beq_self_eq_true, ↓reduceIte]
        have hlu2 : (r1.net.neurons 2).lastUpdate = a := by
          simp only [r1, beq_self_eq_true, ↓reduceIte]
        rw [hlu2, hleak2, hth2]
        simp only [hge, ↓reduceIte, r2, r1, coincidenceNet, beq_self_eq_true]
      exact ⟨r1, r2, hr1_eq, hr2_eq, rfl,
        ⟨fun hf => Bool.noConfusion hf, fun hle => absurd (hcond_iff.mpr hle) hge⟩,
        fun hf => Bool.noConfusion hf⟩
  by_cases hle : t1 ≤ t2
  · simp only [coincidenceInputEvents, hle, ↓reduceIte]
    rcases hordered t1 t2 0 1 hle with ⟨r1, r2, hr1, hr2, hf1, hiff, hem⟩
    refine ⟨r1, r2, hr1, hr2, hf1, ?_, ?_⟩
    · rw [hiff]; omega
    · intro hf
      rw [Nat.max_eq_right hle]
      exact hem hf
  · simp only [coincidenceInputEvents, hle, ↓reduceIte]
    have hle' : t2 ≤ t1 := by omega
    rcases hordered t2 t1 1 0 hle' with ⟨r1, r2, hr1, hr2, hf1, hiff, hem⟩
    refine ⟨r1, r2, hr1, hr2, hf1, ?_, ?_⟩
    · rw [hiff]; omega
    · intro hf
      rw [Nat.max_eq_left hle']
      exact hem hf

/-! ## Exact `specs/v5/spiking_coincidence.wrela` Fixed<1024> Multiplicative 3/4-Leak Model -/

/-- Exact Fixed<1024> LIF parameters from `specs/v5/spiking_coincidence.wrela`. -/
def WRELA_V_THRESHOLD  : Int := 1024
def WRELA_SPIKE_WEIGHT : Int := 640
def WRELA_LEAK_NUM     : Nat := 3
def WRELA_LEAK_DEN     : Nat := 4
def WRELA_REFRACTORY   : Nat := 10

/-- Concrete `SpikingNet` matching `specs/v5/spiking_coincidence.wrela` verbatim
    (`Fixed<1024>` threshold `1024`, weight `640`, exact `3/4` multiplicative decay,
    `refractory = 10`, zero exponential blowup!). -/
def wrelaCoincidenceNet : SpikingNet where
  numNeurons := 4
  neurons := fun _ =>
    { membrane   := 0
      threshold  := WRELA_V_THRESHOLD
      leakNum    := WRELA_LEAK_NUM
      leakDen    := WRELA_LEAK_DEN
      refractory := WRELA_REFRACTORY
      lastUpdate := 0
      lastSpike  := none
      resetVal   := 0
      leakSub    := 0 }
  weights := fun src dst =>
    if src == 2 && dst == 3 then 1 else 0
  delays := fun _ _ => 1

theorem wrelaCoincidenceNet_wellFormed : ∀ i, (wrelaCoincidenceNet.neurons i).wellFormed := by
  intro _; unfold LifNeuron.wellFormed wrelaCoincidenceNet WRELA_V_THRESHOLD WRELA_LEAK_NUM WRELA_LEAK_DEN
  dsimp only; decide

private theorem applyLeak_3_4_nonneg_le (m : Int) (hm0 : 0 ≤ m) :
    ∀ dt : Nat, 0 ≤ applyLeak m 3 4 dt ∧ applyLeak m 3 4 dt ≤ m
  | 0 => ⟨hm0, Int.le_refl m⟩
  | k + 1 => by
    unfold applyLeak
    have h4 : ((4 : Nat) == 0) = false := rfl
    rw [h4]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hstep0 : 0 ≤ (m * 3).tdiv 4 := Int.tdiv_nonneg (by omega) (by omega)
    have htd : (m * 3).tdiv 4 = (m * 3) / 4 := Int.tdiv_eq_ediv_of_nonneg (by omega)
    have hstep_le : (m * 3).tdiv 4 ≤ m := by rw [htd]; omega
    have ih := applyLeak_3_4_nonneg_le ((m * 3).tdiv 4) hstep0 k
    exact ⟨ih.1, Int.le_trans ih.2 hstep_le⟩

/-- **Exact `specs/v5/spiking_coincidence.wrela` Verification Theorem (`spiking_coincidence_wrela_spec_exact`):**
    Directly verifies the Fixed<1024> `3/4`-leak coincidence neuron (`V_THRESHOLD = 1024`,
    `WEIGHT = 640`, `LEAK = 3/4`, `REFRACTORY = 10`) for ANY ordered arrival times `t1 ≤ t2`:
    1. Isolated first spike (`640 < 1024`) NEVER fires (`r1.fired = false`),
    2. Second spike fires (`r2.fired = true`) **IF AND ONLY IF** `t2 - t1 ≤ 1`:
       - `dt = 0`: `640 + 640 = 1280 ≥ 1024` (fires!),
       - `dt = 1`: `(640 * 3)/4 + 640 = 480 + 640 = 1120 ≥ 1024` (fires!),
       - `dt ≥ 2`: `applyLeak 640 3 4 dt ≤ 360`, so `decayed + 640 ≤ 1000 < 1024` (does NOT fire!). -/
theorem spiking_coincidence_wrela_spec_exact (t1 t2 : Nat) (hle : t1 ≤ t2) :
    let ev1 : SpikeEvent := { time := t1, src := 0, dst := 2, weight := WRELA_SPIKE_WEIGHT }
    let ev2 : SpikeEvent := { time := t2, src := 1, dst := 2, weight := WRELA_SPIKE_WEIGHT }
    ∃ r1 r2 : StepResult,
      processSpike wrelaCoincidenceNet ev1 = some r1 ∧
      processSpike r1.net ev2 = some r2 ∧
      r1.fired = false ∧
      (r2.fired = true ↔ t2 - t1 ≤ 1) ∧
      (r2.fired = true → r2.emitted = [{ time := t2 + 1, src := 2, dst := 3, weight := 1 }]) := by
  dsimp only
  have hleak0 : ∀ d : Nat, applyLeak 0 3 4 d = 0 := by
    intro d; induction d with
    | zero => rfl
    | succ d' ih => simpa [applyLeak] using ih
  let r1 : StepResult :=
    { net :=
        { wrelaCoincidenceNet with
          neurons := fun i =>
            if i == 2 then
              { wrelaCoincidenceNet.neurons 2 with membrane := 640, lastUpdate := t1 }
            else wrelaCoincidenceNet.neurons i }
      fired := false
      emitted := [] }
  have hr1 : processSpike wrelaCoincidenceNet
      { time := t1, src := 0, dst := 2, weight := WRELA_SPIKE_WEIGHT } = some r1 := by
    unfold processSpike applyLifLeak
    simp only [wrelaCoincidenceNet, WRELA_V_THRESHOLD, WRELA_SPIKE_WEIGHT,
      WRELA_LEAK_NUM, WRELA_LEAK_DEN, LifNeuron.isRefractory,
      show ¬ (t1 < 0) by omega, beq_self_eq_true, ↓reduceIte, hleak0,
      show (0 : Int) + 640 = 640 from rfl,
      show ¬ ((640 : Int) ≥ 1024) by decide, Bool.false_eq_true, r1]
  have hnb : ¬ (t2 < t1) := by omega
  have hcond_iff : applyLeak 640 3 4 (t2 - t1) + 640 ≥ 1024 ↔ t2 - t1 ≤ 1 := by
    cases hd : t2 - t1 with
    | zero => simp [applyLeak]
    | succ d1 =>
      cases d1 with
      | zero => simp [applyLeak]
      | succ d2 =>
        have h2 : applyLeak 640 3 4 (d2 + 2) = applyLeak 360 3 4 d2 := by
          change applyLeak 640 3 4 ((d2 + 1) + 1) = _
          rfl
        have hle360 := (applyLeak_3_4_nonneg_le 360 (by decide) d2).2
        rw [h2]; omega
  have hemit : emitSpikesFrom r1.net 2 t2 = [{ time := t2 + 1, src := 2, dst := 3, weight := 1 }] := by
    unfold emitSpikesFrom r1 wrelaCoincidenceNet; rfl
  by_cases hge : applyLeak 640 3 4 (t2 - t1) + 640 ≥ 1024
  · let r2 : StepResult :=
      { net :=
          { r1.net with
            neurons := fun i =>
              if i == 2 then
                { r1.net.neurons 2 with membrane := 0, lastUpdate := t2, lastSpike := some t2 }
              else r1.net.neurons i }
        fired := true
        emitted := emitSpikesFrom r1.net 2 t2 }
    have hr2 : processSpike r1.net
        { time := t2, src := 1, dst := 2, weight := WRELA_SPIKE_WEIGHT } = some r2 := by
      unfold processSpike applyLifLeak
      simp only [r1, wrelaCoincidenceNet, WRELA_V_THRESHOLD, WRELA_SPIKE_WEIGHT,
        WRELA_LEAK_NUM, WRELA_LEAK_DEN, LifNeuron.isRefractory,
        beq_self_eq_true, ↓reduceIte, hnb, Bool.false_eq_true, hge, r2]
    exact ⟨r1, r2, hr1, hr2, rfl, ⟨fun _ => hcond_iff.mp hge, fun _ => rfl⟩, fun _ => hemit⟩
  · let r2 : StepResult :=
      { net :=
          { r1.net with
            neurons := fun i =>
              if i == 2 then
                { r1.net.neurons 2 with membrane := applyLeak 640 3 4 (t2 - t1) + 640, lastUpdate := t2 }
              else r1.net.neurons i }
        fired := false
        emitted := [] }
    have hr2 : processSpike r1.net
        { time := t2, src := 1, dst := 2, weight := WRELA_SPIKE_WEIGHT } = some r2 := by
      unfold processSpike applyLifLeak
      simp only [r1, wrelaCoincidenceNet, WRELA_V_THRESHOLD, WRELA_SPIKE_WEIGHT,
        WRELA_LEAK_NUM, WRELA_LEAK_DEN, LifNeuron.isRefractory,
        beq_self_eq_true, ↓reduceIte, hnb, Bool.false_eq_true, hge, r2]
    exact ⟨r1, r2, hr1, hr2, rfl,
      ⟨fun hf => Bool.noConfusion hf, fun hle1 => absurd (hcond_iff.mpr hle1) hge⟩,
      fun hf => Bool.noConfusion hf⟩

/-! ## Adversarial Counterexample: Zero-Refractory Runaway Instability -/

/-- Cheating/unsafe neuron with `refractory = 0` that fires unboundedly many times
    in a zero-width time window `T = 0` (violating bounded energy / firing-rate limits). -/
def zeroRefractoryNet : SpikingNet where
  numNeurons := 1
  neurons := fun _ =>
    { membrane   := 0
      threshold  := 1
      leakNum    := 1
      leakDen    := 1
      refractory := 0
      lastUpdate := 0
      lastSpike  := none
      resetVal   := 0 }
  weights := fun _ _ => 0
  delays  := fun _ _ => 1

/-- Adversarial counterexample over the closed-loop `stepQueue` simulator:
    with `refractory = 0`, queuing `k` spikes at the exact same timestamp `t = 5`
    causes `k` firings inside a `T = 0` window! -/
theorem zero_refractory_unbounded_burst (k : Nat) :
    let ev : SpikeEvent := { time := 5, src := 0, dst := 0, weight := 1 }
    let st₀ : QueueState := { net := zeroRefractoryNet, queue := List.replicate k ev, fireLog := fun _ => [] }
    ∃ stN : QueueState,
      st₀.run k = some stN ∧
      spikesInWindow (stN.fireLog 0) 5 0 = k := by
  intro ev st₀
  suffices ∀ (m : Nat) (st : QueueState),
      st.queue = List.replicate m ev →
      st.net.numNeurons = 1 →
      st.net.weights = (fun _ _ => 0) →
      (st.net.neurons 0).refractory = 0 →
      (st.net.neurons 0).threshold = 1 →
      (st.net.neurons 0).membrane = 0 →
      (st.net.neurons 0).resetVal = 0 →
      (st.net.neurons 0).leakNum = 1 →
      (st.net.neurons 0).leakDen = 1 →
      (st.net.neurons 0).leakSub = 0 →
      (st.net.neurons 0).lastUpdate ≤ 5 →
      (match (st.net.neurons 0).lastSpike with | none => True | some ts => ts ≤ 5) →
      ∃ stN : QueueState,
        st.run m = some stN ∧
        spikesInWindow (stN.fireLog 0) 5 0 = spikesInWindow (st.fireLog 0) 5 0 + m by
    rcases this k st₀ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by change 0 ≤ 5; omega) trivial with
      ⟨stN, hrun, hsp⟩
    refine ⟨stN, hrun, ?_⟩
    simpa [st₀, spikesInWindow] using hsp
  intro m
  induction m with
  | zero =>
    intro st _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨st, rfl, by omega⟩
  | succ j ih =>
    intro st hq hnum hw href hthr hmem hres hln hld hls0 hlu hls
    have hnotlt : ¬ (5 < (st.net.neurons 0).lastUpdate) := by omega
    have hleak0 : applyLifLeak (st.net.neurons 0) (5 - (st.net.neurons 0).lastUpdate) = 0 := by
      unfold applyLifLeak
      rw [hls0, hmem, hln, hld]
      simp only [beq_self_eq_true, ↓reduceIte]
      have haux : ∀ d : Nat, applyLeak 0 1 1 d = 0 := by
        intro d
        induction d with
        | zero => rfl
        | succ d' ihd => simpa [applyLeak] using ihd
      exact haux _
    have hnotRef : (st.net.neurons 0).isRefractory 5 = false := by
      unfold LifNeuron.isRefractory
      rw [href]
      cases hsp : (st.net.neurons 0).lastSpike with
      | none => rfl
      | some ts =>
        rw [hsp] at hls
        simp only [Nat.add_zero, decide_eq_false_iff_not, Nat.not_lt]
        exact hls
    have hempty : emitSpikesFrom st.net 0 5 = [] := by
      unfold emitSpikesFrom; rw [hnum, hw]; rfl
    have hge1 : (0 : Int) + 1 ≥ 1 := by omega
    let net1 : SpikingNet :=
      { st.net with
        neurons := fun i =>
          if i == 0 then
            { st.net.neurons 0 with membrane := 0, lastUpdate := 5, lastSpike := some 5 }
          else st.net.neurons i }
    have hps : processSpike st.net ev = some { net := net1, fired := true, emitted := [] } := by
      unfold processSpike
      dsimp only [ev]
      simp only [hnotlt, ↓reduceIte, hleak0, hnotRef, Bool.false_eq_true,
        hthr, hge1, hres, hempty, net1]
    let st1 : QueueState :=
      { net     := net1
        queue   := List.replicate j ev
        fireLog := fun i => if i == 0 then 5 :: st.fireLog i else st.fireLog i }
    have hstep : st.step = some st1 := by
      unfold QueueState.step stepQueue
      rw [hq, List.replicate_succ]; dsimp only; rw [hps]
      rfl
    have hrec := ih st1 rfl hnum hw
      (by dsimp [st1, net1]; exact href)
      (by dsimp [st1, net1]; exact hthr)
      (by dsimp [st1, net1])
      (by dsimp [st1, net1]; exact hres)
      (by dsimp [st1, net1]; exact hln)
      (by dsimp [st1, net1]; exact hld)
      (by dsimp [st1, net1]; exact hls0)
      (by dsimp [st1, net1]; omega)
      (by dsimp [st1, net1]; omega)
    rcases hrec with ⟨stN, hrun1, hsp1⟩
    refine ⟨stN, ?_, ?_⟩
    · unfold QueueState.run; rw [hstep]; exact hrun1
    · rw [hsp1]
      have hlog1 : st1.fireLog 0 = 5 :: st.fireLog 0 := rfl
      rw [hlog1]
      unfold spikesInWindow
      simp only [List.filter_cons, Nat.add_zero, Nat.le_refl, decide_true, Bool.and_self,
        ↓reduceIte, List.length_cons]
      omega

/-! ## Bridge to `WrelaCore.Semantics.BudgetExpr` -/

/-- Exact Wrela step/energy budget upper-bounding `T / R + 1` spikes over window `T`
    for a refractory period `R ≥ 1`: `ceilDiv T R + 1`. -/
def spikingRateBudget (R : Nat) : WrelaCore.Semantics.BudgetExpr :=
  { linNum := 1, linDen := R, logMul := 0, quadMul := 0, constVal := 1 }

theorem spikingRateBudget_bounds_firing_rate (R T : Nat) (hR : 1 ≤ R) :
    T / R + 1 ≤ (spikingRateBudget R).eval T := by
  unfold spikingRateBudget WrelaCore.Semantics.BudgetExpr.eval WrelaCore.Semantics.ceilDiv
  have hne : (R == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  have hdiv : T / R ≤ (T + R - 1) / R := Nat.div_le_div_right (by omega)
  omega

end WrelaTargets.Isa.Spiking
